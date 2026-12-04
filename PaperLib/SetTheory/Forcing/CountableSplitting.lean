/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.IteratedProperForcing.CompleteEmbedding

/-!
# Forcing Equivalence of Countable Splitting Preorders with Cohen Forcing

Every countable nonempty splitting forcing preorder `(Q, ≤)` (`Forcing.IsSplitting Q`) has regular
open completion isomorphic to that of Cohen forcing: specifically, the binary tree
`Forcing.BinaryTreeCond` (`{0, 1}^{<ω}`) embeds densely into `Forcing.NonzeroRegularOpen Q`, so
any Cohen-generic filter over `{0, 1}^{<ω}` pulls back to a generic filter for `Q`.

All public declarations live in `namespace PaperLib.Forcing`.

## Main results

- `PaperLib.Forcing.NonzeroRegularOpen.instIsSplitting`: if `Q` is splitting, then
  `NonzeroRegularOpen Q` is splitting (atomless).
- `PaperLib.Forcing.BinaryTreeCond.exists_denseEmbedding_of_isSplitting`: every countable
  nonempty splitting preorder `Q` admits a dense embedding
  `i : BinaryTreeCond → NonzeroRegularOpen Q`.
- `PaperLib.Forcing.BinaryTreeCond.exists_isGeneric_of_isDenseEmbedding`: given a dense embedding
  `i : BinaryTreeCond → NonzeroRegularOpen Q` into a countable preorder `Q` and a family `𝒟` of
  dense subsets of `Q`, there exists a family `ℰ` of dense subsets of `BinaryTreeCond` (countable
  whenever `𝒟` is countable) such that any `ℰ`-generic filter pulls back along `i` to a
  `𝒟`-generic filter on `Q`.
- `PaperLib.Forcing.BinaryTreeCond.exists_isGeneric_of_isSplitting`: given a family `𝒟` of dense
  subsets of a countable nonempty splitting preorder `Q`, there exist a dense embedding
  `i : BinaryTreeCond → NonzeroRegularOpen Q` and a family `ℰ` of dense subsets of
  `BinaryTreeCond` (countable whenever `𝒟` is countable) such that any `ℰ`-generic filter on
  `BinaryTreeCond` pulls back along `i` to a `𝒟`-generic filter on `Q`.
- `PaperLib.Forcing.BinaryTreeCond.exists_isGeneric_of_countable`: Rasiowa–Sikorski existence of
  an `ℰ`-generic filter on `BinaryTreeCond` for any countable family `ℰ` of dense sets
  (convenience specialization of `Forcing.exists_generic_pfilter`).
- `PaperLib.Forcing.BinaryTreeCond.not_exists_denseEmbedding_unit`: negative theorem showing that
  the trivial one-element poset `Unit` (which fails `IsSplitting`) admits no dense embedding from
  `BinaryTreeCond`.

## References

- T. Jech, *Set Theory*, 3rd Millennium ed., Springer Monographs in Mathematics, Springer, 2003,
  Theorem 14.23 and Corollary 14.24, `doi:10.1007/3-540-44761-x`, `ISBN 978-3-540-44085-7`.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics **102**, North-Holland, 1980,
  `doi:10.1016/s0049-237x(08)x7037-5`, `ISBN 978-0-444-85400-1`.
- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics*, Monografie Matematyczne
  **41**, Państwowe Wydawnictwo Naukowe, 1963.

## Tags

forcing, Cohen forcing, splitting preorder, dense embedding, regular open algebra, Rasiowa-Sikorski
-/

public section

open _root_.Forcing

namespace PaperLib.Forcing

section SplittingRegularOpen

variable {Q : Type*} [Preorder Q]

/-- If `Q` is a splitting forcing preorder, then its nonzero regular open algebra
`NonzeroRegularOpen Q` is also splitting (equivalently, `RegularOpenAlgebra Q` is atomless). -/
instance NonzeroRegularOpen.instIsSplitting [IsSplitting Q] :
    IsSplitting (NonzeroRegularOpen Q) where
  exists_incompat_le u := by
    obtain ⟨p, hp⟩ := exists_toNonzeroRegularOpen_le u
    obtain ⟨q₁, q₂, hq₁p, hq₂p, hincompat⟩ := IsSplitting.exists_incompat_le p
    refine ⟨toNonzeroRegularOpen q₁, toNonzeroRegularOpen q₂,
      (toNonzeroRegularOpen_mono hq₁p).trans hp,
      (toNonzeroRegularOpen_mono hq₂p).trans hp, ?_⟩
    rw [compat_toNonzeroRegularOpen_iff]
    exact hincompat

/-- Split `u : NonzeroRegularOpen Q` into two incompatible nonzero pieces `v₀, v₁ ≤ u` whose join
in `RegularOpenAlgebra Q` is `u` (choosing `v₀ ≤ w` whenever `u ⊓ w ≠ ⊥` and `u \ w ≠ ⊥`). -/
private lemma exists_splitting_step [IsSplitting Q] (u : NonzeroRegularOpen Q)
    (w : RegularOpenAlgebra Q) :
    ∃ v₀ v₁ : NonzeroRegularOpen Q,
      v₀ ≤ u ∧ v₁ ≤ u ∧ ¬ Compat v₀ v₁ ∧
      (v₀.1 ⊔ v₁.1 = u.1) ∧
      (u.1 ⊓ w ≠ ⊥ → v₀.1 ≤ w) := by
  classical
  have haux : ∃ v₀ v₁ : NonzeroRegularOpen Q,
      v₀ ≤ u ∧ v₁ ≤ u ∧ ¬ Compat v₀ v₁ ∧ (v₀.1 ⊔ v₁.1 = u.1) := by
    obtain ⟨v₀, v₁, hv₀, hv₁, hinc⟩ := IsSplitting.exists_incompat_le u
    have hinf_bot : v₀.1 ⊓ v₁.1 = ⊥ :=
      not_ne_iff.mp (compat_nonzeroRegularOpen_iff_inf_ne_bot.not.mp hinc)
    have hsdiff_ne : u.1 \ v₀.1 ≠ ⊥ := by
      intro hbot
      have hle : u.1 ≤ v₀.1 := sdiff_eq_bot_iff.mp hbot
      have hv₁le : v₁.1 ≤ v₀.1 := (Subtype.coe_le_coe.mpr hv₁).trans hle
      have hv₁bot : v₁.1 = ⊥ := by
        rw [← inf_eq_right.mpr hv₁le, hinf_bot]
      exact v₁.2 hv₁bot
    let v₁' : NonzeroRegularOpen Q := ⟨u.1 \ v₀.1, hsdiff_ne⟩
    refine ⟨v₀, v₁', hv₀, Subtype.coe_le_coe.mp sdiff_le, ?_, ?_⟩
    · rw [compat_nonzeroRegularOpen_iff_inf_ne_bot, not_not]
      exact inf_sdiff_self_right
    · calc v₀.1 ⊔ (u.1 \ v₀.1)
          = (u.1 \ v₀.1) ⊔ u.1 ⊓ v₀.1 := by
            rw [sup_comm, inf_eq_right.mpr (Subtype.coe_le_coe.mpr hv₀)]
        _ = u.1 := sup_sdiff_inf u.1 v₀.1
  by_cases h1 : u.1 ⊓ w = ⊥
  · obtain ⟨v₀, v₁, hv₀, hv₁, hinc, hsup⟩ := haux
    exact ⟨v₀, v₁, hv₀, hv₁, hinc, hsup, fun hne ↦ (hne h1).elim⟩
  · by_cases h2 : u.1 \ w = ⊥
    · have huw : u.1 ≤ w := sdiff_eq_bot_iff.mp h2
      obtain ⟨v₀, v₁, hv₀, hv₁, hinc, hsup⟩ := haux
      exact ⟨v₀, v₁, hv₀, hv₁, hinc, hsup, fun _ ↦ (Subtype.coe_le_coe.mpr hv₀).trans huw⟩
    · let v₀ : NonzeroRegularOpen Q := ⟨u.1 ⊓ w, h1⟩
      let v₁ : NonzeroRegularOpen Q := ⟨u.1 \ w, h2⟩
      refine ⟨v₀, v₁, Subtype.coe_le_coe.mp inf_le_left, Subtype.coe_le_coe.mp sdiff_le,
        ?_, (sup_comm _ _).trans (sup_sdiff_inf u.1 w), fun _ ↦ inf_le_right⟩
      rw [compat_nonzeroRegularOpen_iff_inf_ne_bot, not_not]
      change (u.1 ⊓ w) ⊓ (u.1 \ w) = ⊥
      rw [sdiff_eq]
      calc (u.1 ⊓ w) ⊓ (u.1 ⊓ wᶜ)
          = u.1 ⊓ (w ⊓ wᶜ) := by ac_rfl
        _ = ⊥ := by simp

end SplittingRegularOpen

section CountableSplittingEmbedding

variable {Q : Type*} [Preorder Q] [Countable Q] [Nonempty Q] [IsSplitting Q]

private noncomputable def enumQ (n : ℕ) : Q :=
  (exists_surjective_nat Q).choose n

omit [Preorder Q] [IsSplitting Q] in
private lemma surjective_enumQ : Function.Surjective (enumQ (Q := Q)) :=
  (exists_surjective_nat Q).choose_spec

private noncomputable def stepFalse (bs : List Bool) (u : NonzeroRegularOpen Q) :
    NonzeroRegularOpen Q :=
  (exists_splitting_step u (toRegularOpen (enumQ (Q := Q) bs.length))).choose

private noncomputable def stepTrue (bs : List Bool) (u : NonzeroRegularOpen Q) :
    NonzeroRegularOpen Q :=
  (exists_splitting_step u (toRegularOpen (enumQ (Q := Q) bs.length))).choose_spec.choose

private lemma step_spec (bs : List Bool) (u : NonzeroRegularOpen Q) :
    stepFalse bs u ≤ u ∧
    stepTrue bs u ≤ u ∧
    ¬ Compat (stepFalse bs u) (stepTrue bs u) ∧
    ((stepFalse bs u).1 ⊔ (stepTrue bs u).1 = u.1) ∧
    (u.1 ⊓ toRegularOpen (enumQ (Q := Q) bs.length) ≠ ⊥ →
      (stepFalse bs u).1 ≤ toRegularOpen (enumQ (Q := Q) bs.length)) :=
  (exists_splitting_step u (toRegularOpen (enumQ (Q := Q) bs.length))).choose_spec.choose_spec

private noncomputable def treeEmbedAux : List Bool → NonzeroRegularOpen Q
  | [] => ⟨⊤, top_ne_bot⟩
  | b :: rev =>
    let u := treeEmbedAux rev
    if b then stepTrue rev.reverse u else stepFalse rev.reverse u

private noncomputable def treeEmbed (bs : List Bool) : NonzeroRegularOpen Q :=
  treeEmbedAux (Q := Q) bs.reverse

private lemma treeEmbed_nil :
    treeEmbed (Q := Q) [] = (⟨⊤, top_ne_bot⟩ : NonzeroRegularOpen Q) := rfl

private lemma treeEmbed_append_false (bs : List Bool) :
    treeEmbed (Q := Q) (bs ++ [false]) = stepFalse bs (treeEmbed (Q := Q) bs) := by
  simp [treeEmbed, treeEmbedAux]

private lemma treeEmbed_append_true (bs : List Bool) :
    treeEmbed (Q := Q) (bs ++ [true]) = stepTrue bs (treeEmbed (Q := Q) bs) := by
  simp [treeEmbed, treeEmbedAux]

private lemma treeEmbed_append_singleton_le (bs : List Bool) (b : Bool) :
    treeEmbed (Q := Q) (bs ++ [b]) ≤ treeEmbed (Q := Q) bs := by
  cases b
  · rw [treeEmbed_append_false]; exact (step_spec bs (treeEmbed (Q := Q) bs)).1
  · rw [treeEmbed_append_true]; exact (step_spec bs (treeEmbed (Q := Q) bs)).2.1

private lemma treeEmbed_anti_prefix {bs cs : List Bool} (hp : bs <+: cs) :
    treeEmbed (Q := Q) cs ≤ treeEmbed (Q := Q) bs := by
  obtain ⟨rest, rfl⟩ := hp
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton ys b ih =>
    rw [← List.append_assoc]
    exact (treeEmbed_append_singleton_le (bs ++ ys) b).trans ih

private lemma exists_common_prefix_diff :
    ∀ (p bs cs : List Bool), ¬ bs <+: cs → ¬ cs <+: bs →
      ∃ (q : List Bool) (b c : Bool), b ≠ c ∧
        q ++ [b] <+: p ++ bs ∧ q ++ [c] <+: p ++ cs
  | _, [], _, h1, _ => (h1 List.nil_prefix).elim
  | _, _, [], _, h2 => (h2 List.nil_prefix).elim
  | p, b :: bs, c :: cs, h1, h2 => by
    by_cases hbc : b = c
    · subst hbc
      have h1' : ¬ bs <+: cs := fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have h2' : ¬ cs <+: bs := fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      simpa [List.append_assoc] using exists_common_prefix_diff (p ++ [b]) bs cs h1' h2'
    · exact ⟨p, b, c, hbc, ⟨bs, by simp⟩, ⟨cs, by simp⟩⟩

private lemma treeEmbed_incompat_of_not_prefix {bs cs : List Bool}
    (h1 : ¬ bs <+: cs) (h2 : ¬ cs <+: bs) :
    ¬ Compat (treeEmbed (Q := Q) bs) (treeEmbed (Q := Q) cs) := by
  obtain ⟨q, b, c, hbc, hqb, hqc⟩ := exists_common_prefix_diff [] bs cs h1 h2
  simp only [List.nil_append] at hqb hqc
  have hle1 : treeEmbed (Q := Q) bs ≤ treeEmbed (Q := Q) (q ++ [b]) := treeEmbed_anti_prefix hqb
  have hle2 : treeEmbed (Q := Q) cs ≤ treeEmbed (Q := Q) (q ++ [c]) := treeEmbed_anti_prefix hqc
  have hinc0 : ¬ Compat (treeEmbed (Q := Q) (q ++ [false]))
      (treeEmbed (Q := Q) (q ++ [true])) := by
    rw [treeEmbed_append_false, treeEmbed_append_true]
    exact (step_spec q (treeEmbed (Q := Q) q)).2.2.1
  intro hcompat
  have hcompat0 : Compat (treeEmbed (Q := Q) (q ++ [b])) (treeEmbed (Q := Q) (q ++ [c])) :=
    (hcompat.of_le_left hle1).of_le_right hle2
  cases b <;> cases c
  · exact hbc rfl
  · exact hinc0 hcompat0
  · exact hinc0 hcompat0.symm
  · exact hbc rfl

private def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).flatMap fun bs ↦ [bs ++ [false], bs ++ [true]]

private lemma mem_wordsOfLen_iff : ∀ {n : ℕ} {bs : List Bool},
    bs ∈ wordsOfLen n ↔ bs.length = n
  | 0, bs => by simp [wordsOfLen]
  | n + 1, cs => by
    simp only [wordsOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨bs, hbs, rfl | rfl⟩ <;> simp [mem_wordsOfLen_iff.mp hbs]
    · intro hlen
      rcases cs.eq_nil_or_concat with rfl | ⟨bs, b, rfl⟩
      · simp at hlen
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hlen
        refine ⟨bs, mem_wordsOfLen_iff.mpr (by omega), ?_⟩
        cases b <;> simp

private lemma sup_wordsOfLen_treeEmbed_eq_top :
    ∀ n : ℕ, ((wordsOfLen n).map fun bs ↦ (treeEmbed (Q := Q) bs).1).foldr (· ⊔ ·) ⊥ = ⊤
  | 0 => by simp [wordsOfLen, treeEmbed_nil]
  | n + 1 => by
    have hfold : ∀ l : List (List Bool),
        ((l.flatMap fun bs ↦ [bs ++ [false], bs ++ [true]]).map
          fun cs ↦ (treeEmbed (Q := Q) cs).1).foldr (· ⊔ ·) ⊥ =
        (l.map fun bs ↦ (treeEmbed (Q := Q) bs).1).foldr (· ⊔ ·) ⊥ := by
      intro l
      induction l with
      | nil => rfl
      | cons bs rest ih =>
        rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
          List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, ih, ← sup_assoc]
        congr 1
        rw [treeEmbed_append_false, treeEmbed_append_true]
        exact (step_spec bs (treeEmbed (Q := Q) bs)).2.2.2.1
    rw [wordsOfLen, hfold, sup_wordsOfLen_treeEmbed_eq_top n]

private lemma exists_mem_wordsOfLen_inf_ne_bot (a : RegularOpenAlgebra Q) :
    ∀ l : List (List Bool),
      a ⊓ (l.map fun bs ↦ (treeEmbed (Q := Q) bs).1).foldr (· ⊔ ·) ⊥ ≠ ⊥ →
      ∃ bs ∈ l, a ⊓ (treeEmbed (Q := Q) bs).1 ≠ ⊥
  | [], hne => by simp at hne
  | bs :: rest, hne => by
    simp only [List.map_cons, List.foldr_cons, inf_sup_left] at hne
    by_cases hhead : a ⊓ (treeEmbed (Q := Q) bs).1 = ⊥
    · rw [hhead, bot_sup_eq] at hne
      obtain ⟨cs, hcs, hne'⟩ := exists_mem_wordsOfLen_inf_ne_bot a rest hne
      exact ⟨cs, List.mem_cons_of_mem bs hcs, hne'⟩
    · exact ⟨bs, List.mem_cons_self, hhead⟩

/-- **Countable Splitting Forcing Theorem**: every countable nonempty splitting preorder `(Q, ≤)`
admits a dense embedding `i : BinaryTreeCond → NonzeroRegularOpen Q` from the binary tree forcing
poset `{0, 1}^{<ω}` into the nonzero regular open algebra `RO(Q)⁺`. -/
theorem BinaryTreeCond.exists_denseEmbedding_of_isSplitting :
    ∃ i : BinaryTreeCond → NonzeroRegularOpen Q, IsDenseEmbedding i := by
  let i : BinaryTreeCond → NonzeroRegularOpen Q := fun u ↦ treeEmbed (Q := Q) u.val
  refine ⟨i, fun u v huv ↦ treeEmbed_anti_prefix huv, fun u v hcompat ↦ ?_, ?_⟩
  · -- Step 1: Compatibility in `RO(Q)⁺` forces comparability along `BinaryTreeCond`.
    rw [compat_binaryTreeCond_iff]
    by_contra hnot
    push Not at hnot
    exact treeEmbed_incompat_of_not_prefix hnot.1 hnot.2 hcompat
  · -- Step 2: Density of the range via the surjective enumeration `enumQ`.
    rw [isDense_iff]
    intro w
    obtain ⟨q, hqw⟩ := exists_toNonzeroRegularOpen_le w
    obtain ⟨n, rfl⟩ := surjective_enumQ q
    have ha : toRegularOpen (enumQ (Q := Q) n) ≠ ⊥ := toRegularOpen_ne_bot _
    have hne : toRegularOpen (enumQ (Q := Q) n) ⊓
        ((wordsOfLen n).map fun bs ↦ (treeEmbed (Q := Q) bs).1).foldr (· ⊔ ·) ⊥ ≠ ⊥ := by
      rw [sup_wordsOfLen_treeEmbed_eq_top (Q := Q) n, inf_top_eq]
      exact ha
    obtain ⟨bs, hbs_mem, hmeet⟩ :=
      exists_mem_wordsOfLen_inf_ne_bot (toRegularOpen (enumQ (Q := Q) n)) (wordsOfLen n) hne
    have hbs : bs.length = n := mem_wordsOfLen_iff.mp hbs_mem
    have hsplit := (step_spec bs (treeEmbed (Q := Q) bs)).2.2.2.2
      (by rw [hbs, inf_comm]; exact hmeet)
    refine ⟨i ⟨bs ++ [false]⟩, ?_, ⟨⟨bs ++ [false]⟩, rfl⟩⟩
    apply Subtype.coe_le_coe.mp
    change (treeEmbed (Q := Q) (bs ++ [false])).1 ≤ w.1
    rw [treeEmbed_append_false]
    have hsplit' : (stepFalse bs (treeEmbed (Q := Q) bs)).1 ≤ toRegularOpen (enumQ (Q := Q) n) :=
      hbs ▸ hsplit
    exact hsplit'.trans (Subtype.coe_le_coe.mpr hqw)

end CountableSplittingEmbedding

section GenericPullbackAndWitnesses

private lemma compat_of_toRegularOpen_le {Q : Type*} [Preorder Q] {a b : Q}
    (hab : toRegularOpen a ≤ toRegularOpen b) : Compat a b :=
  toRegularOpen_inf_ne_bot_iff.mp fun hbot ↦
    toRegularOpen_ne_bot a ((inf_eq_left.mpr hab).symm.trans hbot)

private lemma isDense_pull_of_isDenseEmbedding {Q : Type*} [Preorder Q]
    {i : BinaryTreeCond → NonzeroRegularOpen Q} (hi : IsDenseEmbedding i) {D : Set Q}
    (hD : IsDense D) :
    IsDense {u : BinaryTreeCond | ∃ q ∈ D, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q} := by
  rw [isDense_iff]
  intro w
  obtain ⟨p, hp⟩ := exists_toNonzeroRegularOpen_le (i w)
  obtain ⟨q, hqp, hqD⟩ := hD p
  have hqle : toNonzeroRegularOpen q ≤ i w := (toNonzeroRegularOpen_mono hqp).trans hp
  obtain ⟨u, hu⟩ := hi.exists_le (toNonzeroRegularOpen q)
  have hcompuw : Compat u w := hi.compat_of_compat ⟨i u, le_rfl, hu.trans hqle⟩
  rw [compat_binaryTreeCond_iff] at hcompuw
  rcases hcompuw with huw | hwu
  · exact ⟨w, le_rfl, q, hqD,
      Subtype.coe_le_coe.mpr ((hi.mono (binaryTreeCond_le_iff.mpr huw)).trans hu)⟩
  · exact ⟨u, binaryTreeCond_le_iff.mpr hwu, q, hqD, Subtype.coe_le_coe.mpr hu⟩

private def compatDecisionRegularOpen {Q : Type*} [Preorder Q] (pq : Q × Q) : Set Q :=
  {q | (q ≤ pq.1 ∧ q ≤ pq.2) ∨
    Disjoint (toRegularOpen q) (toRegularOpen pq.1 ⊓ toRegularOpen pq.2)}

private lemma isDense_compatDecisionRegularOpen {Q : Type*} [Preorder Q] (pq : Q × Q) :
    IsDense (compatDecisionRegularOpen pq) := by
  rcases pq with ⟨q₁, q₂⟩
  rw [isDense_iff]
  intro p
  by_cases hdisj : Disjoint (toRegularOpen p) (toRegularOpen q₁ ⊓ toRegularOpen q₂)
  · exact ⟨p, le_rfl, Or.inr hdisj⟩
  · rw [disjoint_iff] at hdisj
    let z : NonzeroRegularOpen Q :=
      ⟨toRegularOpen p ⊓ (toRegularOpen q₁ ⊓ toRegularOpen q₂), hdisj⟩
    obtain ⟨q, hq⟩ := exists_toNonzeroRegularOpen_le z
    have hq_sub : toRegularOpen q ≤ toRegularOpen p ⊓ (toRegularOpen q₁ ⊓ toRegularOpen q₂) :=
      Subtype.coe_le_coe.mpr hq
    obtain ⟨r, hrq, hrp⟩ := compat_of_toRegularOpen_le (hq_sub.trans inf_le_left)
    have hr_le : toRegularOpen r ≤ toRegularOpen q₁ ⊓ toRegularOpen q₂ :=
      (toRegularOpen.monotone hrq).trans (hq_sub.trans inf_le_right)
    obtain ⟨r₁, hr₁r, hr₁q₁⟩ := compat_of_toRegularOpen_le (hr_le.trans inf_le_left)
    have hr₁_le : toRegularOpen r₁ ≤ toRegularOpen q₂ :=
      ((toRegularOpen.monotone hr₁r).trans hr_le).trans inf_le_right
    obtain ⟨r₂, hr₂r₁, hr₂q₂⟩ := compat_of_toRegularOpen_le hr₁_le
    exact ⟨r₂, (hr₂r₁.trans hr₁r).trans hrp, Or.inl ⟨hr₂r₁.trans hr₁q₁, hr₂q₂⟩⟩

/-- Pulling back a `BinaryTreeCond`-generic filter `G` along a given dense embedding
`i : BinaryTreeCond → NonzeroRegularOpen Q` produces a `𝒟`-generic filter `H` on `Q` for any
family `𝒟` of dense subsets of `Q`, requiring `G` to meet only a pullback dense family `ℰ`
(which is countable whenever `𝒟` is countable). -/
theorem BinaryTreeCond.exists_isGeneric_of_isDenseEmbedding {Q : Type*} [Preorder Q] [Countable Q]
    {i : BinaryTreeCond → NonzeroRegularOpen Q} (hi : IsDenseEmbedding i)
    (𝒟 : Set (Set Q)) (hd : ∀ D ∈ 𝒟, IsDense D) :
    ∃ ℰ : Set (Set BinaryTreeCond),
      (∀ E ∈ ℰ, IsDense E) ∧
      (𝒟.Countable → ℰ.Countable) ∧
      ∀ (G : Order.PFilter BinaryTreeCond), G.IsGeneric ℰ →
        ∃ H : Order.PFilter Q,
          (H : Set Q) = {q | ∃ u ∈ G, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q} ∧
          H.IsGeneric 𝒟 := by
  -- Step 1: Build the pullback dense family `ℰ` from `{Set.univ}`, decision sets, and `𝒟`.
  let pull : Set Q → Set BinaryTreeCond :=
    fun D ↦ {u | ∃ q ∈ D, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q}
  let 𝒟' : Set (Set Q) := {Set.univ} ∪ Set.range compatDecisionRegularOpen ∪ 𝒟
  let ℰ : Set (Set BinaryTreeCond) := pull '' 𝒟'
  have hℰdense : ∀ E ∈ ℰ, IsDense E := by
    rintro _ ⟨D, (rfl | ⟨pq, rfl⟩) | hD, rfl⟩
    · exact isDense_pull_of_isDenseEmbedding hi (fun p ↦ ⟨p, le_rfl, trivial⟩)
    · exact isDense_pull_of_isDenseEmbedding hi (isDense_compatDecisionRegularOpen pq)
    · exact isDense_pull_of_isDenseEmbedding hi (hd D hD)
  have hℰcnt : 𝒟.Countable → ℰ.Countable := fun h𝒟cnt ↦
    (((Set.countable_singleton _).union
      (Set.countable_range compatDecisionRegularOpen)).union h𝒟cnt).image pull
  refine ⟨ℰ, hℰdense, hℰcnt, fun G hGgen ↦ ?_⟩
  -- Step 2: Construct the pulled-back filter `H` on `Q` and verify directedness.
  have hmeet : ∀ D ∈ 𝒟', ∃ q ∈ D, ∃ u ∈ G, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q := by
    intro D hD
    obtain ⟨u, ⟨q, hqD, hle⟩, huG⟩ :=
      Order.PFilter.isGeneric_iff.mp hGgen (pull D) ⟨D, hD, rfl⟩
    exact ⟨q, hqD, u, huG, hle⟩
  let carrier : Set Q :=
    {q | ∃ u ∈ G, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q}
  have hnonempty : carrier.Nonempty := by
    obtain ⟨q, _, u, huG, hle⟩ := hmeet Set.univ (.inl (.inl rfl))
    exact ⟨q, u, huG, hle⟩
  have hdirected : DirectedOn (· ≥ ·) carrier := by
    rintro q₁ ⟨u₁, hu₁G, hle₁⟩ q₂ ⟨u₂, hu₂G, hle₂⟩
    obtain ⟨u, huG, huu₁, huu₂⟩ := G.directed u₁ hu₁G u₂ hu₂G
    have hle12 : (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q₁ ⊓ toRegularOpen q₂ :=
      le_inf ((Subtype.coe_le_coe.mpr (hi.mono huu₁)).trans hle₁)
        ((Subtype.coe_le_coe.mpr (hi.mono huu₂)).trans hle₂)
    obtain ⟨q, hqD, v, hvG, hvq⟩ :=
      hmeet (compatDecisionRegularOpen (q₁, q₂)) (.inl (.inr ⟨(q₁, q₂), rfl⟩))
    obtain ⟨w, _, hwu, hwv⟩ := G.directed u huG v hvG
    have hw_not_disj : ¬ Disjoint (toRegularOpen q) (toRegularOpen q₁ ⊓ toRegularOpen q₂) := by
      intro hdq
      have hw1 : (i w : RegularOpenAlgebra Q) ≤ toRegularOpen q :=
        (Subtype.coe_le_coe.mpr (hi.mono hwv)).trans hvq
      have hw2 : (i w : RegularOpenAlgebra Q) ≤ toRegularOpen q₁ ⊓ toRegularOpen q₂ :=
        (Subtype.coe_le_coe.mpr (hi.mono hwu)).trans hle12
      have hle_bot : (i w : RegularOpenAlgebra Q) ≤ ⊥ :=
        (le_inf hw1 hw2).trans (disjoint_iff.mp hdq).le
      exact (i w).2 (le_bot_iff.mp hle_bot)
    rcases hqD with ⟨hq₁, hq₂⟩ | hdq
    · exact ⟨q, ⟨v, hvG, hvq⟩, hq₁, hq₂⟩
    · exact (hw_not_disj hdq).elim
  -- Step 3: Package `H` and verify `𝒟`-genericity.
  let H : Order.PFilter Q :=
    (Order.IsPFilter.of_def (F := carrier) hnonempty hdirected
      (fun hqq' ⟨u, huG, hle⟩ ↦ ⟨u, huG, hle.trans (toRegularOpen.monotone hqq')⟩)).toPFilter
  refine ⟨H, rfl, Order.PFilter.isGeneric_iff.mpr fun D hD ↦ ?_⟩
  obtain ⟨q, hqD, u, huG, hle⟩ := hmeet D (.inr hD)
  exact ⟨q, hqD, u, huG, hle⟩

/-- For any countable nonempty splitting preorder `Q` and family `𝒟` of dense subsets of `Q`,
there exist a dense embedding `i : BinaryTreeCond → NonzeroRegularOpen Q` and a family `ℰ` of
dense subsets of `BinaryTreeCond` (countable whenever `𝒟` is countable) such that any `ℰ`-generic
filter `G` pulls back along `i` to a `𝒟`-generic filter `H` on `Q`. -/
theorem BinaryTreeCond.exists_isGeneric_of_isSplitting {Q : Type*} [Preorder Q] [Countable Q]
    [Nonempty Q] [IsSplitting Q] (𝒟 : Set (Set Q)) (hd : ∀ D ∈ 𝒟, IsDense D) :
    ∃ (i : BinaryTreeCond → NonzeroRegularOpen Q) (ℰ : Set (Set BinaryTreeCond)),
      IsDenseEmbedding i ∧
      (∀ E ∈ ℰ, IsDense E) ∧
      (𝒟.Countable → ℰ.Countable) ∧
      ∀ (G : Order.PFilter BinaryTreeCond), G.IsGeneric ℰ →
        ∃ H : Order.PFilter Q,
          (H : Set Q) = {q | ∃ u ∈ G, (i u : RegularOpenAlgebra Q) ≤ toRegularOpen q} ∧
          H.IsGeneric 𝒟 := by
  obtain ⟨i, hi⟩ := BinaryTreeCond.exists_denseEmbedding_of_isSplitting (Q := Q)
  obtain ⟨ℰ, hℰdense, hℰcnt, hpull⟩ :=
    BinaryTreeCond.exists_isGeneric_of_isDenseEmbedding hi 𝒟 hd
  exact ⟨i, ℰ, hi, hℰdense, hℰcnt, hpull⟩

/-- Rasiowa–Sikorski existence theorem for Cohen forcing: every countable family `ℰ` of dense
subsets of `BinaryTreeCond` admits an `ℰ`-generic filter `G : Order.PFilter BinaryTreeCond`.
This is a convenience specialization of `Forcing.exists_generic_pfilter`. -/
theorem BinaryTreeCond.exists_isGeneric_of_countable (ℰ : Set (Set BinaryTreeCond))
    (hcnt : ℰ.Countable) (hd : ∀ E ∈ ℰ, IsDense E) :
    ∃ G : Order.PFilter BinaryTreeCond, G.IsGeneric ℰ :=
  let ⟨G, _, hG⟩ := exists_generic_pfilter ℰ hcnt hd ⟨[]⟩
  ⟨G, hG⟩

/-- Negative theorem: `Unit` (which is countable and nonempty, but not splitting) admits no dense
embedding from `BinaryTreeCond`. -/
theorem BinaryTreeCond.not_exists_denseEmbedding_unit :
    ¬ ∃ i : BinaryTreeCond → NonzeroRegularOpen Unit, IsDenseEmbedding i := by
  rintro ⟨i, hi⟩
  have hcomp : Compat (i ⟨[false]⟩) (i ⟨[true]⟩) := by
    refine ⟨i ⟨[false]⟩, le_rfl, ?_⟩
    have hsub : Subsingleton (NonzeroRegularOpen Unit) := by
      refine ⟨fun a b ↦ Subtype.ext (Heyting.Regular.coe_injective (SetLike.ext fun u ↦ ?_))⟩
      have ha : () ∈ (a.1 : LowerSet Unit) := by
        obtain ⟨p, hp⟩ := exists_toNonzeroRegularOpen_le a
        cases p
        exact toRegularOpen_le_iff_mem.mp (Subtype.coe_le_coe.mpr hp)
      have hb : () ∈ (b.1 : LowerSet Unit) := by
        obtain ⟨p, hp⟩ := exists_toNonzeroRegularOpen_le b
        cases p
        exact toRegularOpen_le_iff_mem.mp (Subtype.coe_le_coe.mpr hp)
      cases u
      exact ⟨fun _ ↦ hb, fun _ ↦ ha⟩
    exact (Subsingleton.elim (i ⟨[false]⟩) (i ⟨[true]⟩)).le
  have hcompat := hi.compat_of_compat hcomp
  rw [compat_binaryTreeCond_iff] at hcompat
  simp at hcompat

end GenericPullbackAndWitnesses

end PaperLib.Forcing
