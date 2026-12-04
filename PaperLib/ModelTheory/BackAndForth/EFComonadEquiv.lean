module

public import PaperLib.CategoryTheory.Monad.KleisliComonad
public import PaperLib.ModelTheory.BackAndForth.RelationalCategory
public import PaperLib.ModelTheory.BackAndForth.GameComonad
public import PaperLib.ModelTheory.BackAndForth.PosExistential
public import PaperLib.ModelTheory.BackAndForth.CountingLogic

import Mathlib.Data.List.OfFn

/-!
# Ehrenfeucht–Fraïssé Comonad Equivalences, Counting Logic, and Equality Collapse

This module establishes the logical characterizations of co-Kleisli equivalence (`HomEquiv`)
and co-Kleisli isomorphism (`CokleisliIso`) for the `k`-round Ehrenfeucht–Fraïssé game comonad
`efComonad L k` on `Struc.{max u w} L`:

1. **One-sided simulation characterization**: homomorphisms `efObj L k A ⟶ B` correspond to
   `L.OneSidedEFSim false k Fin.elim0 Fin.elim0`, and homomorphisms between the
   equality-expanded structures `A.withEqRel` and `B.withEqRel` correspond to
   `L.OneSidedEFSim true k Fin.elim0 Fin.elim0`, across all signatures and cardinalities.
2. **Positive existential equivalences and constant-count dichotomy**: over finite relational
   signatures with constants, `(efComonad L k).HomEquiv A B` coincides with
   `L.EqFreePosExistentialEquiv k A B`, while `(efComonad L.withEqRel k).HomEquiv A.withEqRel
   B.withEqRel` coincides with `L.PosExistentialEquiv k A B`. When `[Subsingleton L.Constants]`,
   the two coincide sharply, whereas for `twoConstLanguage` (two constants), `HomEquiv` holds
   without `withEqRel` and fails with it.
3. **Bijective games, counting logic, and Cokleisli isomorphism**: across all signatures and
   structures, `(efComonad L.withEqRel k).CokleisliIso A.withEqRel B.withEqRel` is equivalent to
   `L.BijectiveEFEquiv k Fin.elim0 Fin.elim0`, and over finite structures to rank-`k` counting
   first-order equivalence `L.CountingRankEquiv k Fin.elim0 Fin.elim0`.
4. **Non-degenerate separation witness**: over `Language.empty` for `k = 1`, `Fin 2` and `Fin 3`
   are `HomEquiv`-equivalent for `efComonad Language.empty.withEqRel 1` but not `CokleisliIso`.

## Main declarations

- `FirstOrder.Language.nonempty_efHom_iff_oneSidedEFSim`,
  `FirstOrder.Language.efComonad_homEquiv_iff_oneSidedEFSim`,
  `FirstOrder.Language.nonempty_efWithEqRelHom_iff_oneSidedEFSim`,
  `FirstOrder.Language.efComonad_withEqRel_homEquiv_iff_oneSidedEFSim`
- `FirstOrder.Language.eqFreePosExistentialEquiv_iff_efComonad_homEquiv`,
  `FirstOrder.Language.posExistentialEquiv_iff_efComonad_withEqRel_homEquiv`,
  `FirstOrder.Language.nonempty_efWithEqRelHom_of_efHom_of_subsingleton`,
  `FirstOrder.Language.efComonad_homEquiv_iff_withEqRel_of_subsingleton`,
  `FirstOrder.Language.posExistentialEquiv_iff_efComonad_homEquiv_of_subsingleton`,
  `FirstOrder.Language.posExistentialEquiv_iff_eqFreePosExistentialEquiv_of_subsingleton`
- `FirstOrder.Language.twoConst_efComonad_homEquiv`,
  `FirstOrder.Language.not_twoConst_efComonad_withEqRel_homEquiv`
- `FirstOrder.Language.efComonad_withEqRel_cokleisliIso_iff_bijectiveEFEquiv`,
  `FirstOrder.Language.countingRankEquiv_iff_efComonad_withEqRel_cokleisliIso`
- `FirstOrder.Language.finTwo_finThree_efComonad_homEquiv_not_cokleisliIso`
-/

public section

open CategoryTheory

namespace FirstOrder.Language

universe u v w

/-! ### Private prefix-word, tree-homomorphism, deduplication, and `withEqRel` helpers -/

section PrivateHelpers

private lemma list_ofFn_ne_nil {α : Type*} {n : ℕ} (hn : 0 < n) (a : Fin n → α) :
    List.ofFn a ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_ofFn, List.length_nil] at this
  omega

private def prefixWord {α : Type*} {k n : ℕ} (hn : n ≤ k) (a : Fin n → α) (i : Fin n) :
    EFWord k α :=
  ⟨List.ofFn (fun j : Fin (i.1 + 1) ↦ a (Fin.castLE i.2 j)),
    list_ofFn_ne_nil (Nat.succ_pos _) _,
    by simpa only [List.length_ofFn] using Nat.le_trans (Nat.succ_le_of_lt i.2) hn⟩

private def tupleToEFWord {α : Type*} {k n : ℕ} (hn : 0 < n) (hk : n ≤ k) (a : Fin n → α) :
    EFWord k α :=
  ⟨List.ofFn a, list_ofFn_ne_nil hn a, by simpa only [List.length_ofFn] using hk⟩

private def snocWord {α : Type*} {k n : ℕ} (hk : n + 1 ≤ k) (a : Fin n → α) (x : α) :
    EFWord k α :=
  tupleToEFWord (Nat.succ_pos n) hk (Fin.snoc a x)

private lemma prefixWord_last {α : Type*} {k n : ℕ} (hk : n + 1 ≤ k) (a : Fin n → α) (x : α) :
    prefixWord hk (Fin.snoc a x) (Fin.last n) = snocWord hk a x := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [prefixWord, snocWord, tupleToEFWord]
  · intro i _ _
    simp only [prefixWord, snocWord, tupleToEFWord, List.getElem_ofFn]
    exact congrArg (Fin.snoc a x) (Fin.ext rfl)

private lemma prefixWord_castSucc {α : Type*} {k n : ℕ} (hk : n + 1 ≤ k) (a : Fin n → α)
    (x : α) (i : Fin n) :
    prefixWord hk (Fin.snoc a x) i.castSucc = prefixWord (Nat.le_of_succ_le hk) a i := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [prefixWord]
  · intro j hj₁ _
    have hj : j < i.1 + 1 := by
      simpa only [prefixWord, List.length_ofFn, Fin.val_castSucc] using hj₁
    simp only [prefixWord, List.getElem_ofFn]
    have hlt : j < n := Nat.lt_of_lt_of_le hj i.2
    have hcast : Fin.castLE i.castSucc.2 ⟨j, hj⟩ = (⟨j, hlt⟩ : Fin n).castSucc := Fin.ext rfl
    have hcast' : Fin.castLE i.2 ⟨j, hj⟩ = ⟨j, hlt⟩ := Fin.ext rfl
    rw [hcast, hcast', Fin.snoc_castSucc]

private lemma prefixWord_prefix {α : Type*} {k n : ℕ} (hn : n ≤ k) (a : Fin n → α) {i j : Fin n}
    (hij : i ≤ j) : (prefixWord hn a i).1 <+: (prefixWord hn a j).1 := by
  rw [List.prefix_iff_getElem?]
  intro m hm
  have hm' : m < i.1 + 1 := by simpa only [prefixWord, List.length_ofFn] using hm
  have hmj : m < (prefixWord hn a j).1.length := by
    simp only [prefixWord, List.length_ofFn]
    exact Nat.lt_of_lt_of_le hm' (Nat.succ_le_succ hij)
  rw [List.getElem?_eq_getElem hmj]
  simp only [prefixWord, List.getElem_ofFn]
  exact congrArg (some ∘ a) (Fin.ext rfl)

private lemma prefixWord_getLast {α : Type*} {k n : ℕ} (hn : n ≤ k) (a : Fin n → α) (i : Fin n) :
    (prefixWord hn a i).1.getLast (prefixWord hn a i).2.1 = a i := by
  rw [List.getLast_eq_getElem]
  simp only [prefixWord, List.length_ofFn, List.getElem_ofFn]
  exact congrArg a (Fin.ext (Nat.add_sub_cancel i.1 1))

private lemma prefix_or_prefix_of_prefixes {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  have aux : ∀ {a b : List α}, a <+: l → b <+: l → a.length ≤ b.length → a <+: b := by
    intro a b ha hb hle
    have ha' : a = l.take a.length := by obtain ⟨r, rfl⟩ := ha; rw [List.take_left]
    have hb' : b = l.take b.length := by obtain ⟨r, rfl⟩ := hb; rw [List.take_left]
    rw [ha', hb']
    have htake : l.take a.length = (l.take b.length).take a.length := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htake]
    exact List.take_prefix _ _
  rcases le_total l₁.length l₂.length with hle | hle
  · exact Or.inl (aux h₁ h₂ hle)
  · exact Or.inr (aux h₂ h₁ hle)

private lemma exists_max_inl_of_pairwise_prefix {L : Language.{u, v}} {k : ℕ} {A : Type w} :
    ∀ {l : ℕ} (s : Fin l → EFCarr L k A),
      (∀ i j w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ →
        w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) →
      (∀ i, ∃ c, s i = Sum.inr c) ∨
        (∃ (i₀ : Fin l) (w₀ : EFWord k A),
          s i₀ = Sum.inl w₀ ∧ ∀ j w, s j = Sum.inl w → w.1 <+: w₀.1)
  | 0, _, _ => Or.inl fun i ↦ i.elim0
  | l + 1, s, hcomp => by
    have hinit := exists_max_inl_of_pairwise_prefix (Fin.init s) fun i j w₁ w₂ hi hj ↦
      hcomp i.castSucc j.castSucc w₁ w₂ hi hj
    rcases hinit with hconst | ⟨i₀, w₀, hi₀, hmax₀⟩
    · cases hlast : s (Fin.last l) with
      | inr c =>
        left
        intro i
        induction i using Fin.lastCases with
        | last => exact ⟨c, hlast⟩
        | cast j => exact hconst j
      | inl w =>
        right
        refine ⟨Fin.last l, w, hlast, fun j w' hj ↦ ?_⟩
        induction j using Fin.lastCases with
        | last =>
          rw [hlast] at hj
          cases Sum.inl.inj hj
          exact List.prefix_refl _
        | cast j' =>
          obtain ⟨c, hc⟩ := hconst j'
          have h' : s j'.castSucc = Sum.inr c := hc
          rw [h'] at hj
          cases hj
    · cases hlast : s (Fin.last l) with
      | inr c =>
        right
        refine ⟨i₀.castSucc, w₀, hi₀, fun j w hj ↦ ?_⟩
        induction j using Fin.lastCases with
        | last =>
          rw [hlast] at hj
          cases hj
        | cast j' => exact hmax₀ j' w hj
      | inl w =>
        right
        rcases hcomp i₀.castSucc (Fin.last l) w₀ w hi₀ hlast with h0w | hw0
        · refine ⟨Fin.last l, w, hlast, fun j w' hj ↦ ?_⟩
          induction j using Fin.lastCases with
          | last =>
            rw [hlast] at hj
            cases Sum.inl.inj hj
            exact List.prefix_refl _
          | cast j' => exact (hmax₀ j' w' hj).trans h0w
        · refine ⟨i₀.castSucc, w₀, hi₀, fun j w' hj ↦ ?_⟩
          induction j using Fin.lastCases with
          | last =>
            rw [hlast] at hj
            cases Sum.inl.inj hj
            exact hw0
          | cast j' => exact hmax₀ j' w' hj

private lemma prefixTree_castLE_apply {k : ℕ} {A B : Type*}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (hinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a)) :
    ∀ {n m : ℕ} (hm : m ≤ n) (hn : n ≤ k) (a : Fin n → A) (i : Fin m),
      F m (Nat.le_trans hm hn) (fun j ↦ a (Fin.castLE hm j)) i = F n hn a (Fin.castLE hm i)
  | 0, m, hm, _, _, i => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact i.elim0
  | n + 1, m, hm, hn, a, i => by
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hres := prefixTree_castLE_apply F hinit hle (Nat.le_of_succ_le hn) (Fin.init a) i
      change F m (Nat.le_trans hm hn) (fun j ↦ a (Fin.castLE hm j)) i =
        Fin.init (F (n + 1) hn a) (Fin.castLE hle i)
      rw [hinit n hn a]
      exact hres
    · have heq : (fun j : Fin (n + 1) ↦ a (Fin.castLE le_rfl j)) = a := by
        ext j
        rfl
      rw [heq]
      rfl

private def efHomFunOfPrefixTree {L : Language.{u, v}} {k : ℕ} {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B)) :
    EFCarr L k A.carrier → B.carrier
  | Sum.inr ⟨c⟩ => Structure.funMap (L := L) c Fin.elim0
  | Sum.inl w =>
      F w.1.length w.2.2 (fun i ↦ w.1[i])
        ⟨w.1.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil w.2.1) Nat.one_pos⟩

private lemma efHomFunOfPrefixTree_eq_of_prefix {L : Language.{u, v}} {k : ℕ}
    {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (hinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a))
    {w₁ w₂ : EFWord k A.carrier} (hpre : w₁.1 <+: w₂.1) {i : ℕ}
    (hi₁ : i < w₁.1.length) (hi₂ : i < w₂.1.length) :
    F w₁.1.length w₁.2.2 (fun j ↦ w₁.1[j]) ⟨i, hi₁⟩ =
      F w₂.1.length w₂.2.2 (fun j ↦ w₂.1[j]) ⟨i, hi₂⟩ := by
  have hm : w₁.1.length ≤ w₂.1.length := hpre.length_le
  have htake : (fun j : Fin w₁.1.length ↦ w₂.1[(Fin.castLE hm j).1]) = fun j ↦ w₁.1[j] := by
    ext j
    exact (List.IsPrefix.getElem hpre j.2).symm
  have hres := prefixTree_castLE_apply F hinit hm w₂.2.2 (fun j ↦ w₂.1[j]) ⟨i, hi₁⟩
  change F w₁.1.length w₁.2.2 (fun j ↦ w₁.1[j]) ⟨i, hi₁⟩ =
    F w₂.1.length w₂.2.2 (fun j ↦ w₂.1[j]) ⟨i, hi₂⟩
  rw [← htake]
  exact hres

private def efHomOfPrefixTree {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (hinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a))
    (hpres : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A), L.AtomicPreserves false a (F n hn a)) :
    efObj L k A ⟶ B :=
  Struc.ofHom
    { toFun := efHomFunOfPrefixTree F
      map_fun' := fun {n} fn _ ↦ by
        match n, fn with
        | 0, c =>
          change Structure.funMap (L := L) c Fin.elim0 = Structure.funMap (L := L) c _
          congr 1
          funext i
          exact i.elim0
        | n + 1, fn =>
          exact (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim fn
      map_rel' := fun {l} R (s : Fin l → EFCarr L k A.carrier) hs ↦ by
        have hs' :
            (∀ i j w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
              Structure.RelMap R (efCounitFun (L := L) (k := k) ∘ s) := hs
        rcases exists_max_inl_of_pairwise_prefix s hs'.1 with hconst | ⟨i₀, w₀, _, hmax⟩
        · choose cs hcs using hconst
          let t : Fin l → Fin 0 ⊕ L.Constants := fun i ↦ .inr (cs i).down
          have hcounit : efCounitFun ∘ s = evalVarOrConst (L := L) (Fin.elim0 : Fin 0 → A) ∘ t := by
            funext i
            change efCounitFun (s i) = _
            rw [hcs i]
            rfl
          have hval : (fun i ↦ efHomFunOfPrefixTree F (s i)) =
              evalVarOrConst (L := L) (F 0 (Nat.zero_le k) Fin.elim0) ∘ t := by
            funext i
            rw [hcs i]
            rfl
          change Structure.RelMap R (fun i ↦ efHomFunOfPrefixTree F (s i))
          rw [hval]
          exact (hpres 0 (Nat.zero_le k) Fin.elim0).1 R t (hcounit ▸ hs'.2)
        · let n := w₀.1.length
          let a : Fin n → A := fun j ↦ w₀.1[j]
          let b : Fin n → B := F n w₀.2.2 a
          let t : Fin l → Fin n ⊕ L.Constants := fun i ↦
            match hsi : s i with
            | Sum.inr ⟨c⟩ => .inr c
            | Sum.inl w =>
              have hlen : w.1.length - 1 < n := by
                have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2.1
                have hle : w.1.length ≤ n := (hmax i w hsi).length_le
                omega
              .inl ⟨w.1.length - 1, hlen⟩
          have ht_inl : ∀ (i : Fin l) (w : EFWord k A.carrier) (hsi : s i = Sum.inl w),
              t i = .inl ⟨w.1.length - 1, by
                have hpos := List.length_pos_of_ne_nil w.2.1
                have hle := (hmax i w hsi).length_le
                omega⟩ := fun i w hsi ↦ by
            dsimp only [t]
            split
            · rename_i c hmatch
              exact False.elim (by cases hsi.symm.trans hmatch)
            · rename_i w' hmatch
              have hw : w' = w := Sum.inl.inj (hmatch.symm.trans hsi)
              subst hw
              rfl
          have ht_inr : ∀ (i : Fin l) (c : L.Constants), s i = Sum.inr ⟨c⟩ → t i = .inr c :=
            fun i c hsi ↦ by
              dsimp only [t]
              split
              · rename_i c' hmatch
                have hc' : (⟨c'⟩ : ULift.{max u w} L.Constants) = ⟨c⟩ :=
                  Sum.inr.inj (hmatch.symm.trans hsi)
                cases hc'
                rfl
              · rename_i w' hmatch
                exact False.elim (by cases hsi.symm.trans hmatch)
          have hcounit : efCounitFun ∘ s = evalVarOrConst (L := L) a ∘ t := by
            funext i
            change efCounitFun (s i) = evalVarOrConst (L := L) a (t i)
            cases hsi : s i with
            | inr c =>
              rcases c with ⟨c⟩
              rw [ht_inr i c hsi]
              rfl
            | inl w =>
              rw [ht_inl i w hsi]
              simp only [efCounitFun_inl, evalVarOrConst_inl, a]
              rw [List.getLast_eq_getElem]
              simpa using List.IsPrefix.getElem (hmax i w hsi)
                (Nat.sub_lt (List.length_pos_of_ne_nil w.2.1) Nat.one_pos)
          have hval : (fun i ↦ efHomFunOfPrefixTree F (s i)) = evalVarOrConst (L := L) b ∘ t := by
            funext i
            change efHomFunOfPrefixTree F (s i) = evalVarOrConst (L := L) b (t i)
            cases hsi : s i with
            | inr c =>
              rcases c with ⟨c⟩
              rw [ht_inr i c hsi]
              rfl
            | inl w =>
              rw [ht_inl i w hsi]
              simp only [efHomFunOfPrefixTree, evalVarOrConst_inl, b, a]
              exact efHomFunOfPrefixTree_eq_of_prefix F hinit (hmax i w hsi) _ _
          change Structure.RelMap R (fun i ↦ efHomFunOfPrefixTree F (s i))
          rw [hval]
          exact (hpres n w₀.2.2 a).1 R t (hcounit ▸ hs'.2) }

private lemma efHomOfPrefixTree_apply_inl {L : Language.{u, v}} [L.IsRelationalWithConstants]
    {k : ℕ} {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (hinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a))
    (hpres : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A), L.AtomicPreserves false a (F n hn a))
    (w : EFWord k A.carrier) :
    efHomOfPrefixTree F hinit hpres (Sum.inl w) =
      F w.1.length w.2.2 (fun i ↦ w.1[i])
        ⟨w.1.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil w.2.1) Nat.one_pos⟩ :=
  rfl

private lemma efHom_apply_const {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (f : efObj L k A ⟶ B) (c : L.Constants) :
    f (Sum.inr ⟨c⟩) = Structure.funMap (L := L) (M := B) c Fin.elim0 := by
  have hfun := (Struc.toHom f).map_fun (n := 0) c Fin.elim0
  have hz : (f ∘ Fin.elim0 : Fin 0 → B.carrier) = Fin.elim0 := funext fun i ↦ i.elim0
  change f (Sum.inr ⟨c⟩) = Structure.funMap (L := L) (M := B) c (f ∘ Fin.elim0) at hfun
  rw [hz] at hfun
  exact hfun

private lemma evalVarOrConst_withEqRel {L : Language.{u, v}} (A : Struc.{max u w} L)
    {n : ℕ} (a : Fin n → A) (x : Fin n ⊕ L.withEqRel.Constants) :
    evalVarOrConst (L := L.withEqRel) (M := A.withEqRel) a x =
      evalVarOrConst (L := L) (M := A) a x := by
  cases x with
  | inl _ => rfl
  | inr c => exact Struc.withEqRel_funMap A c Fin.elim0

private lemma atomicPreserves_withEqRel_false_iff_true {L : Language.{u, v}}
    {A B : Struc.{max u w} L} {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    L.withEqRel.AtomicPreserves false (M := A.withEqRel) (N := B.withEqRel) a b ↔
      L.AtomicPreserves true (M := A) (N := B) a b := by
  have hA : ∀ {l : ℕ} (g : Fin l → Fin n ⊕ L.withEqRel.Constants),
      evalVarOrConst (L := L.withEqRel) (M := A.withEqRel) a ∘ g =
        evalVarOrConst (L := L) (M := A) a ∘ g :=
    fun g ↦ funext fun i ↦ evalVarOrConst_withEqRel A a (g i)
  have hB : ∀ {l : ℕ} (g : Fin l → Fin n ⊕ L.withEqRel.Constants),
      evalVarOrConst (L := L.withEqRel) (M := B.withEqRel) b ∘ g =
        evalVarOrConst (L := L) (M := B) b ∘ g :=
    fun g ↦ funext fun i ↦ evalVarOrConst_withEqRel B b (g i)
  constructor
  · intro h
    refine ⟨fun {l} R g hR ↦ ?_, fun _ x y hxy ↦ ?_⟩
    · have h' := h.1 ((withEqRel.ofRel L).onRelation R) g
      change Structure.RelMap (L := L.withEqRel) (M := A.withEqRel)
          ((withEqRel.ofRel L).onRelation R) _ →
        Structure.RelMap (L := L.withEqRel) (M := B.withEqRel)
          ((withEqRel.ofRel L).onRelation R) _ at h'
      rw [hA g, hB g, Struc.withEqRel_relMap_ofRel, Struc.withEqRel_relMap_ofRel] at h'
      exact h' hR
    · let g : Fin 2 → Fin n ⊕ L.withEqRel.Constants := fun i ↦ if i = 0 then x else y
      have h' := h.1 (withEqRel.eqRel L) g
      change Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) (withEqRel.eqRel L) _ →
        Structure.RelMap (L := L.withEqRel) (M := B.withEqRel) (withEqRel.eqRel L) _ at h'
      rw [hA g, hB g, Struc.withEqRel_relMap_eqRel, Struc.withEqRel_relMap_eqRel] at h'
      exact h' (show (evalVarOrConst (L := L) a ∘ g) 0 = (evalVarOrConst (L := L) a ∘ g) 1 from hxy)
  · intro h
    refine ⟨fun {l} R g hR ↦ ?_, fun hw ↦ Bool.noConfusion hw⟩
    change Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) R _ at hR
    rw [hA g] at hR
    rw [hB g]
    match l, R with
    | 0, (R : L.Relations 0) => exact h.1 R g hR
    | 1, (R : L.Relations 1) => exact h.1 R g hR
    | 2, none => exact h.2 rfl (g 0) (g 1) hR
    | 2, some R => exact h.1 R g hR
    | _ + 3, (R : L.Relations _) => exact h.1 R g hR

private lemma oneSidedEFSim_withEqRel_false_iff_true {L : Language.{u, v}}
    {A B : Struc.{max u w} L} :
    ∀ (k : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      L.withEqRel.OneSidedEFSim false (M := A.withEqRel) (N := B.withEqRel) k a b ↔
        L.OneSidedEFSim true (M := A) (N := B) k a b
  | 0, _, a, b => atomicPreserves_withEqRel_false_iff_true a b
  | k + 1, _, a, b => by
    change (L.withEqRel.AtomicPreserves false (M := A.withEqRel) (N := B.withEqRel) a b ∧
        ∀ x : A.withEqRel, ∃ y : B.withEqRel,
          L.withEqRel.OneSidedEFSim false (M := A.withEqRel) (N := B.withEqRel) k
            (Fin.snoc a x) (Fin.snoc b y)) ↔
      (L.AtomicPreserves true (M := A) (N := B) a b ∧
        ∀ x : A, ∃ y : B, L.OneSidedEFSim true (M := A) (N := B) k (Fin.snoc a x) (Fin.snoc b y))
    rw [atomicPreserves_withEqRel_false_iff_true]
    exact and_congr_right fun _ ↦ forall_congr' fun x ↦
      exists_congr fun y ↦ oneSidedEFSim_withEqRel_false_iff_true k (Fin.snoc a x) (Fin.snoc b y)

private lemma atomicPreserves_false_of_efHom_prefixes {L : Language.{u, v}}
    [L.IsRelationalWithConstants] {A B : Struc.{max u w} L} {k n : ℕ} (hle : n ≤ k)
    (f : efObj L k A ⟶ B) (a : Fin n → A) (b : Fin n → B)
    (hb : ∀ i : Fin n, b i = f (Sum.inl (prefixWord hle a i))) :
    L.AtomicPreserves false a b := by
  let gWord : Fin n ⊕ L.Constants → EFCarr L k A.carrier := fun
    | .inl i => Sum.inl (prefixWord hle a i)
    | .inr c => Sum.inr ⟨c⟩
  have hcounit : ∀ x : Fin n ⊕ L.Constants,
      efCounitFun (L := L) (k := k) (A := A.carrier) (gWord x) = evalVarOrConst (L := L) a x :=
    fun
      | .inl i => prefixWord_getLast hle a i
      | .inr _ => rfl
  have hval : ∀ x : Fin n ⊕ L.Constants, f (gWord x) = evalVarOrConst (L := L) b x := fun
    | .inl i => (hb i).symm
    | .inr c => efHom_apply_const f c
  refine ⟨fun {l} R t hR ↦ ?_, fun hw ↦ Bool.noConfusion hw⟩
  have hrel_ef : Structure.RelMap (L := L) (M := efObj L k A) R (gWord ∘ t) := by
    refine ⟨fun i j w₁ w₂ hwi hwj ↦ ?_, ?_⟩
    · change gWord (t i) = Sum.inl w₁ at hwi
      change gWord (t j) = Sum.inl w₂ at hwj
      cases hti : t i with
      | inr _ => rw [hti] at hwi; cases hwi
      | inl p₁ =>
        cases htj : t j with
        | inr _ => rw [htj] at hwj; cases hwj
        | inl p₂ =>
          rw [hti] at hwi; rw [htj] at hwj
          cases Sum.inl.inj hwi; cases Sum.inl.inj hwj
          rcases le_total p₁ p₂ with h₁₂ | h₂₁
          · exact Or.inl (prefixWord_prefix hle a h₁₂)
          · exact Or.inr (prefixWord_prefix hle a h₂₁)
    · convert hR using 1
      funext i
      exact hcounit (t i)
  have hf := (Struc.toHom f).map_rel R (gWord ∘ t) hrel_ef
  convert hf using 1
  funext i
  exact (hval (t i)).symm

private def takeUntilList {α : Type*} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: t => if a = x then [a] else a :: takeUntilList x t

private lemma takeUntilList_prefix {α : Type*} [DecidableEq α] (x : α) (l : List α) :
    takeUntilList x l <+: l := by
  induction l with
  | nil => simp [takeUntilList]
  | cons a t ih =>
    dsimp only [takeUntilList]
    split_ifs with h
    · exact ⟨t, by simp [h]⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

private lemma takeUntilList_eq_of_prefix {α : Type*} [DecidableEq α] {x : α}
    {l₁ l₂ : List α} (hpre : l₁ <+: l₂) (hx : x ∈ l₁) :
    takeUntilList x l₁ = takeUntilList x l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at hx
  | cons a t₁ ih =>
    obtain ⟨r, hr⟩ := hpre
    rw [List.cons_append] at hr
    subst hr
    dsimp only [takeUntilList]
    split_ifs with h
    · rfl
    · have hxt : x ∈ t₁ := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact (h rfl).elim
        · exact ht
      exact congrArg (a :: ·) (ih (List.prefix_append t₁ r) hxt)

private def dedupNonConstAcc {α : Type*} (P : α → Prop) [DecidablePred P] [DecidableEq α]
    (seen : List α) : List α → List α
  | [] => []
  | a :: t =>
    if P a ∨ a ∈ seen then dedupNonConstAcc P seen t
    else a :: dedupNonConstAcc P (seen ++ [a]) t

private lemma dedupNonConstAcc_length_le {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] (seen l : List α) :
    (dedupNonConstAcc P seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp [dedupNonConstAcc]
  | cons a t ih =>
    dsimp only [dedupNonConstAcc]
    split_ifs
    · exact (ih seen).trans (Nat.le_succ _)
    · simpa only [List.length_cons] using Nat.succ_le_succ (ih (seen ++ [a]))

private lemma dedupNonConstAcc_prefix_append {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] (seen l₁ l₂ : List α) :
    dedupNonConstAcc P seen l₁ <+: dedupNonConstAcc P seen (l₁ ++ l₂) := by
  induction l₁ generalizing seen with
  | nil => simp [dedupNonConstAcc]
  | cons a t ih =>
    rw [List.cons_append]
    dsimp only [dedupNonConstAcc]
    split_ifs
    · exact ih seen
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih (seen ++ [a])⟩

private lemma dedupNonConstAcc_prefix {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] {l₁ l₂ : List α} (hpre : l₁ <+: l₂) :
    dedupNonConstAcc P [] l₁ <+: dedupNonConstAcc P [] l₂ := by
  obtain ⟨r, rfl⟩ := hpre
  exact dedupNonConstAcc_prefix_append P [] l₁ r

private lemma dedupNonConstAcc_takeUntil_getLast? {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] {x : α} (hxP : ¬ P x) (seen l : List α) (hx : x ∈ l) (hxseen : x ∉ seen) :
    (dedupNonConstAcc P seen (takeUntilList x l)).getLast? = some x := by
  induction l generalizing seen with
  | nil => simp at hx
  | cons a t ih =>
    dsimp only [takeUntilList]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, dedupNonConstAcc]
      have hcond : ¬ (P a ∨ a ∈ seen) := fun h ↦ h.elim hxP hxseen
      simp [hcond]
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact (hax rfl).elim
        · exact ht
      simp only [hax, ↓reduceIte, dedupNonConstAcc]
      split_ifs with h
      · exact ih seen hxt hxseen
      · have hxseen' : x ∉ seen ++ [a] := by simp [hxseen, Ne.symm hax]
        have hrec := ih (seen ++ [a]) hxt hxseen'
        cases hlist : dedupNonConstAcc P (seen ++ [a]) (takeUntilList x t) with
        | nil => simp [hlist] at hrec
        | cons b bs =>
          rw [hlist] at hrec
          rw [List.getLast?_cons_cons]
          exact hrec

private lemma dedupNonConstAcc_takeUntil_ne_nil {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] {x : α} (hxP : ¬ P x) (seen l : List α) (hx : x ∈ l) (hxseen : x ∉ seen) :
    dedupNonConstAcc P seen (takeUntilList x l) ≠ [] := by
  intro hnil
  have h := dedupNonConstAcc_takeUntil_getLast? P hxP seen l hx hxseen
  simp [hnil] at h

private lemma dedupNonConstAcc_takeUntil_getLast {α : Type*} (P : α → Prop) [DecidablePred P]
    [DecidableEq α] {x : α} (hxP : ¬ P x) (seen l : List α) (hx : x ∈ l) (hxseen : x ∉ seen) :
    (dedupNonConstAcc P seen (takeUntilList x l)).getLast
      (dedupNonConstAcc_takeUntil_ne_nil P hxP seen l hx hxseen) = x := by
  have h := dedupNonConstAcc_takeUntil_getLast? P hxP seen l hx hxseen
  rw [List.getLast?_eq_some_getLast (dedupNonConstAcc_takeUntil_ne_nil P hxP seen l hx hxseen)] at h
  exact Option.some.inj h

private noncomputable def simTreeStep {L : Language.{u, v}} {A B : Struc.{max u w} L} {k : ℕ}
    (hsim : L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    ∀ (n : ℕ), n ≤ k →
      { F : (Fin n → A) → (Fin n → B) // ∀ a : Fin n → A, L.OneSidedEFSim false (k - n) a (F a) }
  | 0, _ =>
    ⟨fun _ ↦ Fin.elim0, fun a ↦ by
      have ha : a = Fin.elim0 := funext fun i ↦ i.elim0
      simpa only [ha, Nat.sub_zero] using hsim⟩
  | m + 1, hm => by
    classical
    let prev := simTreeStep hsim m (Nat.le_of_succ_le hm)
    let fPrev : (Fin m → A) → (Fin m → B) := prev.1
    have hfPrev : ∀ a₀ : Fin m → A, L.OneSidedEFSim false (k - m) a₀ (fPrev a₀) := prev.2
    have hsucc : ∀ (a₀ : Fin m → A) (x : A),
        ∃ y : B, L.OneSidedEFSim false (k - (m + 1)) (Fin.snoc a₀ x) (Fin.snoc (fPrev a₀) y) :=
      fun a₀ x ↦ by
        have hstep : L.OneSidedEFSim false ((k - (m + 1)) + 1) a₀ (fPrev a₀) := by
          convert hfPrev a₀ using 2
          omega
        rw [oneSidedEFSim_succ] at hstep
        exact hstep.2 x
    let F : (Fin (m + 1) → A) → (Fin (m + 1) → B) := fun a ↦
      Fin.snoc (fPrev (Fin.init a))
        (Classical.choose (hsucc (Fin.init a) (a (Fin.last m))))
    refine ⟨F, fun a ↦ ?_⟩
    have hsp := Classical.choose_spec (hsucc (Fin.init a) (a (Fin.last m)))
    convert hsp using 2
    exact (Fin.snoc_init_self a).symm

private lemma simTreeStep_init {L : Language.{u, v}} {A B : Struc.{max u w} L} {k : ℕ}
    (hsim : L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A) :
    Fin.init ((simTreeStep hsim (m + 1) hm).1 a) =
      (simTreeStep hsim m (Nat.le_of_succ_le hm)).1 (Fin.init a) := by
  dsimp only [simTreeStep]
  exact Fin.init_snoc _ _

end PrivateHelpers

/-! ### 1. One-sided EF simulation vs `efComonad` homomorphisms -/

section OneSidedSim

variable {L : Language.{u, v}} [L.IsRelationalWithConstants]

private lemma oneSidedEFSim_false_of_efHom_aux {A B : Struc.{max u w} L} {k : ℕ}
    (f : efObj L k A ⟶ B) :
    ∀ (m n : ℕ) (hnm : n + m ≤ k) (a : Fin n → A) (b : Fin n → B),
      (∀ i : Fin n, b i = f (Sum.inl (prefixWord (Nat.le_trans (Nat.le_add_right n m) hnm) a i))) →
      L.OneSidedEFSim false m a b
  | 0, n, hnm, a, b, hb =>
    atomicPreserves_false_of_efHom_prefixes (Nat.le_trans (Nat.le_add_right n 0) hnm) f a b hb
  | m + 1, n, hnm, a, b, hb => by
    rw [oneSidedEFSim_succ]
    refine ⟨atomicPreserves_false_of_efHom_prefixes
        (Nat.le_trans (Nat.le_add_right n (m + 1)) hnm) f a b hb, fun x ↦ ?_⟩
    let w : EFWord k A.carrier := snocWord (by omega) a x
    refine ⟨f (Sum.inl w),
      oneSidedEFSim_false_of_efHom_aux f m (n + 1) (by omega) (Fin.snoc a x)
        (Fin.snoc b (f (Sum.inl w))) (fun i ↦ ?_)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, prefixWord_last]
    · rw [Fin.snoc_castSucc, prefixWord_castSucc]
      exact hb j

/-- Existence of a co-Kleisli morphism `efObj L k A ⟶ B` is equivalent to a `k`-round
equality-free one-sided Ehrenfeucht–Fraïssé simulation from `A` to `B`. -/
theorem nonempty_efHom_iff_oneSidedEFSim (A B : Struc.{max u w} L) (k : ℕ) :
    Nonempty ((efComonad.{u, v, w} L k).obj A ⟶ B) ↔
      L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  constructor
  · rintro ⟨f⟩
    exact oneSidedEFSim_false_of_efHom_aux f k 0 (by omega) Fin.elim0 Fin.elim0
      (fun i ↦ i.elim0)
  · intro hsim
    exact ⟨efHomOfPrefixTree
      (fun n hn ↦ (simTreeStep hsim n hn).1)
      (fun m hm a ↦ simTreeStep_init hsim m hm a)
      (fun n hn a ↦ ((simTreeStep hsim n hn).2 a).atomicPreserves)⟩

/-- `efComonad`-homomorphism equivalence `HomEquiv A B` coincides with mutual `k`-round
equality-free one-sided Ehrenfeucht–Fraïssé simulation. -/
theorem efComonad_homEquiv_iff_oneSidedEFSim (A B : Struc.{max u w} L) (k : ℕ) :
    (efComonad.{u, v, w} L k).HomEquiv A B ↔
      L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        L.OneSidedEFSim false k (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A) := by
  rw [Comonad.homEquiv_iff, nonempty_efHom_iff_oneSidedEFSim,
    nonempty_efHom_iff_oneSidedEFSim]

/-- Existence of a co-Kleisli morphism between equality-expanded structures
`A.withEqRel` and `B.withEqRel` is equivalent to a `k`-round equality-preserving one-sided
simulation from `A` to `B`. -/
theorem nonempty_efWithEqRelHom_iff_oneSidedEFSim (A B : Struc.{max u w} L) (k : ℕ) :
    Nonempty ((efComonad.{u, v, w} L.withEqRel k).obj A.withEqRel ⟶ B.withEqRel) ↔
      L.OneSidedEFSim true k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) :=
  (nonempty_efHom_iff_oneSidedEFSim A.withEqRel B.withEqRel k).trans
    (oneSidedEFSim_withEqRel_false_iff_true k Fin.elim0 Fin.elim0)

/-- `efComonad`-homomorphism equivalence between equality-expanded structures `A.withEqRel` and
`B.withEqRel` coincides with mutual `k`-round equality-preserving one-sided simulation. -/
theorem efComonad_withEqRel_homEquiv_iff_oneSidedEFSim (A B : Struc.{max u w} L) (k : ℕ) :
    (efComonad.{u, v, w} L.withEqRel k).HomEquiv A.withEqRel B.withEqRel ↔
      L.OneSidedEFSim true k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ∧
        L.OneSidedEFSim true k (Fin.elim0 : Fin 0 → B) (Fin.elim0 : Fin 0 → A) := by
  rw [Comonad.homEquiv_iff, nonempty_efWithEqRelHom_iff_oneSidedEFSim,
    nonempty_efWithEqRelHom_iff_oneSidedEFSim]

end OneSidedSim

/-! ### 2. Positive existential equivalence and constant-count dichotomy -/

section PosExistentialCollapse

variable {L : Language.{u, v}} [L.IsRelationalWithConstants]

/-- Over a finite relational signature with constants, equality-free positive existential
equivalence of rank `k` coincides with `(efComonad L k).HomEquiv`. -/
theorem eqFreePosExistentialEquiv_iff_efComonad_homEquiv
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] (A B : Struc.{max u w} L) (k : ℕ) :
    L.EqFreePosExistentialEquiv k A B ↔ (efComonad.{u, v, w} L k).HomEquiv A B :=
  (eqFreePosExistentialEquiv_iff_oneSidedEFSim
      (IsRelationalWithConstants.isEmpty_functions_succ (L := L))).trans
    (efComonad_homEquiv_iff_oneSidedEFSim A B k).symm

/-- Over a finite relational signature with constants, positive existential equivalence of rank `k`
coincides with `(efComonad L.withEqRel k).HomEquiv` on equality-expanded structures. -/
theorem posExistentialEquiv_iff_efComonad_withEqRel_homEquiv
    [Finite (Σ l, L.Relations l)] [Finite L.Constants] (A B : Struc.{max u w} L) (k : ℕ) :
    L.PosExistentialEquiv k A B ↔
      (efComonad.{u, v, w} L.withEqRel k).HomEquiv A.withEqRel B.withEqRel :=
  (posExistentialEquiv_iff_oneSidedEFSim
      (IsRelationalWithConstants.isEmpty_functions_succ (L := L))).trans
    (efComonad_withEqRel_homEquiv_iff_oneSidedEFSim A B k).symm

/-- **Sharp collapse for at most one constant**: when `[Subsingleton L.Constants]`, any
co-Kleisli morphism `efObj L k A ⟶ B` lifts to a co-Kleisli morphism between the
equality-expanded structures `A.withEqRel` and `B.withEqRel`. -/
theorem nonempty_efWithEqRelHom_of_efHom_of_subsingleton [Subsingleton L.Constants]
    {A B : Struc.{max u w} L} {k : ℕ}
    (hf : Nonempty ((efComonad.{u, v, w} L k).obj A ⟶ B)) :
    Nonempty ((efComonad.{u, v, w} L.withEqRel k).obj A.withEqRel ⟶ B.withEqRel) := by
  classical
  rcases hf with ⟨f⟩
  let P : A.carrier → Prop := fun a ↦ ∃ c : L.Constants, a = Structure.funMap (L := L) c Fin.elim0
  let vWord : ∀ (w : EFWord k A.carrier), ¬ P (w.1.getLast w.2.1) → EFWord k A.carrier :=
    fun w hP ↦
      ⟨dedupNonConstAcc P [] (takeUntilList (w.1.getLast w.2.1) w.1),
        dedupNonConstAcc_takeUntil_ne_nil P hP [] w.1 (List.getLast_mem w.2.1) (by simp),
        (dedupNonConstAcc_length_le P [] _).trans
          ((takeUntilList_prefix (w.1.getLast w.2.1) w.1).length_le.trans w.2.2)⟩
  have hv_last : ∀ (w : EFWord k A.carrier) (hP : ¬ P (w.1.getLast w.2.1)),
      (vWord w hP).1.getLast (vWord w hP).2.1 = w.1.getLast w.2.1 :=
    fun w hP ↦
      dedupNonConstAcc_takeUntil_getLast P hP [] w.1 (List.getLast_mem w.2.1) (by simp)
  have hv_eq_of_prefix_of_last :
      ∀ (w₁ w₂ : EFWord k A.carrier) (hP₁ : ¬ P (w₁.1.getLast w₁.2.1))
        (hP₂ : ¬ P (w₂.1.getLast w₂.2.1)),
        (w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) →
        w₁.1.getLast w₁.2.1 = w₂.1.getLast w₂.2.1 →
        vWord w₁ hP₁ = vWord w₂ hP₂ := by
    intro w₁ w₂ hP₁ hP₂ hcomp hlast
    apply Subtype.ext
    dsimp only [vWord]
    rcases hcomp with h12 | h21
    · rw [takeUntilList_eq_of_prefix h12 (List.getLast_mem w₁.2.1), hlast]
    · rw [takeUntilList_eq_of_prefix h21 (List.getLast_mem w₂.2.1), ← hlast]
  have hv_comp :
      ∀ (w₁ w₂ : EFWord k A.carrier) (hP₁ : ¬ P (w₁.1.getLast w₁.2.1))
        (hP₂ : ¬ P (w₂.1.getLast w₂.2.1)),
        (w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) →
        (vWord w₁ hP₁).1 <+: (vWord w₂ hP₂).1 ∨ (vWord w₂ hP₂).1 <+: (vWord w₁ hP₁).1 := by
    intro w₁ w₂ hP₁ hP₂ hcomp
    rcases hcomp with h12 | h21
    · rcases prefix_or_prefix_of_prefixes
          ((takeUntilList_prefix (w₁.1.getLast w₁.2.1) w₁.1).trans h12)
          (takeUntilList_prefix (w₂.1.getLast w₂.2.1) w₂.1) with h | h
      · exact Or.inl (dedupNonConstAcc_prefix P h)
      · exact Or.inr (dedupNonConstAcc_prefix P h)
    · rcases prefix_or_prefix_of_prefixes
          (takeUntilList_prefix (w₁.1.getLast w₁.2.1) w₁.1)
          ((takeUntilList_prefix (w₂.1.getLast w₂.2.1) w₂.1).trans h21) with h | h
      · exact Or.inl (dedupNonConstAcc_prefix P h)
      · exact Or.inr (dedupNonConstAcc_prefix P h)
  let liftElt : EFCarr L.withEqRel k A.withEqRel.carrier → EFCarr L k A.carrier := fun
    | Sum.inr ⟨c⟩ => Sum.inr ⟨c⟩
    | Sum.inl w =>
        if hP : P (w.1.getLast w.2.1) then Sum.inr ⟨Classical.choose hP⟩
        else Sum.inl (vWord w hP)
  have hlift_counit : ∀ x : EFCarr L.withEqRel k A.withEqRel.carrier,
      efCounitFun (L := L) (k := k) (A := A.carrier) (liftElt x) =
        efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) x := by
    intro x
    cases x with
    | inr c =>
      rcases c with ⟨c⟩
      exact (Struc.withEqRel_funMap A c Fin.elim0).symm
    | inl w =>
      dsimp only [liftElt]
      split_ifs with hP
      · exact (Classical.choose_spec hP).symm
      · exact hv_last w hP
  have hlift_const_eq : ∀ x₁ x₂ : EFCarr L.withEqRel k A.withEqRel.carrier,
      efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) x₁ =
        efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) x₂ →
      (∀ w₁ w₂ : EFWord k A.carrier, x₁ = Sum.inl w₁ → x₂ = Sum.inl w₂ →
        w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) →
      f (liftElt x₁) = f (liftElt x₂) := by
    intro x₁ x₂ hc hcomp
    cases h₁ : liftElt x₁ with
    | inr c₁ =>
      rcases c₁ with ⟨c₁⟩
      cases h₂ : liftElt x₂ with
      | inr c₂ =>
        rcases c₂ with ⟨c₂⟩
        obtain rfl : c₁ = c₂ := Subsingleton.elim c₁ c₂
        rfl
      | inl v₂ =>
        exfalso
        cases x₂ with
        | inr c => simp [liftElt] at h₂
        | inl w₂ =>
          dsimp only [liftElt] at h₂
          split_ifs at h₂ with hP₂
          have hP₁ : P (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) x₁) := by
            have hc₁ := hlift_counit x₁
            rw [h₁, efCounitFun_inr] at hc₁
            exact ⟨c₁, hc₁.symm⟩
          rw [hc] at hP₁
          exact hP₂ hP₁
    | inl v₁ =>
      cases h₂ : liftElt x₂ with
      | inr c₂ =>
        rcases c₂ with ⟨c₂⟩
        exfalso
        cases x₁ with
        | inr c => simp [liftElt] at h₁
        | inl w₁ =>
          dsimp only [liftElt] at h₁
          split_ifs at h₁ with hP₁
          have hP₂ : P (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) x₂) := by
            have hc₂ := hlift_counit x₂
            rw [h₂, efCounitFun_inr] at hc₂
            exact ⟨c₂, hc₂.symm⟩
          rw [← hc] at hP₂
          exact hP₁ hP₂
      | inl v₂ =>
        cases x₁ with
        | inr c => simp [liftElt] at h₁
        | inl w₁ =>
          cases x₂ with
          | inr c => simp [liftElt] at h₂
          | inl w₂ =>
            dsimp only [liftElt] at h₁ h₂
            split_ifs at h₁ with hP₁
            split_ifs at h₂ with hP₂
            cases Sum.inl.inj h₁; cases Sum.inl.inj h₂
            rw [hv_eq_of_prefix_of_last w₁ w₂ hP₁ hP₂ (hcomp w₁ w₂ rfl rfl) hc]
  refine ⟨Struc.ofHom
    { toFun := fun x ↦ f (liftElt x)
      map_fun' := fun {n} fn s ↦ by
        match n, fn with
        | 0, (c : L.Constants) =>
          have hs0 : s = Fin.elim0 := funext fun i ↦ i.elim0
          rw [hs0]
          have h0 : Structure.funMap (L := L.withEqRel) (M := efObj L.withEqRel k A.withEqRel)
              c Fin.elim0 = Sum.inr ⟨c⟩ := rfl
          change f (liftElt (Structure.funMap (L := L.withEqRel)
            (M := efObj L.withEqRel k A.withEqRel) c Fin.elim0)) =
            Structure.funMap (L := L.withEqRel) (M :=
              B.withEqRel) c (fun i ↦ f (liftElt (Fin.elim0 i)))
          rw [h0, Struc.withEqRel_funMap B c]
          have hz : (fun i : Fin 0 ↦ f (liftElt (Fin.elim0 i))) = Fin.elim0 :=
            funext fun i ↦ i.elim0
          rw [hz]
          exact efHom_apply_const (L := L) (A := A) (B := B) f c
        | n + 1, fn =>
          exact (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim fn
      map_rel' := fun {l} R (s : Fin l → EFCarr L.withEqRel k A.withEqRel.carrier) hs ↦ by
        have hs' :
            (∀ i j w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
              Structure.RelMap (L := L.withEqRel) (M := A.withEqRel) R
                (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ s) := hs
        have hcomp_lift : ∀ i j u₁ u₂, (liftElt ∘ s) i = Sum.inl u₁ →
            (liftElt ∘ s) j = Sum.inl u₂ → u₁.1 <+: u₂.1 ∨ u₂.1 <+: u₁.1 := by
          intro i j u₁ u₂ hu₁ hu₂
          dsimp only [Function.comp_apply] at hu₁ hu₂
          cases hsi : s i with
          | inr c => rw [hsi] at hu₁; cases hu₁
          | inl w₁ =>
            cases hsj : s j with
            | inr c => rw [hsj] at hu₂; cases hu₂
            | inl w₂ =>
              rw [hsi] at hu₁; rw [hsj] at hu₂
              dsimp only [liftElt] at hu₁ hu₂
              split_ifs at hu₁ with hP₁
              split_ifs at hu₂ with hP₂
              cases Sum.inl.inj hu₁; cases Sum.inl.inj hu₂
              exact hv_comp w₁ w₂ hP₁ hP₂ (hs'.1 i j w₁ w₂ hsi hsj)
        change Structure.RelMap (L := L.withEqRel) (M := B.withEqRel) R
          (fun i ↦ f (liftElt (s i)))
        have hbase : ∀ {m : ℕ} (R₀ : L.Relations m)
            (s₀ : Fin m → EFCarr L.withEqRel k A.withEqRel.carrier),
            (∀ i j u₁ u₂, (liftElt ∘ s₀) i = Sum.inl u₁ → (liftElt ∘ s₀) j = Sum.inl u₂ →
              u₁.1 <+: u₂.1 ∨ u₂.1 <+: u₁.1) →
            Structure.RelMap (L := L) (M := A) R₀
              (efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ s₀) →
            Structure.RelMap (L := L) (M := B) R₀ (fun i ↦ f (liftElt (s₀ i))) := by
          intro m R₀ s₀ hcl hR₀
          have hc : efCounitFun (L := L) (k := k) (A := A.carrier) ∘ (liftElt ∘ s₀) =
              efCounitFun (L := L.withEqRel) (k := k) (A := A.withEqRel.carrier) ∘ s₀ :=
            funext fun i ↦ hlift_counit (s₀ i)
          exact (Struc.toHom f).map_rel R₀ (liftElt ∘ s₀) ⟨hcl, hc ▸ hR₀⟩
        match l, R with
        | 0, (R : L.Relations 0) => exact hbase R s hcomp_lift hs'.2
        | 1, (R : L.Relations 1) => exact hbase R s hcomp_lift hs'.2
        | 2, none =>
          change f (liftElt (s 0)) = f (liftElt (s 1))
          exact hlift_const_eq (s 0) (s 1) hs'.2 (hs'.1 0 1)
        | 2, some R => exact hbase R s hcomp_lift hs'.2
        | _ + 3, (R : L.Relations _) => exact hbase R s hcomp_lift hs'.2 }⟩

/-- **Sharp collapse for at most one constant**: when `[Subsingleton L.Constants]`,
`(efComonad L k).HomEquiv A B` coincides with `(efComonad L.withEqRel k).HomEquiv A.withEqRel
B.withEqRel`. -/
theorem efComonad_homEquiv_iff_withEqRel_of_subsingleton [Subsingleton L.Constants]
    (A B : Struc.{max u w} L) (k : ℕ) :
    (efComonad.{u, v, w} L k).HomEquiv A B ↔
      (efComonad.{u, v, w} L.withEqRel k).HomEquiv A.withEqRel B.withEqRel := by
  constructor
  · rintro ⟨hAB, hBA⟩
    exact ⟨nonempty_efWithEqRelHom_of_efHom_of_subsingleton hAB,
      nonempty_efWithEqRelHom_of_efHom_of_subsingleton hBA⟩
  · intro h
    rw [efComonad_withEqRel_homEquiv_iff_oneSidedEFSim] at h
    rw [efComonad_homEquiv_iff_oneSidedEFSim]
    exact ⟨h.1.of_true, h.2.of_true⟩

/-- Over a finite relational signature with at most one constant, rank-`k` positive existential
equivalence coincides with `(efComonad L k).HomEquiv`. -/
theorem posExistentialEquiv_iff_efComonad_homEquiv_of_subsingleton [Subsingleton L.Constants]
    [Finite (Σ l, L.Relations l)] (A B : Struc.{max u w} L) (k : ℕ) :
    L.PosExistentialEquiv k A B ↔ (efComonad.{u, v, w} L k).HomEquiv A B := by
  have : Finite L.Constants := inferInstance
  exact (posExistentialEquiv_iff_efComonad_withEqRel_homEquiv A B k).trans
    (efComonad_homEquiv_iff_withEqRel_of_subsingleton A B k).symm

/-- Over a finite relational signature with at most one constant, rank-`k` positive existential
equivalence coincides with rank-`k` equality-free positive existential equivalence. -/
theorem posExistentialEquiv_iff_eqFreePosExistentialEquiv_of_subsingleton
    [Subsingleton L.Constants] [Finite (Σ l, L.Relations l)] (A B : Struc.{max u w} L) (k : ℕ) :
    L.PosExistentialEquiv k A B ↔ L.EqFreePosExistentialEquiv k A B := by
  have : Finite L.Constants := inferInstance
  exact (posExistentialEquiv_iff_efComonad_homEquiv_of_subsingleton A B k).trans
    (eqFreePosExistentialEquiv_iff_efComonad_homEquiv A B k).symm

/-- Sharpness counterexample with two constants: on `twoConstLanguage`, the distinct-constants
and equal-constants `Bool`-structures are `(efComonad twoConstLanguage k).HomEquiv`-equivalent
for every `k : ℕ`. -/
theorem twoConst_efComonad_homEquiv (k : ℕ) :
    (@efComonad.{0, 0, 0} twoConstLanguage ⟨twoConstLanguage_isEmpty_functions⟩ k).HomEquiv
      { carrier := Bool, str := twoConstDistinctStructure }
      { carrier := Bool, str := twoConstEqualStructure } := by
  let hL : twoConstLanguage.IsRelationalWithConstants := ⟨twoConstLanguage_isEmpty_functions⟩
  let A : Struc.{0} twoConstLanguage := { carrier := Bool, str := twoConstDistinctStructure }
  let B : Struc.{0} twoConstLanguage := { carrier := Bool, str := twoConstEqualStructure }
  have hEmptyR : IsEmpty (Σ l, twoConstLanguage.Relations l) := ⟨fun ⟨_, r⟩ ↦ PEmpty.elim r⟩
  have hfinR : Finite (Σ l, twoConstLanguage.Relations l) := inferInstance
  exact (@eqFreePosExistentialEquiv_iff_efComonad_homEquiv twoConstLanguage hL hfinR
    (inferInstanceAs (Finite Bool)) A B k).mp (twoConst_eqFreePosExistentialEquiv k)

/-- Sharpness counterexample with two constants: on `twoConstLanguage.withEqRel`, the
equality-expanded distinct-constants and equal-constants `Bool`-structures are NOT
`(efComonad twoConstLanguage.withEqRel k).HomEquiv`-equivalent for any `k : ℕ`. -/
theorem not_twoConst_efComonad_withEqRel_homEquiv (k : ℕ) :
    ¬ (@efComonad.{0, 0, 0} twoConstLanguage.withEqRel
        (@withEqRel.instIsRelationalWithConstants twoConstLanguage
          ⟨twoConstLanguage_isEmpty_functions⟩) k).HomEquiv
        ({ carrier := Bool, str := twoConstDistinctStructure } :
          Struc.{0} twoConstLanguage).withEqRel
        ({ carrier := Bool, str := twoConstEqualStructure } :
          Struc.{0} twoConstLanguage).withEqRel := by
  let hL : twoConstLanguage.IsRelationalWithConstants := ⟨twoConstLanguage_isEmpty_functions⟩
  let A : Struc.{0} twoConstLanguage := { carrier := Bool, str := twoConstDistinctStructure }
  let B : Struc.{0} twoConstLanguage := { carrier := Bool, str := twoConstEqualStructure }
  intro h
  have hsim := (@efComonad_withEqRel_homEquiv_iff_oneSidedEFSim twoConstLanguage hL A B k).mp h
  have hap := @OneSidedEFSim.atomicPreserves twoConstLanguage Bool Bool
    twoConstEqualStructure twoConstDistinctStructure true k 0 Fin.elim0 Fin.elim0 hsim.2
  exact Bool.noConfusion (hap.2 rfl (.inr false) (.inr true) rfl)

end PosExistentialCollapse

/-! ### 3. Bijective EF game and counting logic `#FO_k` vs Cokleisli isomorphism -/

section BijectiveCounting

variable {L : Language.{u, v}} [L.IsRelationalWithConstants]

private lemma efCoext_snocWord_eq {k n : ℕ} {A B : Struc.{max u w} L} (hnm : n + 1 ≤ k)
    (f : efObj L.withEqRel k A.withEqRel ⟶ B.withEqRel)
    (a : Fin n → A) (b : Fin n → B) (x : A)
    (hab : ∀ i : Fin n, b i = f (Sum.inl (prefixWord (Nat.le_of_succ_le hnm) a i))) :
    efCoext f (Sum.inl (snocWord hnm a x)) =
      Sum.inl (snocWord hnm b (f (Sum.inl (snocWord hnm a x)))) := by
  let a' : Fin n → A.withEqRel.carrier := a
  let b' : Fin n → B.withEqRel.carrier := b
  let x' : A.withEqRel.carrier := x
  have hab' : ∀ i : Fin n, b' i = f (Sum.inl (prefixWord (Nat.le_of_succ_le hnm) a' i)) := hab
  change efCoext f (Sum.inl (snocWord hnm a' x')) =
    Sum.inl (snocWord hnm b' (f (Sum.inl (snocWord hnm a' x'))))
  rw [efCoext_apply, efCoextFun_inl]
  apply congrArg Sum.inl
  apply Subtype.ext
  apply List.ext_getElem
  · rw [efCoextList_length]
    change (snocWord hnm a' x').1.length =
      (snocWord hnm b' (f (Sum.inl (snocWord hnm a' x')))).1.length
    simp only [snocWord, tupleToEFWord, List.length_ofFn]
  · intro i hi₁ hi₂
    have hi : i < n + 1 := by
      simpa only [efCoextList_length, snocWord, tupleToEFWord, List.length_ofFn] using hi₁
    have htake :
        efWordTake (k := k) (snocWord hnm a' x')
            (by simpa only [snocWord, tupleToEFWord, List.length_ofFn] using hi) =
          prefixWord hnm (Fin.snoc a' x') ⟨i, hi⟩ := by
      apply Subtype.ext
      apply List.ext_getElem
      · simp only [efWordTake_val, prefixWord, snocWord, tupleToEFWord, List.length_take,
          List.length_ofFn]
        omega
      · intro j hj₁ _
        have hj : j < i + 1 := by
          have : j < min (i + 1) (n + 1) := by
            simpa only [efWordTake_val, snocWord, tupleToEFWord, List.length_take,
              List.length_ofFn] using hj₁
          omega
        simp only [efWordTake_val, prefixWord, snocWord, tupleToEFWord, List.getElem_take,
          List.getElem_ofFn]
        exact congrArg (Fin.snoc a' x') (Fin.ext rfl)
    have hleft :
        (efCoextList (fun y ↦ f y) (snocWord hnm a' x'))[i]'hi₁ =
          f (Sum.inl (prefixWord hnm (Fin.snoc a' x') ⟨i, hi⟩)) := by
      rw [efCoextList_getElem]
      exact congrArg (fun w : EFWord k A.withEqRel.carrier ↦ f (Sum.inl w)) htake
    have hfin : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n ∨
        ∃ j : Fin n, (⟨i, hi⟩ : Fin (n + 1)) = j.castSucc :=
      Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) ⟨i, hi⟩
    rw [hleft]
    rcases hfin with hlast | ⟨j, hcast⟩
    · rw [hlast, prefixWord_last]
      have hin : i = n := congrArg Fin.val hlast
      subst hin
      have hget : (snocWord hnm b' (f (Sum.inl (snocWord hnm a' x')))).1[i]'hi₂ =
          Fin.snoc (α := fun _ ↦ B.withEqRel.carrier)
            b' (f (Sum.inl (snocWord hnm a' x'))) (Fin.last i) := by
        let wR := Fin.snoc (α := fun _ ↦ B.withEqRel.carrier)
          b' (f (Sum.inl (snocWord hnm a' x')))
        exact (List.getElem_ofFn (f := wR) (i := i) hi₂).trans rfl
      rw [hget, Fin.snoc_last]
    · rw [hcast, prefixWord_castSucc]
      have hij : i = j.1 := congrArg Fin.val hcast
      have hidx : (⟨i, hi⟩ : Fin (n + 1)) = j.castSucc := Fin.ext hij
      have hget : (snocWord hnm b' (f (Sum.inl (snocWord hnm a' x')))).1[i]'hi₂ =
          Fin.snoc (α := fun _ ↦ B.withEqRel.carrier)
            b' (f (Sum.inl (snocWord hnm a' x'))) j.castSucc := by
        let wR := Fin.snoc (α := fun _ ↦ B.withEqRel.carrier)
          b' (f (Sum.inl (snocWord hnm a' x')))
        exact (List.getElem_ofFn (f := wR) (i := i) hi₂).trans (congrArg wR hidx)
      rw [hget, Fin.snoc_castSucc, hab' j]

private lemma bijectiveEFEquiv_of_coext_inv {A B : Struc.{max u w} L} {k : ℕ}
    (f : efObj L.withEqRel k A.withEqRel ⟶ B.withEqRel)
    (g : efObj L.withEqRel k B.withEqRel ⟶ A.withEqRel)
    (hfg : efCoext f ≫ g = efCounit L.withEqRel k A.withEqRel)
    (hgf : efCoext g ≫ f = efCounit L.withEqRel k B.withEqRel) :
    ∀ (m n : ℕ) (hnm : n + m ≤ k) (a : Fin n → A) (b : Fin n → B),
      (∀ i : Fin n, b i = f (Sum.inl (prefixWord (Nat.le_trans (Nat.le_add_right n m) hnm) a i))) →
      (∀ i : Fin n, a i = g (Sum.inl (prefixWord (Nat.le_trans (Nat.le_add_right n m) hnm) b i))) →
      L.BijectiveEFEquiv m a b
  | 0, n, hnm, a, b, hab, hba => by
    rw [bijectiveEFEquiv_zero, atomicEquiv_iff_atomicPreserves]
    have hab' := atomicPreserves_false_of_efHom_prefixes
      (Nat.le_trans (Nat.le_add_right n 0) hnm) f a b hab
    have hba' := atomicPreserves_false_of_efHom_prefixes
      (Nat.le_trans (Nat.le_add_right n 0) hnm) g b a hba
    exact ⟨(atomicPreserves_withEqRel_false_iff_true a b).mp hab',
      (atomicPreserves_withEqRel_false_iff_true b a).mp hba'⟩
  | m + 1, n, hnm, a, b, hab, hba => by
    rw [bijectiveEFEquiv_succ]
    have h0 := bijectiveEFEquiv_of_coext_inv f g hfg hgf 0 n (by omega) a b hab hba
    rw [bijectiveEFEquiv_zero] at h0
    have hnk : n ≤ k := by omega
    have hn1 : n + 1 ≤ k := by omega
    let toF : A → B := fun x ↦ f (Sum.inl (snocWord hn1 a x))
    let invF : B → A := fun y ↦ g (Sum.inl (snocWord hn1 b y))
    have hab' : ∀ i : Fin n, b i = f (Sum.inl (prefixWord hnk a i)) := hab
    have hba' : ∀ i : Fin n, a i = g (Sum.inl (prefixWord hnk b i)) := hba
    have hleft : ∀ x : A, invF (toF x) = x := fun x ↦ by
      have hcomm := ConcreteCategory.congr_hom hfg (Sum.inl (snocWord hn1 a x))
      change g (efCoext f (Sum.inl (snocWord hn1 a x))) =
        efCounit L.withEqRel k A.withEqRel (Sum.inl (snocWord hn1 a x)) at hcomm
      rw [efCoext_snocWord_eq hn1 f a b x hab'] at hcomm
      have hget : efCounit L.withEqRel k A.withEqRel (Sum.inl (snocWord hn1 a x)) =
          (snocWord hn1 a x).1.getLast (snocWord hn1 a x).2.1 := rfl
      rw [hget, ← prefixWord_last hn1 a x, prefixWord_getLast, Fin.snoc_last] at hcomm
      exact hcomm
    have hright : ∀ y : B, toF (invF y) = y := fun y ↦ by
      have hcomm := ConcreteCategory.congr_hom hgf (Sum.inl (snocWord hn1 b y))
      change f (efCoext g (Sum.inl (snocWord hn1 b y))) =
        efCounit L.withEqRel k B.withEqRel (Sum.inl (snocWord hn1 b y)) at hcomm
      rw [efCoext_snocWord_eq hn1 g b a y hba'] at hcomm
      have hget : efCounit L.withEqRel k B.withEqRel (Sum.inl (snocWord hn1 b y)) =
          (snocWord hn1 b y).1.getLast (snocWord hn1 b y).2.1 := rfl
      rw [hget, ← prefixWord_last hn1 b y, prefixWord_getLast, Fin.snoc_last] at hcomm
      exact hcomm
    let e : A ≃ B := ⟨toF, invF, hleft, hright⟩
    refine ⟨h0, e, fun x ↦ bijectiveEFEquiv_of_coext_inv f g hfg hgf m (n + 1) (by omega)
      (Fin.snoc a x) (Fin.snoc b (e x)) (fun i ↦ ?_) (fun i ↦ ?_)⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact congrArg (fun w : EFWord k A.withEqRel.carrier ↦ f (Sum.inl w))
          (prefixWord_last hn1 a x).symm
      · rw [Fin.snoc_castSucc]
        exact (hab j).trans
          (congrArg (fun w : EFWord k A.withEqRel.carrier ↦ f (Sum.inl w))
            (prefixWord_castSucc hn1 a x j).symm)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact (hleft x).symm.trans
          (congrArg (fun w : EFWord k B.withEqRel.carrier ↦ g (Sum.inl w))
            (prefixWord_last hn1 b (e x)).symm)
      · rw [Fin.snoc_castSucc]
        exact (hba j).trans
          (congrArg (fun w : EFWord k B.withEqRel.carrier ↦ g (Sum.inl w))
            (prefixWord_castSucc hn1 b (e x) j).symm)

private noncomputable def bijTreeStep {L : Language.{u, v}} {A B : Struc.{max u w} L} {k : ℕ}
    (hbij : L.BijectiveEFEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B)) :
    ∀ (n : ℕ), n ≤ k →
      { e : (Fin n → A) ≃ (Fin n → B) // ∀ a : Fin n → A, L.BijectiveEFEquiv (k - n) a (e a) }
  | 0, _ =>
    ⟨{ toFun := fun _ ↦ Fin.elim0
       invFun := fun _ ↦ Fin.elim0
       left_inv := fun a ↦ funext fun i ↦ i.elim0
       right_inv := fun b ↦ funext fun i ↦ i.elim0 },
     fun a ↦ by
       have ha : a = Fin.elim0 := funext fun i ↦ i.elim0
       change L.BijectiveEFEquiv (k - 0) a Fin.elim0
       simpa only [ha, Nat.sub_zero] using hbij⟩
  | m + 1, hm => by
    classical
    let prev := bijTreeStep hbij m (Nat.le_of_succ_le hm)
    let ePrev : (Fin m → A) ≃ (Fin m → B) := prev.1
    have hePrev : ∀ a₀ : Fin m → A, L.BijectiveEFEquiv (k - m) a₀ (ePrev a₀) := prev.2
    have hstep : ∀ a₀ : Fin m → A,
        ∃ eStep : A ≃ B,
          ∀ x : A, L.BijectiveEFEquiv (k - (m + 1)) (Fin.snoc a₀ x)
            (Fin.snoc (ePrev a₀) (eStep x)) := fun a₀ ↦ by
      have hp : L.BijectiveEFEquiv ((k - (m + 1)) + 1) a₀ (ePrev a₀) := by
        convert hePrev a₀ using 2
        omega
      exact ((bijectiveEFEquiv_succ (k - (m + 1)) a₀ (ePrev a₀)).mp hp).2
    let stepEquiv : (Fin m → A) → A ≃ B := fun a₀ ↦ Classical.choose (hstep a₀)
    let toF : (Fin (m + 1) → A) → (Fin (m + 1) → B) := fun a ↦
      Fin.snoc (ePrev (Fin.init a)) (stepEquiv (Fin.init a) (a (Fin.last m)))
    let invF : (Fin (m + 1) → B) → (Fin (m + 1) → A) := fun b ↦
      Fin.snoc (ePrev.symm (Fin.init b))
        ((stepEquiv (ePrev.symm (Fin.init b))).symm (b (Fin.last m)))
    refine ⟨
      { toFun := toF
        invFun := invF
        left_inv := fun a ↦ by
          have hinit : Fin.init (toF a) = ePrev (Fin.init a) := Fin.init_snoc _ _
          have hlast : toF a (Fin.last m) = stepEquiv (Fin.init a) (a (Fin.last m)) :=
            Fin.snoc_last _ _
          dsimp only [invF]
          rw [hinit, ePrev.symm_apply_apply, hlast, _root_.Equiv.symm_apply_apply,
            Fin.snoc_init_self]
        right_inv := fun b ↦ by
          have hinit : Fin.init (invF b) = ePrev.symm (Fin.init b) := Fin.init_snoc _ _
          have hlast : invF b (Fin.last m) =
              (stepEquiv (ePrev.symm (Fin.init b))).symm (b (Fin.last m)) :=
            Fin.snoc_last _ _
          dsimp only [toF]
          rw [hinit, ePrev.apply_symm_apply, hlast, _root_.Equiv.apply_symm_apply,
            Fin.snoc_init_self] },
      fun a ↦ ?_⟩
    have hsp := Classical.choose_spec (hstep (Fin.init a)) (a (Fin.last m))
    convert hsp using 2
    exact (Fin.snoc_init_self a).symm

private lemma bijTreeStep_init {L : Language.{u, v}} {A B : Struc.{max u w} L} {k : ℕ}
    (hbij : L.BijectiveEFEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A) :
    Fin.init ((bijTreeStep hbij (m + 1) hm).1 a) =
      (bijTreeStep hbij m (Nat.le_of_succ_le hm)).1 (Fin.init a) := by
  dsimp only [bijTreeStep]
  exact Fin.init_snoc _ _

private lemma bijTreeStep_symm_init {L : Language.{u, v}} {A B : Struc.{max u w} L} {k : ℕ}
    (hbij : L.BijectiveEFEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B))
    (m : ℕ) (hm : m + 1 ≤ k) (b : Fin (m + 1) → B) :
    Fin.init ((bijTreeStep hbij (m + 1) hm).1.symm b) =
      (bijTreeStep hbij m (Nat.le_of_succ_le hm)).1.symm (Fin.init b) := by
  dsimp only [bijTreeStep]
  exact Fin.init_snoc _ _

private lemma efHomOfPrefixTree_tupleToEFWord {L : Language.{u, v}} [L.IsRelationalWithConstants]
    {k : ℕ} {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (hinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a))
    (hpres : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A), L.AtomicPreserves false a (F n hn a))
    {n : ℕ} (hn0 : 0 < n) (hnk : n ≤ k) (a : Fin n → A) :
    efHomOfPrefixTree F hinit hpres (Sum.inl (tupleToEFWord hn0 hnk a)) =
      F n hnk a ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
  rw [efHomOfPrefixTree_apply_inl]
  have hlen : (tupleToEFWord hn0 hnk a).1.length = n := by simp [tupleToEFWord]
  have hidx : ∀ (n' : ℕ) (hn' : n' = n) (a₁ : Fin n' → A) (a₂ : Fin n → A),
      (∀ j : Fin n, a₁ (Fin.cast hn'.symm j) = a₂ j) →
      F n' (hn' ▸ hnk) a₁ ⟨n' - 1, Nat.sub_lt (hn' ▸ hn0) Nat.one_pos⟩ =
        F n hnk a₂ ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
    rintro n' rfl a₁ a₂ ha
    have heq : a₁ = a₂ := funext ha
    subst heq
    rfl
  exact hidx _ hlen _ a (fun j ↦ by simp [tupleToEFWord, Fin.cast])

private lemma efCoext_prefixTree_comp_inv {L : Language.{u, v}} [L.IsRelationalWithConstants]
    {k : ℕ} {A B : Struc.{max u w} L}
    (F : ∀ n : ℕ, n ≤ k → (Fin n → A) → (Fin n → B))
    (G : ∀ n : ℕ, n ≤ k → (Fin n → B) → (Fin n → A))
    (hFinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A),
      Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a))
    (hFpres : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A), L.AtomicPreserves false a (F n hn a))
    (hGinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (b : Fin (m + 1) → B),
      Fin.init (G (m + 1) hm b) = G m (Nat.le_of_succ_le hm) (Fin.init b))
    (hGpres : ∀ (n : ℕ) (hn : n ≤ k) (b : Fin n → B), L.AtomicPreserves false b (G n hn b))
    (hGF : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A), G n hn (F n hn a) = a) :
    efCoext (efHomOfPrefixTree F hFinit hFpres) ≫ efHomOfPrefixTree G hGinit hGpres =
      efCounit L k A := by
  let f := efHomOfPrefixTree F hFinit hFpres
  let g := efHomOfPrefixTree G hGinit hGpres
  apply Struc.hom_ext
  intro x
  cases x with
  | inr c =>
    rcases c with ⟨c⟩
    change g (Sum.inr ⟨c⟩) = Structure.funMap (L := L) (M := A) c Fin.elim0
    exact efHom_apply_const g c
  | inl w =>
    have hlist : efCoextList (fun y : EFCarr L k A.carrier ↦ f y) w =
        List.ofFn (F w.1.length w.2.2 (fun j ↦ w.1[j])) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ _
        have hi : i < w.1.length := by simpa using hi₁
        rw [efCoextList_getElem]
        have heq_word : efWordTake w hi =
            tupleToEFWord (Nat.succ_pos i) (Nat.le_trans (Nat.succ_le_of_lt hi) w.2.2)
              (fun j : Fin (i + 1) ↦ w.1[(Fin.castLE (Nat.succ_le_of_lt hi) j).1]) := by
          apply Subtype.ext
          apply List.ext_getElem
          · simp only [efWordTake_val, tupleToEFWord, List.length_take, List.length_ofFn]
            omega
          · intro j hj₁ _
            have hj : j < i + 1 := by
              have : j < min (i + 1) w.1.length := by
                simpa only [efWordTake_val, List.length_take] using hj₁
              omega
            simp only [efWordTake_val, tupleToEFWord, List.getElem_take, List.getElem_ofFn,
              Fin.val_castLE]
        change f (Sum.inl (efWordTake w hi)) = _
        rw [heq_word, efHomOfPrefixTree_tupleToEFWord F hFinit hFpres, List.getElem_ofFn]
        exact prefixTree_castLE_apply F hFinit (Nat.succ_le_of_lt hi) w.2.2
          (fun j ↦ w.1[j]) ⟨i, Nat.lt_succ_self i⟩
    have hword : (⟨efCoextList (fun y : EFCarr L k A.carrier ↦ f y) w,
          efCoextList_ne_nil _ w, efCoextList_length_le _ w⟩ : EFWord k B.carrier) =
        tupleToEFWord (List.length_pos_of_ne_nil w.2.1) w.2.2
          (F w.1.length w.2.2 (fun j ↦ w.1[j])) :=
      Subtype.ext hlist
    change g (Sum.inl ⟨efCoextList (fun y : EFCarr L k A.carrier ↦ f y) w,
      efCoextList_ne_nil _ w, efCoextList_length_le _ w⟩) = w.1.getLast w.2.1
    rw [hword]
    change efHomOfPrefixTree G hGinit hGpres (Sum.inl _) = w.1.getLast w.2.1
    rw [efHomOfPrefixTree_tupleToEFWord G hGinit hGpres, hGF w.1.length w.2.2 (fun j ↦ w.1[j]),
      List.getLast_eq_getElem]
    rfl

private lemma efComonad_coext_comp_eq {L : Language.{u, v}} [L.IsRelationalWithConstants]
    {k : ℕ} {A B C : Struc.{max u w} L}
    (f : (efComonad.{u, v, w} L k).obj A ⟶ B) (g : (efComonad.{u, v, w} L k).obj B ⟶ C) :
    (efComonad.{u, v, w} L k).δ.app A ≫ (efComonad.{u, v, w} L k).map f ≫ g =
      efCoext f ≫ g := by
  have hco : (efComonad.{u, v, w} L k).δ.app A ≫ (efComonad.{u, v, w} L k).map f = efCoext f :=
    ((efKleisliComonad.{u, v, w} L k).toComonad_coext_eq f).symm
  have hleft :
      ((efComonad.{u, v, w} L k).δ.app A ≫ (efComonad.{u, v, w} L k).map f) ≫ g =
        (efComonad.{u, v, w} L k).δ.app A ≫ (efComonad.{u, v, w} L k).map f ≫ g :=
    Category.assoc _ _ _
  exact hleft.symm.trans (congrArg (· ≫ g) hco)

/-- Across all signatures and structures (with no finiteness assumptions), co-Kleisli isomorphism
in `efComonad L.withEqRel k` coincides with Hella's `k`-round bijective Ehrenfeucht–Fraïssé
game `L.BijectiveEFEquiv k`. -/
theorem efComonad_withEqRel_cokleisliIso_iff_bijectiveEFEquiv
    (A B : Struc.{max u w} L) (k : ℕ) :
    (efComonad.{u, v, w} L.withEqRel k).CokleisliIso A.withEqRel B.withEqRel ↔
      L.BijectiveEFEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) := by
  rw [Comonad.cokleisliIso_iff_exists_coext_inv]
  constructor
  · rintro ⟨f, g, hfg, hgf⟩
    have hfg' : efCoext f ≫ g = efCounit L.withEqRel k A.withEqRel := by
      exact (efComonad_coext_comp_eq (L := L.withEqRel) f g).symm.trans hfg
    have hgf' : efCoext g ≫ f = efCounit L.withEqRel k B.withEqRel := by
      exact (efComonad_coext_comp_eq (L := L.withEqRel) g f).symm.trans hgf
    exact bijectiveEFEquiv_of_coext_inv f g hfg' hgf' k 0 (by omega) Fin.elim0 Fin.elim0
      (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  · intro hbij
    let F : ∀ n : ℕ, n ≤ k → (Fin n → A.withEqRel.carrier) → (Fin n → B.withEqRel.carrier) :=
      fun n hn a ↦ (bijTreeStep hbij n hn).1 a
    let G : ∀ n : ℕ, n ≤ k → (Fin n → B.withEqRel.carrier) → (Fin n → A.withEqRel.carrier) :=
      fun n hn b ↦ (bijTreeStep hbij n hn).1.symm b
    have hFinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (a : Fin (m + 1) → A.withEqRel.carrier),
        Fin.init (F (m + 1) hm a) = F m (Nat.le_of_succ_le hm) (Fin.init a) :=
      bijTreeStep_init hbij
    have hGinit : ∀ (m : ℕ) (hm : m + 1 ≤ k) (b : Fin (m + 1) → B.withEqRel.carrier),
        Fin.init (G (m + 1) hm b) = G m (Nat.le_of_succ_le hm) (Fin.init b) :=
      bijTreeStep_symm_init hbij
    have hFpres : ∀ (n : ℕ) (hn : n ≤ k) (a : Fin n → A.withEqRel.carrier),
        L.withEqRel.AtomicPreserves false a (F n hn a) := fun n hn a ↦
      (atomicPreserves_withEqRel_false_iff_true (L := L) (A := A) (B := B) a (F n hn a)).mpr
        ((bijTreeStep hbij n hn).2 a).atomicEquiv.atomicPreserves
    have hGpres : ∀ (n : ℕ) (hn : n ≤ k) (b : Fin n → B.withEqRel.carrier),
        L.withEqRel.AtomicPreserves false b (G n hn b) := fun n hn b ↦ by
      have hsymm := ((bijTreeStep hbij n hn).2 (G n hn b)).symm.atomicEquiv.atomicPreserves
      have hsub : ((bijTreeStep hbij n hn).1 (G n hn b)) = b :=
        (bijTreeStep hbij n hn).1.apply_symm_apply b
      rw [hsub] at hsymm
      exact (atomicPreserves_withEqRel_false_iff_true (L := L) (A := B) (B := A) b (G n hn b)).mpr
        hsymm
    refine ⟨efHomOfPrefixTree F hFinit hFpres, efHomOfPrefixTree G hGinit hGpres, ?_, ?_⟩
    · exact (efComonad_coext_comp_eq (L := L.withEqRel) (efHomOfPrefixTree F hFinit hFpres)
        (efHomOfPrefixTree G hGinit hGpres)).trans
        (efCoext_prefixTree_comp_inv F G hFinit hFpres hGinit hGpres
          (fun n hn a ↦ (bijTreeStep hbij n hn).1.symm_apply_apply a))
    · exact (efComonad_coext_comp_eq (L := L.withEqRel) (efHomOfPrefixTree G hGinit hGpres)
        (efHomOfPrefixTree F hFinit hFpres)).trans
        (efCoext_prefixTree_comp_inv G F hGinit hGpres hFinit hFpres
          (fun n hn b ↦ (bijTreeStep hbij n hn).1.apply_symm_apply b))

/-- Over finite structures in any relational language with constants, rank-`k` counting
first-order equivalence (`#FO_k`) coincides with co-Kleisli isomorphism in
`efComonad L.withEqRel k`. -/
theorem countingRankEquiv_iff_efComonad_withEqRel_cokleisliIso
    (A B : Struc.{max u w} L) (k : ℕ) [Finite A.carrier] [Finite B.carrier] :
    L.CountingRankEquiv k (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → B) ↔
      (efComonad.{u, v, w} L.withEqRel k).CokleisliIso A.withEqRel B.withEqRel :=
  (countingRankEquiv_iff_bijectiveEFEquiv
      (IsRelationalWithConstants.isEmpty_functions_succ (L := L))).trans
    (efComonad_withEqRel_cokleisliIso_iff_bijectiveEFEquiv A B k).symm

end BijectiveCounting

/-! ### 4. Non-degenerate witnesses separating `HomEquiv` from `CokleisliIso` -/

section Witnesses

/-- Over `Language.empty` for `k = 1` round, `Fin 2` and `Fin 3` are `HomEquiv`-equivalent
in `efComonad Language.empty.withEqRel 1` yet not co-Kleisli isomorphic. -/
theorem finTwo_finThree_efComonad_homEquiv_not_cokleisliIso :
    (efComonad.{0, 0, 0} Language.empty.withEqRel 1).HomEquiv
      ({ carrier := Fin 2, str := Language.emptyStructure } :
        Struc.{0} Language.empty).withEqRel
      ({ carrier := Fin 3, str := Language.emptyStructure } :
        Struc.{0} Language.empty).withEqRel ∧
    ¬ (efComonad.{0, 0, 0} Language.empty.withEqRel 1).CokleisliIso
      ({ carrier := Fin 2, str := Language.emptyStructure } :
        Struc.{0} Language.empty).withEqRel
      ({ carrier := Fin 3, str := Language.emptyStructure } :
        Struc.{0} Language.empty).withEqRel := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure (Fin 3) := Language.emptyStructure
  let A : Struc.{0} Language.empty := { carrier := Fin 2, str := Language.emptyStructure }
  let B : Struc.{0} Language.empty := { carrier := Fin 3, str := Language.emptyStructure }
  have hef : @EFRoundEquiv Language.empty (Fin 2) (Fin 3)
      Language.emptyStructure Language.emptyStructure 1 0 Fin.elim0 Fin.elim0 :=
    finTwo_efRoundEquiv_one_finThree
  refine ⟨?_, ?_⟩
  · rw [efComonad_withEqRel_homEquiv_iff_oneSidedEFSim (L := Language.empty) A B 1]
    exact ⟨hef.oneSidedEFSim, hef.symm.oneSidedEFSim⟩
  · rw [← countingRankEquiv_iff_efComonad_withEqRel_cokleisliIso (L := Language.empty) A B 1]
    exact not_finTwo_countingRankEquiv_one_finThree

end Witnesses

end FirstOrder.Language
