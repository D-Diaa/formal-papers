module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.FurediKimFree

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Saturation of the Füredi–Kim Graph

Establishes under standard Lean axioms that for all `3 ≤ t`, `1 ≤ m`, and `r < t`, every
nonadjacent pair of distinct vertices in the Füredi–Kim graph `fkGraph t m r` is connected by a
simple path of length `t + 3`, and hence `fkGraph t m r` is `cycleGraph (t + 4)`-saturated.

## Main declarations

* `SimpleGraph.FurediKimInternal.fkGraph_isSaturated`
-/

namespace SimpleGraph

namespace FurediKimInternal

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (l : List V), List.IsChain G.Adj (u :: l) → G.Walk u ((u :: l).getLast (by simp))
  | _, [], _ => .nil
  | _, v :: l, h =>
    have hc := List.isChain_cons_cons.mp h
    .cons hc.1 (walkOfChain v l hc.2)

private lemma walkOfChain_support {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (l : List V) (h : List.IsChain G.Adj (u :: l)),
      (walkOfChain u l h).support = u :: l
  | _, [], _ => rfl
  | _, v :: l, h => by
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain v l (List.isChain_cons_cons.mp h).2)).support = _
    rw [SimpleGraph.Walk.support_cons, walkOfChain_support]

private lemma walkOfChain_length {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (l : List V) (h : List.IsChain G.Adj (u :: l)),
      (walkOfChain u l h).length = l.length
  | _, [], _ => rfl
  | _, v :: l, h => by
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain v l (List.isChain_cons_cons.mp h).2)).length = _
    rw [SimpleGraph.Walk.length_cons, walkOfChain_length, List.length_cons]

private lemma exists_path_of_list {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (L : List V) (hhead : L.head? = some u) (hlast : L.getLast? = some v)
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (hlen : L.length = k) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = k - 1 := by
  cases L with
  | nil => simp at hhead
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hget : (a :: l).getLast (by simp) = v := by
      rw [← Option.some_inj, ← List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      exact hlast
    let p : G.Walk a v := (walkOfChain a l hch).copy rfl hget
    refine ⟨p, (Walk.isPath_copy _ _ _).mpr ?_, ?_⟩
    · rw [Walk.isPath_def, walkOfChain_support]
      exact hnd
    · rw [Walk.length_copy, walkOfChain_length]
      simp only [List.length_cons] at hlen; omega

private lemma isChain_append {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.IsChain R → l₂.IsChain R →
      (∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) → (l₁ ++ l₂).IsChain R
  | [], _, _, h2, _ => h2
  | [_], [], h1, _, _ => h1
  | [_], _ :: _, _, h2, hjoin =>
    List.IsChain.cons_cons (hjoin _ (by simp) _ (by simp)) h2
  | _ :: _ :: _, _, h1, h2, hjoin => by
    have hc := List.isChain_cons_cons.mp h1
    refine List.IsChain.cons_cons hc.1 (isChain_append hc.2 h2 ?_)
    intro x hx y hy
    apply hjoin x _ y hy
    simpa [List.getLast?_cons_cons] using hx

private lemma isChain_middle_opt {α : Type*} {R : α → α → Prop}
    {L₁ C L₂ : List α} (h₁ : L₁.IsChain R) (hC : C.IsChain R) (h₂ : L₂.IsChain R)
    (h₁₂ : C = [] → ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, R x y)
    (h₁C : ∀ x ∈ L₁.getLast?, ∀ c ∈ C, R x c)
    (hC₂ : ∀ c ∈ C, ∀ y ∈ L₂.head?, R c y) :
    (L₁ ++ C ++ L₂).IsChain R := by
  by_cases hC0 : C = []
  · subst hC0; simpa using isChain_append h₁ h₂ (h₁₂ rfl)
  · refine isChain_append (isChain_append h₁ hC fun x hx c hc ↦
      h₁C x hx c (List.mem_of_mem_head? hc)) h₂ fun c hc y hy ↦ ?_
    rw [List.getLast?_append_of_ne_nil _ hC0] at hc
    exact hC₂ c (List.mem_of_mem_getLast? hc) y hy

private lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) : ∀ {l : List α}, l.IsChain R → l.reverse.IsChain R
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: l, h => by
    have hc := List.isChain_cons_cons.mp h
    rw [List.reverse_cons]
    refine isChain_append (isChain_reverse_of_symm hsym hc.2) (.singleton a) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hlast : (b :: l).reverse.getLast? = some b := by simp [List.getLast?_reverse]
    rw [hlast, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact hsym hc.1

private lemma isChain_of_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → l.IsChain R
  | [], _ => .nil
  | [a], _ => .singleton a
  | _ :: b :: _, hp =>
    have hc := List.pairwise_cons.mp hp
    List.IsChain.cons_cons (hc.1 b (by simp)) (isChain_of_pairwise hc.2)

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ {a b}, R a b → S (f a) (f b)) : ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h =>
    have hc := List.isChain_cons_cons.mp h
    List.IsChain.cons_cons (hf hc.1) (isChain_map f hf hc.2)

private lemma nodup_append₂ {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h12 : ∀ a, a ∈ l₁ → a ∈ l₂ → False) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha _ hb hab ↦ h12 a ha (hab ▸ hb)⟩

private lemma nodup_append₃ {α : Type*} {l₁ l₂ l₃ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (h3 : l₃.Nodup)
    (h12 : ∀ a, a ∈ l₁ → a ∈ l₂ → False)
    (h13 : ∀ a, a ∈ l₁ → a ∈ l₃ → False)
    (h23 : ∀ b, b ∈ l₂ → b ∈ l₃ → False) :
    (l₁ ++ l₂ ++ l₃).Nodup := by
  refine nodup_append₂ (nodup_append₂ h1 h2 h12) h3 fun x hx hc ↦ ?_
  rcases List.mem_append.mp hx with hx | hx
  · exact h13 x hx hc
  · exact h23 x hx hc

private lemma nodup_append₄ {α : Type*} {l₁ l₂ l₃ l₄ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (h3 : l₃.Nodup) (h4 : l₄.Nodup)
    (h12 : ∀ a, a ∈ l₁ → a ∈ l₂ → False)
    (h13 : ∀ a, a ∈ l₁ → a ∈ l₃ → False)
    (h14 : ∀ a, a ∈ l₁ → a ∈ l₄ → False)
    (h23 : ∀ b, b ∈ l₂ → b ∈ l₃ → False)
    (h24 : ∀ b, b ∈ l₂ → b ∈ l₄ → False)
    (h34 : ∀ c, c ∈ l₃ → c ∈ l₄ → False) :
    (l₁ ++ l₂ ++ l₃ ++ l₄).Nodup := by
  refine nodup_append₂ (nodup_append₃ h1 h2 h3 h12 h13 h23) h4 fun x hx hd ↦ ?_
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact h14 x hx hd
  · exact h24 x hx hd
  · exact h34 x hx hd

private lemma nodup_append₅ {α : Type*} {l₁ l₂ l₃ l₄ l₅ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (h3 : l₃.Nodup) (h4 : l₄.Nodup) (h5 : l₅.Nodup)
    (h12 : ∀ a, a ∈ l₁ → a ∈ l₂ → False)
    (h13 : ∀ a, a ∈ l₁ → a ∈ l₃ → False)
    (h14 : ∀ a, a ∈ l₁ → a ∈ l₄ → False)
    (h15 : ∀ a, a ∈ l₁ → a ∈ l₅ → False)
    (h23 : ∀ b, b ∈ l₂ → b ∈ l₃ → False)
    (h24 : ∀ b, b ∈ l₂ → b ∈ l₄ → False)
    (h25 : ∀ b, b ∈ l₂ → b ∈ l₅ → False)
    (h34 : ∀ c, c ∈ l₃ → c ∈ l₄ → False)
    (h35 : ∀ c, c ∈ l₃ → c ∈ l₅ → False)
    (h45 : ∀ d, d ∈ l₄ → d ∈ l₅ → False) :
    (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₅).Nodup := by
  refine nodup_append₂ (nodup_append₄ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34) h5 fun x hx he ↦ ?_
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact h15 x hx he
  · exact h25 x hx he
  · exact h35 x hx he
  · exact h45 x hx he

private def segUp (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) : List (FKVertex t m r) :=
  (List.range (j + 1 - i)).map fun d ↦
    if hd : i + d < t then .path p ⟨i + d, hd⟩ else .x

private lemma segUp_length (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) :
    (segUp t (r := r) p i j).length = j + 1 - i := by
  simp [segUp]

private lemma segUp_head? (t : ℕ) {m r : ℕ} (p : Fin m) {i j : ℕ} (hij : i ≤ j) (hj : j < t) :
    (segUp t (r := r) p i j).head? = some (.path p ⟨i, by omega⟩) := by
  have hpos : 0 < j + 1 - i := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp [segUp, hk, List.range_succ_eq_map, show i < t by omega]

private lemma segUp_getLast? (t : ℕ) {m r : ℕ} (p : Fin m) {i j : ℕ} (hij : i ≤ j) (hj : j < t) :
    (segUp t (r := r) p i j).getLast? = some (.path p ⟨j, hj⟩) := by
  have hpos : j + 1 - i = (j - i) + 1 := by omega
  simp only [segUp, hpos, List.range_succ, List.map_append, List.map_singleton]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    dite_eq_left (by omega : i + (j - i) < t)]
  refine congrArg some (congrArg (FKVertex.path p) (Fin.ext (by dsimp; omega)))

private lemma segUp_nodup (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) (hj : j < t) :
    (segUp t (r := r) p i j).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have hat : i + a < t := by omega
  have hbt : i + b < t := by omega
  rw [dite_eq_left hat, dite_eq_left hbt] at hab
  injection hab with _ hfin
  exact Nat.add_left_cancel (congrArg Fin.val hfin)

private lemma segUp_isChain (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) (hij : i ≤ j) (hj : j < t) :
    (segUp t (r := r) p i j).IsChain (fkGraph t m r).Adj := by
  have haux : ∀ n : ℕ, (hn : i + n ≤ j + 1) →
      ((List.range n).map fun d ↦
        if hd : i + d < t then FKVertex.path (r := r) p ⟨i + d, hd⟩ else .x).IsChain
        (fkGraph t m r).Adj := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rcases n with _ | n
      · simp
      · rw [List.range_succ, List.map_append, List.map_singleton]
        refine isChain_append (ih (by omega)) (.singleton _) ?_
        intro a ha b hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _
          (by simp), List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hn1 : i + n < t := by omega
        have hn2 : i + (n + 1) < t := by omega
        rw [dite_eq_left hn1, dite_eq_left hn2]
        exact Or.inl ⟨rfl, by dsimp; omega⟩
  exact haux (j + 1 - i) (by omega)

private lemma mem_segUp {t m r : ℕ} {p : Fin m} {i j : ℕ} {v : FKVertex t m r}
    (hj : j < t) (hv : v ∈ segUp t p i j) :
    ∃ idx : Fin t, v = .path p idx ∧ i ≤ idx.val ∧ idx.val ≤ j := by
  simp only [segUp, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨d, hd, rfl⟩
  have hdt : i + d < t := by omega
  rw [dite_eq_left hdt]
  exact ⟨⟨i + d, hdt⟩, rfl, by dsimp; omega, by dsimp; omega⟩

private def segDown (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) : List (FKVertex t m r) :=
  (segUp t p j i).reverse

private lemma segDown_length (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) :
    (segDown t (r := r) p i j).length = i + 1 - j := by
  simp [segDown, segUp_length]

private lemma segDown_head? (t : ℕ) {m r : ℕ} (p : Fin m) {i j : ℕ} (hji : j ≤ i) (hi : i < t) :
    (segDown t (r := r) p i j).head? = some (.path p ⟨i, hi⟩) := by
  simp [segDown, List.head?_reverse, segUp_getLast? t p hji hi]

private lemma segDown_getLast? (t : ℕ) {m r : ℕ} (p : Fin m) {i j : ℕ} (hji : j ≤ i) (hi : i < t) :
    (segDown t (r := r) p i j).getLast? = some (.path p ⟨j, by omega⟩) := by
  simp [segDown, List.getLast?_reverse, segUp_head? t p hji hi]

private lemma segDown_nodup (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) (hi : i < t) :
    (segDown t (r := r) p i j).Nodup :=
  List.nodup_reverse.mpr (segUp_nodup t p j i hi)

private lemma segDown_isChain (t : ℕ) {m r : ℕ} (p : Fin m) (i j : ℕ) (hji : j ≤ i) (hi : i < t) :
    (segDown t (r := r) p i j).IsChain (fkGraph t m r).Adj :=
  isChain_reverse_of_symm (fun h ↦ (fkGraph t m r).adj_symm h) (segUp_isChain t p j i hji hi)

private lemma mem_segDown {t m r : ℕ} {p : Fin m} {i j : ℕ} {v : FKVertex t m r}
    (hi : i < t) (hv : v ∈ segDown t p i j) :
    ∃ idx : Fin t, v = .path p idx ∧ j ≤ idx.val ∧ idx.val ≤ i := by
  rw [segDown, List.mem_reverse] at hv
  exact mem_segUp hi hv

private def segCliqueRange (t m r hi : ℕ) : List (FKVertex t m r) :=
  (List.range (hi + 1)).map fun d ↦
    if hd : d < t - 1 then .clique ⟨d, hd⟩ else .x

private lemma segCliqueRange_props {t m r hi : ℕ} (hhi : hi < t - 1) :
    (segCliqueRange t m r hi).length = hi + 1 ∧
    (segCliqueRange t m r hi).head? = some (.clique ⟨0, by omega⟩) ∧
    (segCliqueRange t m r hi).getLast? = some (.clique ⟨hi, hhi⟩) ∧
    (segCliqueRange t m r hi).Nodup ∧
    (segCliqueRange t m r hi).IsChain (fkGraph t m r).Adj ∧
    (∀ v ∈ segCliqueRange t m r hi, ∃ a, v = .clique a) := by
  have hnd_src : ((List.range (hi + 1)).map fun d ↦
      if hd : d < t - 1 then (⟨d, hd⟩ : Fin (t - 1)) else ⟨0, by omega⟩).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    have hat : a < t - 1 := by omega
    have hbt : b < t - 1 := by omega
    rw [dite_eq_left hat, dite_eq_left hbt] at hab
    exact congrArg Fin.val hab
  have hch_src : ((List.range (hi + 1)).map fun d ↦
      if hd : d < t - 1 then (⟨d, hd⟩ : Fin (t - 1)) else ⟨0, by omega⟩).IsChain (· ≠ ·) :=
    isChain_of_pairwise (List.nodup_iff_pairwise_ne.mp hnd_src)
  refine ⟨by simp [segCliqueRange], ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < t - 1 := by omega
    simp [segCliqueRange, List.range_succ_eq_map, h0]
  · simp only [segCliqueRange, List.range_succ, List.map_append, List.map_singleton]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      dite_eq_left hhi]
  · refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    have hat : a < t - 1 := by omega
    have hbt : b < t - 1 := by omega
    rw [dite_eq_left hat, dite_eq_left hbt] at hab
    exact congrArg Fin.val (FKVertex.clique.inj hab)
  · have heq : segCliqueRange t m r hi =
        ((List.range (hi + 1)).map fun d ↦
          if hd : d < t - 1 then (⟨d, hd⟩ : Fin (t - 1)) else ⟨0, by omega⟩).map .clique := by
      rw [List.map_map]
      refine List.map_congr_left fun d hd ↦ ?_
      rw [List.mem_range] at hd
      have hdt : d < t - 1 := by omega
      simp [hdt]
    rw [heq]
    exact isChain_map FKVertex.clique (fun hab ↦ Or.inl hab) hch_src
  · simp only [segCliqueRange, List.mem_map, List.mem_range]
    rintro v ⟨d, hd, rfl⟩
    have hdt : d < t - 1 := by omega
    rw [dite_eq_left hdt]
    exact ⟨⟨d, hdt⟩, rfl⟩

private def segCliqueAvoid1 {t m r : ℕ} (a : Fin (t - 1)) (len : ℕ) : List (FKVertex t m r) :=
  (((List.finRange (t - 1)).erase a).take len).map .clique

private lemma segCliqueAvoid1_props {t m r : ℕ} (a : Fin (t - 1)) {len : ℕ} (hlen : len ≤ t - 2) :
    (segCliqueAvoid1 (m := m) (r := r) a len).length = len ∧
    (segCliqueAvoid1 (m := m) (r := r) a len).Nodup ∧
    (segCliqueAvoid1 (m := m) (r := r) a len).IsChain (fkGraph t m r).Adj ∧
    (∀ v ∈ segCliqueAvoid1 (m := m) (r := r) a len, ∃ b, v = .clique b ∧ b ≠ a) := by
  have hnd : (((List.finRange (t - 1)).erase a).take len).Nodup :=
    ((List.nodup_finRange _).erase a).take
  have hlen_er : ((List.finRange (t - 1)).erase a).length = t - 2 := by
    rw [List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]; omega
  have hlen' : (((List.finRange (t - 1)).erase a).take len).length = len := by
    rw [List.length_take, hlen_er]; omega
  refine ⟨?_, hnd.map (fun _ _ h ↦ FKVertex.clique.inj h),
    isChain_map FKVertex.clique (fun hab ↦ Or.inl hab)
      (isChain_of_pairwise (List.nodup_iff_pairwise_ne.mp hnd)), ?_⟩
  · simpa [segCliqueAvoid1] using hlen'
  · simp only [segCliqueAvoid1, List.mem_map]
    rintro _ ⟨b, hb, rfl⟩
    have hmem := ((List.nodup_finRange (t - 1)).mem_erase_iff).mp (List.mem_of_mem_take hb)
    exact ⟨b, rfl, hmem.1⟩

private def segCliqueAvoid2 {t m r : ℕ} (a b : Fin (t - 1)) (len : ℕ) : List (FKVertex t m r) :=
  ((((List.finRange (t - 1)).erase a).erase b).take len).map .clique

private lemma segCliqueAvoid2_props {t m r : ℕ} {a b : Fin (t - 1)} (hab : a ≠ b)
    {len : ℕ} (hlen : len ≤ t - 3) :
    (segCliqueAvoid2 (m := m) (r := r) a b len).length = len ∧
    (segCliqueAvoid2 (m := m) (r := r) a b len).Nodup ∧
    (segCliqueAvoid2 (m := m) (r := r) a b len).IsChain (fkGraph t m r).Adj ∧
    (∀ v ∈ segCliqueAvoid2 (m := m) (r := r) a b len, ∃ c, v = .clique c ∧ c ≠ a ∧ c ≠ b) := by
  have hbmem : b ∈ (List.finRange (t - 1)).erase a :=
    ((List.nodup_finRange (t - 1)).mem_erase_iff).mpr ⟨hab.symm, List.mem_finRange b⟩
  have hnd_er : ((List.finRange (t - 1)).erase a).Nodup := (List.nodup_finRange _).erase a
  have hnd : ((((List.finRange (t - 1)).erase a).erase b).take len).Nodup :=
    (hnd_er.erase b).take
  have hlen_er : (((List.finRange (t - 1)).erase a).erase b).length = t - 3 := by
    rw [List.length_erase_of_mem hbmem, List.length_erase_of_mem (List.mem_finRange a),
      List.length_finRange]; omega
  have hlen' : ((((List.finRange (t - 1)).erase a).erase b).take len).length = len := by
    rw [List.length_take, hlen_er]; omega
  refine ⟨?_, hnd.map (fun _ _ h ↦ FKVertex.clique.inj h),
    isChain_map FKVertex.clique (fun hne ↦ Or.inl hne)
      (isChain_of_pairwise (List.nodup_iff_pairwise_ne.mp hnd)), ?_⟩
  · simpa [segCliqueAvoid2] using hlen'
  · simp only [segCliqueAvoid2, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    have h1 := (hnd_er.mem_erase_iff).mp (List.mem_of_mem_take hc)
    have h2 := ((List.nodup_finRange (t - 1)).mem_erase_iff).mp h1.2
    exact ⟨c, rfl, h2.1, h1.1⟩


public section

/-- For `3 ≤ t`, `1 ≤ m`, and `r < t`, the Füredi–Kim graph `fkGraph t m r` is
`cycleGraph (t + 4)`-saturated. -/
theorem fkGraph_isSaturated {t m r : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m) (hr : r < t) :
    IsSaturated (cycleGraph (t + 4)) (fkGraph t m r) := by
  rw [isSaturated_cycleGraph_iff (by omega : 3 ≤ t + 4)]
  refine ⟨fkGraph_cycleGraph_free ht hm, fun u v hne hadj ↦ ?_⟩
  let G := fkGraph t m r
  have hadj_x_y : G.Adj .x .y := Or.inl trivial
  have hadj_y_x : G.Adj .y .x := G.adj_symm hadj_x_y
  have hadj_y_z : G.Adj .y .z := Or.inl trivial
  have hadj_z_y : G.Adj .z .y := G.adj_symm hadj_y_z
  have hadj_z_x : G.Adj .z .x := Or.inl trivial
  have hadj_x_z : G.Adj .x .z := G.adj_symm hadj_z_x
  have hadj_z_w : G.Adj .z .w := Or.inl trivial
  have hadj_w_z : G.Adj .w .z := G.adj_symm hadj_z_w
  have hadj_x_c : ∀ a, G.Adj .x (.clique a) := fun _ ↦ Or.inl trivial
  have hadj_c_x : ∀ a, G.Adj (.clique a) .x := fun a ↦ G.adj_symm (hadj_x_c a)
  have hadj_w_c : ∀ a, G.Adj .w (.clique a) := fun _ ↦ Or.inl trivial
  have hadj_c_w : ∀ a, G.Adj (.clique a) .w := fun a ↦ G.adj_symm (hadj_w_c a)
  have hadj_c_c : ∀ {a b : Fin (t - 1)}, a ≠ b → G.Adj (.clique a) (.clique b) := fun h ↦ Or.inl h
  have hadj_x_p0 : ∀ p, G.Adj .x (.path p ⟨0, by omega⟩) := fun _ ↦ Or.inl rfl
  have hadj_p0_x : ∀ p, G.Adj (.path p ⟨0, by omega⟩) .x := fun p ↦ G.adj_symm (hadj_x_p0 p)
  have hadj_pt_y : ∀ p, G.Adj (.path p ⟨t - 1, by omega⟩) .y :=
    fun _ ↦ Or.inl (Nat.sub_add_cancel (by omega))
  have hadj_y_pt : ∀ p, G.Adj .y (.path p ⟨t - 1, by omega⟩) := fun p ↦ G.adj_symm (hadj_pt_y p)
  have hadj_pend_c : ∀ (j : Fin r) (a : Fin (t - 1)), j.val = a.val →
      G.Adj (.pend j) (.clique a) := fun _ _ h ↦ Or.inl h
  have hadj_c_pend : ∀ (j : Fin r) (a : Fin (t - 1)), j.val = a.val →
      G.Adj (.clique a) (.pend j) := fun j a h ↦ G.adj_symm (hadj_pend_c j a h)
  have symm_walk : ∀ {a b : FKVertex t m r},
      (∃ p : G.Walk b a, p.IsPath ∧ p.length = t + 3) →
      ∃ p : G.Walk a b, p.IsPath ∧ p.length = t + 3 := by
    rintro a b ⟨p, hp, hlen⟩
    exact ⟨p.reverse, hp.reverse, by simpa using hlen⟩
  have path_path_le : ∀ (p q : Fin m) (i j : Fin t), i.val ≤ j.val →
      (p = q → i.val + 1 < j.val) →
      ∃ walk : G.Walk (.path p i) (.path q j), walk.IsPath ∧ walk.length = t + 3 := by
    intro p q i j hij hgap
    by_cases heq : i.val = j.val
    · have hpq : p ≠ q := fun h ↦ by have := hgap h; omega
      let S₁ := segDown t (r := r) p i.val 0
      let S₂ := segDown t (r := r) q (t - 1) j.val
      let L' : List (FKVertex t m r) := S₁ ++ [.x, .z, .y] ++ S₂
      refine exists_path_of_list L' ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp only [L']
        rw [List.append_assoc, List.head?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp [S₁, segDown_length] at this)]
        exact segDown_head? t p (Nat.zero_le _) i.isLt
      · simp only [L']
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S₂, segDown_length, List.length_nil] at this
          omega)]
        exact segDown_getLast? t q (by omega : j.val ≤ t - 1) (by omega)
      · refine nodup_append₃ (segDown_nodup t _ _ _ i.isLt) (by simp)
          (segDown_nodup t _ _ _ (by omega : t - 1 < t))
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨_, rfl, _⟩ := mem_segDown i.isLt hw₁; simp at hw₂
        · obtain ⟨_, rfl, _⟩ := mem_segDown i.isLt hw₁
          obtain ⟨_, heq', _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
          exact hpq (FKVertex.path.inj heq').1
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
      · refine isChain_append (isChain_append (segDown_isChain t _ _ _ (Nat.zero_le _) i.isLt)
          (List.IsChain.cons_cons hadj_x_z (List.IsChain.cons_cons hadj_z_y (.singleton _))) ?_)
          (segDown_isChain t _ _ _ (by omega : j.val ≤ t - 1) (by omega : t - 1 < t)) ?_
        · intro a ha b hb
          rw [segDown_getLast? t p (Nat.zero_le _) i.isLt, Option.mem_def,
            Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_p0_x p
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
            List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha
          rw [segDown_head? t q (by omega : j.val ≤ t - 1) (by omega), Option.mem_def,
            Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_y_pt q
      · simp only [L', S₁, S₂, List.length_append, List.length_cons, List.length_nil,
          segDown_length]; omega
    · by_cases hsucc : j.val = i.val + 1
      · have hpq : p ≠ q := fun h ↦ by have := hgap h; omega
        let S₁ := segUp t (r := r) p i.val (t - 1)
        let S₂ := segUp t (r := r) q 0 j.val
        let L' : List (FKVertex t m r) := S₁ ++ [.y, .x] ++ S₂
        refine exists_path_of_list L' ?_ ?_ ?_ ?_ (k := t + 4) ?_
        · simp only [L']
          rw [List.append_assoc, List.head?_append_of_ne_nil _ (fun h ↦ by
            have := congrArg List.length h; simp only [S₁, segUp_length, List.length_nil] at this
            omega)]
          exact segUp_head? t p (by omega : i.val ≤ t - 1) (by omega)
        · simp only [L']
          rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
            have := congrArg List.length h; simp [S₂, segUp_length] at this)]
          exact segUp_getLast? t q (Nat.zero_le _) j.isLt
        · refine nodup_append₃ (segUp_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
            (segUp_nodup t _ _ _ j.isLt)
            (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
          · obtain ⟨_, rfl, _⟩ := mem_segUp (by omega : t - 1 < t) hw₁; simp at hw₂
          · obtain ⟨_, rfl, _⟩ := mem_segUp (by omega : t - 1 < t) hw₁
            obtain ⟨_, heq', _⟩ := mem_segUp j.isLt hw₂
            exact hpq (FKVertex.path.inj heq').1
          · obtain ⟨_, rfl, _⟩ := mem_segUp j.isLt hw₂; simp at hw₁
        · refine isChain_append (isChain_append
            (segUp_isChain t _ _ _ (by omega : i.val ≤ t - 1) (by omega : t - 1 < t))
            (List.IsChain.cons_cons hadj_y_x (.singleton _)) ?_)
            (segUp_isChain t _ _ _ (Nat.zero_le _) j.isLt) ?_
          · intro a ha b hb
            rw [segUp_getLast? t p (by omega : i.val ≤ t - 1) (by omega), Option.mem_def,
              Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_pt_y p
          · intro a ha b hb
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
              List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
            rw [segUp_head? t q (Nat.zero_le _) j.isLt, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_x_p0 q
        · simp only [L', S₁, S₂, List.length_append, List.length_cons, List.length_nil,
            segUp_length]; omega
      · have hij2 : i.val + 2 ≤ j.val := by omega
        have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := j.val - i.val - 2)
          (by omega)
        let S₁ := segDown t (r := r) p i.val 0
        let C := segCliqueRange t m r (j.val - i.val - 2)
        let S₂ := segDown t (r := r) q (t - 1) j.val
        let L' : List (FKVertex t m r) := S₁ ++ [.x] ++ C ++ [.w, .z, .y] ++ S₂
        refine exists_path_of_list L' ?_ ?_ ?_ ?_ (k := t + 4) ?_
        · simp only [L', List.append_assoc]
          rw [List.head?_append_of_ne_nil _ (fun h ↦ by
            have := congrArg List.length h; simp [S₁, segDown_length] at this)]
          exact segDown_head? t p (Nat.zero_le _) i.isLt
        · simp only [L']
          rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
            have := congrArg List.length h; simp only [S₂, segDown_length, List.length_nil] at this
            omega)]
          exact segDown_getLast? t q (by omega : j.val ≤ t - 1) (by omega)
        · refine nodup_append₅ (segDown_nodup t _ _ _ i.isLt) (by simp) hcr.2.2.2.1 (by simp)
            (segDown_nodup t _ _ _ (by omega : t - 1 < t))
            (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
            (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
            (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
            (fun vtx hw₁ hw₂ ↦ ?_)
          · obtain ⟨_, rfl, _⟩ := mem_segDown i.isLt hw₁; simp at hw₂
          · obtain ⟨_, rfl, _⟩ := mem_segDown i.isLt hw₁
            obtain ⟨_, h⟩ := hcr.2.2.2.2.2 _ hw₂; cases h
          · obtain ⟨_, rfl, _⟩ := mem_segDown i.isLt hw₁; simp at hw₂
          · obtain ⟨idx', rfl, _, hhi'⟩ := mem_segDown i.isLt hw₁
            obtain ⟨idx, heq', hlo, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
            injection heq' with _ hidx
            have : idx'.val = idx.val := congrArg Fin.val hidx; omega
          · obtain ⟨_, h⟩ := hcr.2.2.2.2.2 _ hw₂
            simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
          · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
          · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
            simp only [List.mem_singleton] at hw₁; cases hw₁
          · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁; simp at hw₂
          · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁
            obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; cases h
          · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
        · have hCne : C ≠ [] := fun h ↦ by
            have := congrArg List.length h; simp [C, hcr.1] at this
          refine isChain_append (isChain_append (isChain_append (isChain_append
            (segDown_isChain t _ _ _ (Nat.zero_le _) i.isLt) (.singleton _) ?_) hcr.2.2.2.2.1 ?_)
            (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_y (.singleton _))) ?_)
            (segDown_isChain t _ _ _ (by omega : j.val ≤ t - 1) (by omega : t - 1 < t)) ?_
          · intro a ha b hb
            rw [segDown_getLast? t p (Nat.zero_le _) i.isLt, Option.mem_def,
              Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_p0_x p
          · intro a ha b hb
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
              Option.mem_def, Option.some.injEq] at ha
            rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_x_c _
          · intro a ha b hb
            rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
              Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_c_w _
          · intro a ha b hb
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
              List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
              Option.some.injEq] at ha
            rw [segDown_head? t q (by omega : j.val ≤ t - 1) (by omega), Option.mem_def,
              Option.some.injEq] at hb
            subst ha; subst hb; exact hadj_y_pt q
        · simp only [L', S₁, C, S₂, List.length_append, List.length_cons, List.length_nil,
            segDown_length, hcr.1]; omega
  have x_path : ∀ (p : Fin m) (i : Fin t), 1 ≤ i.val →
      ∃ walk : G.Walk .x (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro p i hi1
    have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := i.val - 1) (by omega)
    let C := segCliqueRange t m r (i.val - 1)
    let S := segDown t (r := r) p (t - 1) i.val
    let L : List (FKVertex t m r) := [.x] ++ C ++ [.w, .z, .y] ++ S
    have hCne : C ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp [C, hcr.1] at this
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · simp only [L]
      rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
        have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
        omega)]
      exact segDown_getLast? t p (by omega : i.val ≤ t - 1) (by omega)
    · refine nodup_append₄ (by simp) hcr.2.2.2.1 (by simp)
        (segDown_nodup t _ _ _ (by omega : t - 1 < t))
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, h⟩ := hcr.2.2.2.2.2 _ hw₂
        simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
      · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
        simp only [List.mem_singleton] at hw₁; cases hw₁
      · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁; simp at hw₂
      · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁
        obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; cases h
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
    · refine isChain_append (isChain_append (isChain_append (.singleton _) hcr.2.2.2.2.1 ?_)
        (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_y (.singleton _))) ?_)
        (segDown_isChain t _ _ _ (by omega : i.val ≤ t - 1) (by omega : t - 1 < t)) ?_
      · intro a ha b hb
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_x_c _
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
          Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_c_w _
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
          List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha
        rw [segDown_head? t p (by omega : i.val ≤ t - 1) (by omega), Option.mem_def,
          Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_y_pt p
    · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hcr.1,
        segDown_length]; omega
  have x_w : ∃ walk : G.Walk .x .w, walk.IsPath ∧ walk.length = t + 3 := by
    let p0 : Fin m := ⟨0, hm⟩
    let S := segUp t (r := r) p0 0 (t - 1)
    let L : List (FKVertex t m r) := [.x] ++ S ++ [.y, .z, .w]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) (segUp_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, h, _⟩ := mem_segUp (by omega : t - 1 < t) hw₂
        simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
      · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segUp (by omega : t - 1 < t) hw₁; simp at hw₂
    · refine isChain_append (isChain_append (.singleton _)
        (segUp_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
        (List.IsChain.cons_cons hadj_y_z (List.IsChain.cons_cons hadj_z_w (.singleton _))) ?_
      · intro a ha b hb
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        rw [segUp_head? t p0 (Nat.zero_le _) (by omega), Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_x_p0 p0
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segUp_length, List.length_nil] at this
          omega),
          segUp_getLast? t p0 (Nat.zero_le _) (by omega), Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_pt_y p0
    · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segUp_length]; omega
  have x_pend : ∀ j : Fin r, ∃ walk : G.Walk .x (.pend j), walk.IsPath ∧ walk.length = t + 3 := by
    intro j
    let a : Fin (t - 1) := ⟨j.val, by omega⟩
    have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := t - 2) (by omega)
    let C := segCliqueAvoid1 (m := m) (r := r) a (t - 2)
    let L : List (FKVertex t m r) := [.x, .y, .z, .w] ++ C ++ [.clique a, .pend j]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) hc1.2.1 (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₂; simp at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with h | h <;> cases h
      · obtain ⟨c, rfl, hca⟩ := hc1.2.2.2 vtx hw₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₂
        rcases hw₂ with h | h
        · exact hca (FKVertex.clique.inj h)
        · cases h
    · refine isChain_middle_opt
        (List.IsChain.cons_cons hadj_x_y (List.IsChain.cons_cons hadj_y_z
          (List.IsChain.cons_cons hadj_z_w (.singleton _))))
        hc1.2.2.1 (List.IsChain.cons_cons (hadj_c_pend j a rfl) (.singleton _)) ?_ ?_ ?_
      · intro hC0 _ _ _ _; have := hc1.1; simp [C, hC0] at this; omega
      · intro a' ha' c hc
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc
        subst ha'; exact hadj_w_c b
      · intro c hc b' hb'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 c hc
        subst hb'; exact hadj_c_c hba
    · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc1.1]; omega
  have y_w : ∃ walk : G.Walk .y .w, walk.IsPath ∧ walk.length = t + 3 := by
    let p0 : Fin m := ⟨0, hm⟩
    let c0 : Fin (t - 1) := ⟨0, by omega⟩
    let S := segDown t (r := r) p0 (t - 1) 0
    let L : List (FKVertex t m r) := [.y] ++ S ++ [.x, .clique c0, .w]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
        simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
      · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₁; simp at hw₂
    · refine isChain_append (isChain_append (.singleton _)
        (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
        (List.IsChain.cons_cons (hadj_x_c c0)
          (List.IsChain.cons_cons (hadj_c_w c0) (.singleton _))) ?_
      · intro a ha b hb
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        rw [segDown_head? t p0 (Nat.zero_le _) (by omega), Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_y_pt p0
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega),
          segDown_getLast? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_p0_x p0
    · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
      omega
  have y_clique : ∀ a : Fin (t - 1),
      ∃ walk : G.Walk .y (.clique a), walk.IsPath ∧ walk.length = t + 3 := by
    intro a
    let p0 : Fin m := ⟨0, hm⟩
    let b : Fin (t - 1) := if ha0 : a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hba : b ≠ a := fun h ↦ by
      have := congrArg Fin.val h
      dsimp only [b] at this
      split_ifs at this <;> simp only at this <;> omega
    let S := segDown t (r := r) p0 (t - 1) 0
    let L : List (FKVertex t m r) := [.y] ++ S ++ [.x, .clique b, .clique a]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t))
        (by simp [List.nodup_cons, hba])
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
        simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
      · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₁; simp at hw₂
    · refine isChain_append (isChain_append (.singleton _)
        (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
        (List.IsChain.cons_cons (hadj_x_c b)
          (List.IsChain.cons_cons (hadj_c_c hba) (.singleton _))) ?_
      · intro a' ha' b' hb'
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
        rw [segDown_head? t p0 (Nat.zero_le _) (by omega), Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_y_pt p0
      · intro a' ha' b' hb'
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega),
          segDown_getLast? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_p0_x p0
    · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
      omega
  have y_path : ∀ (p : Fin m) (i : Fin t), i.val + 1 ≠ t →
      ∃ walk : G.Walk .y (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro p i hi
    have hi_le : i.val ≤ t - 2 := by omega
    have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := t - 2 - i.val) (by omega)
    let C := segCliqueRange t m r (t - 2 - i.val)
    let S := segUp t (r := r) p 0 i.val
    let L : List (FKVertex t m r) := [.y, .z, .w] ++ C ++ [.x] ++ S
    have hCne : C ≠ [] := fun h ↦ by
      have := congrArg List.length h; simp [C, hcr.1] at this
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · simp only [L]
      rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
        have := congrArg List.length h; simp [S, segUp_length] at this)]
      exact segUp_getLast? t p (Nat.zero_le _) i.isLt
    · refine nodup_append₄ (by simp) hcr.2.2.2.1 (by simp) (segUp_nodup t _ _ _ i.isLt)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₂; simp at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl <;> cases hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segUp i.isLt hw₂; simp at hw₁
      · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₁; simp at hw₂
      · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₁
        obtain ⟨_, h, _⟩ := mem_segUp i.isLt hw₂; cases h
      · obtain ⟨_, rfl, _⟩ := mem_segUp i.isLt hw₂; simp at hw₁
    · refine isChain_append (isChain_append (isChain_append
        (List.IsChain.cons_cons hadj_y_z (List.IsChain.cons_cons hadj_z_w (.singleton _)))
        hcr.2.2.2.2.1 ?_) (.singleton _) ?_) (segUp_isChain t _ _ _ (Nat.zero_le _) i.isLt) ?_
      · intro a ha b hb
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha
        rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_w_c _
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
          Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_c_x _
      · intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.mem_def, Option.some.injEq] at ha
        rw [segUp_head? t p (Nat.zero_le _) i.isLt, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb; exact hadj_x_p0 p
    · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hcr.1,
        segUp_length]; omega
  have y_pend : ∀ j : Fin r, ∃ walk : G.Walk .y (.pend j), walk.IsPath ∧ walk.length = t + 3 := by
    intro j
    let p0 : Fin m := ⟨0, hm⟩
    let a : Fin (t - 1) := ⟨j.val, by omega⟩
    let S := segDown t (r := r) p0 (t - 1) 0
    let L : List (FKVertex t m r) := [.y] ++ S ++ [.x, .clique a, .pend j]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
        simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
      · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₁; simp at hw₂
    · refine isChain_append (isChain_append (.singleton _)
        (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
        (List.IsChain.cons_cons (hadj_x_c a)
          (List.IsChain.cons_cons (hadj_c_pend j a rfl) (.singleton _))) ?_
      · intro a' ha' b' hb'
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
        rw [segDown_head? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_y_pt p0
      · intro a' ha' b' hb'
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega),
          segDown_getLast? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_p0_x p0
    · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
      omega
  have z_clique : ∀ a : Fin (t - 1),
      ∃ walk : G.Walk .z (.clique a), walk.IsPath ∧ walk.length = t + 3 := by
    intro a
    let p0 : Fin m := ⟨0, hm⟩
    let S := segDown t (r := r) p0 (t - 1) 0
    let L : List (FKVertex t m r) := [.z, .y] ++ S ++ [.x, .clique a]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> cases h
      · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₁; simp at hw₂
    · refine isChain_append (isChain_append (List.IsChain.cons_cons hadj_z_y (.singleton _))
        (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
        (List.IsChain.cons_cons (hadj_x_c a) (.singleton _)) ?_
      · intro a' ha' b' hb'
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        rw [segDown_head? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_y_pt p0
      · intro a' ha' b' hb'
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega),
          segDown_getLast? t p0 (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_p0_x p0
    · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
      omega
  have z_path : ∀ (p : Fin m) (i : Fin t), ¬(m = 1 ∧ i.val = 0) →
      ∃ walk : G.Walk .z (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro p i hnot
    by_cases hi0 : i.val = 0
    · have hm2 : 2 ≤ m := by omega
      let q : Fin m := if hp0 : p.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hqp : q ≠ p := fun h ↦ by
        have := congrArg Fin.val h
        dsimp only [q] at this
        split_ifs at this <;> simp only at this <;> omega
      let S := segDown t (r := r) q (t - 1) 0
      let L : List (FKVertex t m r) := [.z, .y] ++ S ++ [.x, .path p i]
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · refine nodup_append₃ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t)) (by simp)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> cases h
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₁
          simp [hqp] at hw₂
      · refine isChain_append (isChain_append (List.IsChain.cons_cons hadj_z_y (.singleton _))
          (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_)
          (List.IsChain.cons_cons ?_ (.singleton _)) ?_
        · intro a ha b hb
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha
          rw [segDown_head? t q (Nat.zero_le _) (by omega), Option.mem_def,
            Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_y_pt q
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq]; exact hadj_x_p0 p
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
            have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
            omega),
            segDown_getLast? t q (Nat.zero_le _) (by omega), Option.mem_def,
            Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_p0_x q
      · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
        omega
    · have hi1 : 1 ≤ i.val := by omega
      have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := t - 1 - i.val) (by omega)
      let C := segCliqueRange t m r (t - 1 - i.val)
      let S := segUp t (r := r) p 0 i.val
      let L : List (FKVertex t m r) := [.z, .w] ++ C ++ [.x] ++ S
      have hCne : C ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [C, hcr.1] at this
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · simp only [L]
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp [S, segUp_length] at this)]
        exact segUp_getLast? t p (Nat.zero_le _) i.isLt
      · refine nodup_append₄ (by simp) hcr.2.2.2.1 (by simp) (segUp_nodup t _ _ _ i.isLt)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₂; simp at hw₁
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> cases hw₂
        · obtain ⟨_, rfl, _⟩ := mem_segUp i.isLt hw₂; simp at hw₁
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₁; simp at hw₂
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 vtx hw₁
          obtain ⟨_, h, _⟩ := mem_segUp i.isLt hw₂; cases h
        · obtain ⟨_, rfl, _⟩ := mem_segUp i.isLt hw₂; simp at hw₁
      · refine isChain_append (isChain_append (isChain_append
          (List.IsChain.cons_cons hadj_z_w (.singleton _)) hcr.2.2.2.2.1 ?_)
          (.singleton _) ?_) (segUp_isChain t _ _ _ (Nat.zero_le _) i.isLt) ?_
        · intro a ha b hb
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha
          rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_w_c _
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
            Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_c_x _
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            Option.mem_def, Option.some.injEq] at ha
          rw [segUp_head? t p (Nat.zero_le _) i.isLt, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_x_p0 p
      · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hcr.1,
          segUp_length]; omega
  have z_pend : ∀ j : Fin r, ∃ walk : G.Walk .z (.pend j), walk.IsPath ∧ walk.length = t + 3 := by
    intro j
    let a : Fin (t - 1) := ⟨j.val, by omega⟩
    have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := t - 2) (by omega)
    let C := segCliqueAvoid1 (m := m) (r := r) a (t - 2)
    let L : List (FKVertex t m r) := [.z, .y, .x] ++ C ++ [.w, .clique a, .pend j]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) hc1.2.1 (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₂; simp at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h <;> cases h
      · obtain ⟨c, rfl, hca⟩ := hc1.2.2.2 vtx hw₁
        simp [hca] at hw₂
    · refine isChain_middle_opt
        (List.IsChain.cons_cons hadj_z_y (List.IsChain.cons_cons hadj_y_x (.singleton _)))
        hc1.2.2.1
        (List.IsChain.cons_cons (hadj_w_c a) (List.IsChain.cons_cons (hadj_c_pend j a rfl)
          (.singleton _))) ?_ ?_ ?_
      · intro hC0 _ _ _ _; have := hc1.1; simp [C, hC0] at this; omega
      · intro a' ha' c hc
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst ha'; exact hadj_x_c b
      · intro c hc b' hb'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst hb'; exact hadj_c_w b
    · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc1.1]; omega
  have w_path : ∀ (p : Fin m) (i : Fin t),
      ∃ walk : G.Walk .w (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro p i
    by_cases hilt : i.val ≤ t - 2
    · have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := i.val) (by omega)
      let C := segCliqueRange t m r i.val
      let S := segDown t (r := r) p (t - 1) i.val
      let L : List (FKVertex t m r) := [.w] ++ C ++ [.x, .y] ++ S
      have hCne : C ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [C, hcr.1] at this
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · simp only [L]
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega)]
        exact segDown_getLast? t p (by omega : i.val ≤ t - 1) (by omega)
      · refine nodup_append₄ (by simp) hcr.2.2.2.1 (by simp)
          (segDown_nodup t _ _ _ (by omega : t - 1 < t))
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨_, h⟩ := hcr.2.2.2.2.2 _ hw₂
          simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
        · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁; simp at hw₂
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁
          obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; cases h
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
      · refine isChain_append (isChain_append (isChain_append (.singleton _) hcr.2.2.2.2.1 ?_)
          (List.IsChain.cons_cons hadj_x_y (.singleton _)) ?_)
          (segDown_isChain t _ _ _ (by omega : i.val ≤ t - 1) (by omega : t - 1 < t)) ?_
        · intro a ha b hb
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_w_c _
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
            Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_c_x _
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
            List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          rw [segDown_head? t p (by omega : i.val ≤ t - 1) (by omega), Option.mem_def,
            Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_y_pt p
      · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hcr.1,
          segDown_length]; omega
    · have hi_last : i.val = t - 1 := by omega
      have hcr := segCliqueRange_props (t := t) (m := m) (r := r) (hi := t - 2) (by omega)
      let C := segCliqueRange t m r (t - 2)
      let L : List (FKVertex t m r) := [.w] ++ C ++ [.x, .z, .y, .path p i]
      have hCne : C ≠ [] := fun h ↦ by
        have := congrArg List.length h; simp [C, hcr.1] at this
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · refine nodup_append₃ (by simp) hcr.2.2.2.1 (by simp)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨_, h⟩ := hcr.2.2.2.2.2 _ hw₂
          simp only [List.mem_singleton] at hw₁; subst hw₁; cases h
        · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
        · obtain ⟨_, rfl⟩ := hcr.2.2.2.2.2 _ hw₁; simp at hw₂
      · refine isChain_append (isChain_append (.singleton _) hcr.2.2.2.2.1 ?_)
          (List.IsChain.cons_cons hadj_x_z (List.IsChain.cons_cons hadj_z_y
            (List.IsChain.cons_cons ?_ (.singleton _)))) ?_
        · intro a ha b hb
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
          rw [hcr.2.1, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_w_c _
        · have hieq : i = ⟨t - 1, by omega⟩ := Fin.ext hi_last
          rw [hieq]; exact hadj_y_pt p
        · intro a ha b hb
          rw [List.getLast?_append_of_ne_nil _ hCne, hcr.2.2.1, Option.mem_def,
            Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha; subst hb; exact hadj_c_x _
      · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hcr.1]; omega
  have w_pend : ∀ j : Fin r, ∃ walk : G.Walk .w (.pend j), walk.IsPath ∧ walk.length = t + 3 := by
    intro j
    let a : Fin (t - 1) := ⟨j.val, by omega⟩
    have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := t - 2) (by omega)
    let C := segCliqueAvoid1 (m := m) (r := r) a (t - 2)
    let L : List (FKVertex t m r) := [.w, .z, .y, .x] ++ C ++ [.clique a, .pend j]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) hc1.2.1 (by simp)
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₂; simp at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with h | h <;> cases h
      · obtain ⟨c, rfl, hca⟩ := hc1.2.2.2 vtx hw₁
        simp [hca] at hw₂
    · refine isChain_middle_opt
        (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_y
          (List.IsChain.cons_cons hadj_y_x (.singleton _))))
        hc1.2.2.1 (List.IsChain.cons_cons (hadj_c_pend j a rfl) (.singleton _)) ?_ ?_ ?_
      · intro hC0 _ _ _ _; have := hc1.1; simp [C, hC0] at this; omega
      · intro a' ha' c hc
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst ha'; exact hadj_x_c b
      · intro c hc b' hb'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 c hc; subst hb'; exact hadj_c_c hba
    · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc1.1]; omega
  have clique_path : ∀ (a : Fin (t - 1)) (p : Fin m) (i : Fin t),
      ∃ walk : G.Walk (.clique a) (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro a p i
    by_cases hi0 : i.val = 0
    · let S := segDown t (r := r) p (t - 1) 0
      let L : List (FKVertex t m r) := [.clique a, .x, .z, .y] ++ S
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        simp only [L]
        rw [hieq, List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega)]
        exact segDown_getLast? t p (Nat.zero_le _) (by omega)
      · refine nodup_append₂ (by simp) (segDown_nodup t _ _ _ (by omega : t - 1 < t))
          fun vtx hw₁ hw₂ ↦ ?_
        obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂
        simp at hw₁
      · refine isChain_append (List.IsChain.cons_cons (hadj_c_x a)
          (List.IsChain.cons_cons hadj_x_z (List.IsChain.cons_cons hadj_z_y (.singleton _))))
          (segDown_isChain t _ _ _ (Nat.zero_le _) (by omega : t - 1 < t)) ?_
        intro a' ha' b' hb'
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        rw [segDown_head? t p (Nat.zero_le _) (by omega), Option.mem_def,
          Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_y_pt p
      · simp only [L, S, List.length_append, List.length_cons, List.length_nil, segDown_length]
        omega
    · have hi1 : 1 ≤ i.val := by omega
      have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := i.val - 1) (by omega)
      let C := segCliqueAvoid1 (m := m) (r := r) a (i.val - 1)
      let S := segDown t (r := r) p (t - 1) i.val
      let L : List (FKVertex t m r) := [.clique a] ++ C ++ [.w, .z, .x, .y] ++ S
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · simp only [L]
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega)]
        exact segDown_getLast? t p (by omega : i.val ≤ t - 1) (by omega)
      · refine nodup_append₄ (by simp) hc1.2.1 (by simp)
          (segDown_nodup t _ _ _ (by omega : t - 1 < t))
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · simp only [List.mem_singleton] at hw₁; subst hw₁
          obtain ⟨b, h, hba⟩ := hc1.2.2.2 _ hw₂
          exact hba (FKVertex.clique.inj h).symm
        · simp only [List.mem_singleton] at hw₁; subst hw₁; simp at hw₂
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
        · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 _ hw₁; simp at hw₂
        · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 _ hw₁
          obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; cases h
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
      · refine isChain_append (isChain_middle_opt (.singleton _) hc1.2.2.1
          (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_x
            (List.IsChain.cons_cons hadj_x_y (.singleton _)))) ?_ ?_ ?_)
          (segDown_isChain t _ _ _ (by omega : i.val ≤ t - 1) (by omega : t - 1 < t)) ?_
        · intro _ a' ha' b' hb'
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          subst ha'; subst hb'; exact hadj_c_w a
        · intro a' ha' c hc
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
          obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 c hc; subst ha'; exact hadj_c_c hba.symm
        · intro c hc b' hb'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst hb'; exact hadj_c_w b
        · intro a' ha' b' hb'
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
            List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_singleton,
            Option.mem_def, Option.some.injEq] at ha'
          rw [segDown_head? t p (by omega : i.val ≤ t - 1) (by omega), Option.mem_def,
            Option.some.injEq] at hb'
          subst ha'; subst hb'; exact hadj_y_pt p
      · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hc1.1,
          segDown_length]; omega
  have clique_pend : ∀ (a : Fin (t - 1)) (j : Fin r), a.val ≠ j.val →
      ∃ walk : G.Walk (.clique a) (.pend j), walk.IsPath ∧ walk.length = t + 3 := by
    intro a j hne_aj
    let b : Fin (t - 1) := ⟨j.val, by omega⟩
    have hab : a ≠ b := fun h ↦ hne_aj (congrArg Fin.val h)
    have hc2 := segCliqueAvoid2_props (t := t) (m := m) (r := r) hab (len := t - 3) (by omega)
    let C := segCliqueAvoid2 (m := m) (r := r) a b (t - 3)
    let L : List (FKVertex t m r) := [.clique a] ++ C ++ [.w, .z, .y, .x, .clique b, .pend j]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) hc2.2.1 (by simp [List.nodup_cons])
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · simp only [List.mem_singleton] at hw₁; subst hw₁
        obtain ⟨c, hc_eq, hca, _⟩ := hc2.2.2.2 _ hw₂
        exact hca (FKVertex.clique.inj hc_eq).symm
      · simp only [List.mem_singleton] at hw₁; subst hw₁
        simp [hab] at hw₂
      · obtain ⟨c, rfl, _, hcb⟩ := hc2.2.2.2 _ hw₁
        simp [hcb] at hw₂
    · refine isChain_middle_opt (.singleton _) hc2.2.2.1
        (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_y
          (List.IsChain.cons_cons hadj_y_x (List.IsChain.cons_cons (hadj_x_c b)
            (List.IsChain.cons_cons (hadj_c_pend j b rfl) (.singleton _)))))) ?_ ?_ ?_
      · intro _ a' ha' b' hb'
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_c_w a
      · intro a' ha' c hc
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha'
        obtain ⟨d, rfl, hda, _⟩ := hc2.2.2.2 c hc; subst ha'; exact hadj_c_c hda.symm
      · intro c hc b' hb'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        obtain ⟨d, rfl, _, _⟩ := hc2.2.2.2 c hc; subst hb'; exact hadj_c_w d
    · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc2.1]; omega
  have pend_path : ∀ (j : Fin r) (p : Fin m) (i : Fin t),
      ∃ walk : G.Walk (.pend j) (.path p i), walk.IsPath ∧ walk.length = t + 3 := by
    intro j p i
    let a : Fin (t - 1) := ⟨j.val, by omega⟩
    by_cases hi0 : i.val = 0
    · have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := t - 2) (by omega)
      let C := segCliqueAvoid1 (m := m) (r := r) a (t - 2)
      let L : List (FKVertex t m r) := [.pend j, .clique a] ++ C ++ [.w, .z, .x, .path p i]
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      · refine nodup_append₃ (by simp) hc1.2.1 (by simp)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 vtx hw₂
          simp [hba] at hw₁
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h | h | h <;> cases h
        · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₁; simp at hw₂
      · refine isChain_middle_opt
          (List.IsChain.cons_cons (hadj_pend_c j a rfl) (.singleton _)) hc1.2.2.1
          (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_x
            (List.IsChain.cons_cons ?_ (.singleton _)))) ?_ ?_ ?_
        · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hieq]; exact hadj_x_p0 p
        · intro hC0 _ _ _ _; have := hc1.1; simp [C, hC0] at this; omega
        · intro a' ha' c hc
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha'
          obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 c hc; subst ha'; exact hadj_c_c hba.symm
        · intro c hc b' hb'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst hb'; exact hadj_c_w b
      · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc1.1]; omega
    · have hi1 : 1 ≤ i.val := by omega
      have hc1 := segCliqueAvoid1_props (t := t) (m := m) (r := r) a (len := i.val - 1) (by omega)
      let C := segCliqueAvoid1 (m := m) (r := r) a (i.val - 1)
      let S := segDown t (r := r) p (t - 1) i.val
      let L : List (FKVertex t m r) := [.pend j, .clique a] ++ C ++ [.w, .z, .y] ++ S
      refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
      · simp [L]
      · simp only [L]
        rw [List.getLast?_append_of_ne_nil _ (fun h ↦ by
          have := congrArg List.length h; simp only [S, segDown_length, List.length_nil] at this
          omega)]
        exact segDown_getLast? t p (by omega : i.val ≤ t - 1) (by omega)
      · refine nodup_append₄ (by simp) hc1.2.1 (by simp)
          (segDown_nodup t _ _ _ (by omega : t - 1 < t))
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
          (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
        · obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 vtx hw₂
          simp [hba] at hw₁
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
          rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h | h <;> cases h
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
        · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₁; simp at hw₂
        · obtain ⟨_, rfl, _⟩ := hc1.2.2.2 vtx hw₁
          obtain ⟨_, h, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; cases h
        · obtain ⟨_, rfl, _⟩ := mem_segDown (by omega : t - 1 < t) hw₂; simp at hw₁
      · refine isChain_append (isChain_middle_opt
          (List.IsChain.cons_cons (hadj_pend_c j a rfl) (.singleton _)) hc1.2.2.1
          (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_y (.singleton _)))
          ?_ ?_ ?_) (segDown_isChain t _ _ _ (by omega : i.val ≤ t - 1) (by omega : t - 1 < t)) ?_
        · intro _ a' ha' b' hb'
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          subst ha'; subst hb'; exact hadj_c_w a
        · intro a' ha' c hc
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha'
          obtain ⟨b, rfl, hba⟩ := hc1.2.2.2 c hc; subst ha'; exact hadj_c_c hba.symm
        · intro c hc b' hb'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
          obtain ⟨b, rfl, _⟩ := hc1.2.2.2 c hc; subst hb'; exact hadj_c_w b
        · intro a' ha' b' hb'
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons,
            List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
            Option.some.injEq] at ha'
          rw [segDown_head? t p (by omega : i.val ≤ t - 1) (by omega), Option.mem_def,
            Option.some.injEq] at hb'
          subst ha'; subst hb'; exact hadj_y_pt p
      · simp only [L, C, S, List.length_append, List.length_cons, List.length_nil, hc1.1,
          segDown_length]; omega
  have pend_pend : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      ∃ walk : G.Walk (.pend j₁) (.pend j₂), walk.IsPath ∧ walk.length = t + 3 := by
    intro j₁ j₂ hjne
    let a : Fin (t - 1) := ⟨j₁.val, by omega⟩
    let b : Fin (t - 1) := ⟨j₂.val, by omega⟩
    have hab : a ≠ b := fun h ↦ hjne (Fin.ext (by simpa [a, b] using congrArg Fin.val h))
    have hc2 := segCliqueAvoid2_props (t := t) (m := m) (r := r) hab (len := t - 3) (by omega)
    let C := segCliqueAvoid2 (m := m) (r := r) a b (t - 3)
    let L : List (FKVertex t m r) :=
      [.pend j₁, .clique a] ++ C ++ [.w, .z, .x, .clique b, .pend j₂]
    refine exists_path_of_list L ?_ ?_ ?_ ?_ (k := t + 4) ?_
    · simp [L]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    · refine nodup_append₃ (by simp) hc2.2.1 (by simp [List.nodup_cons])
        (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_) (fun vtx hw₁ hw₂ ↦ ?_)
      · rcases hc2.2.2.2 vtx hw₂ with ⟨c, rfl, hca, _⟩
        simp [hca] at hw₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁
        rcases hw₁ with rfl | rfl
        · simp [hjne] at hw₂
        · simp [hab] at hw₂
      · obtain ⟨c, rfl, _, hcb⟩ := hc2.2.2.2 vtx hw₁
        simp [hcb] at hw₂
    · refine isChain_middle_opt
        (List.IsChain.cons_cons (hadj_pend_c j₁ a rfl) (.singleton _)) hc2.2.2.1
        (List.IsChain.cons_cons hadj_w_z (List.IsChain.cons_cons hadj_z_x
          (List.IsChain.cons_cons (hadj_x_c b)
            (List.IsChain.cons_cons (hadj_c_pend j₂ b rfl) (.singleton _))))) ?_ ?_ ?_
      · intro _ a' ha' b' hb'
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        subst ha'; subst hb'; exact hadj_c_w a
      · intro a' ha' c hc
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at ha'
        obtain ⟨d, rfl, hda, _⟩ := hc2.2.2.2 c hc; subst ha'; exact hadj_c_c hda.symm
      · intro c hc b' hb'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb'
        obtain ⟨d, rfl, _, _⟩ := hc2.2.2.2 c hc; subst hb'; exact hadj_c_w d
    · simp only [L, C, List.length_append, List.length_cons, List.length_nil, hc2.1]; omega
  cases u with
  | x =>
    cases v with
    | x => exact False.elim (hne rfl)
    | y => exact False.elim (hadj hadj_x_y)
    | z => exact False.elim (hadj hadj_x_z)
    | w => exact x_w
    | clique a => exact False.elim (hadj (hadj_x_c a))
    | path p i =>
      by_cases hi0 : i.val = 0
      · exact False.elim (hadj (Or.inl hi0))
      · exact x_path p i (by omega)
    | pend j => exact x_pend j
  | y =>
    cases v with
    | x => exact False.elim (hadj hadj_y_x)
    | y => exact False.elim (hne rfl)
    | z => exact False.elim (hadj hadj_y_z)
    | w => exact y_w
    | clique a => exact y_clique a
    | path p i =>
      by_cases hit : i.val + 1 = t
      · exact False.elim (hadj (Or.inr hit))
      · exact y_path p i hit
    | pend j => exact y_pend j
  | z =>
    cases v with
    | x => exact False.elim (hadj hadj_z_x)
    | y => exact False.elim (hadj hadj_z_y)
    | z => exact False.elim (hne rfl)
    | w => exact False.elim (hadj hadj_z_w)
    | clique a => exact z_clique a
    | path p i =>
      by_cases hcond : m = 1 ∧ i.val = 0
      · exact False.elim (hadj (Or.inl hcond))
      · exact z_path p i hcond
    | pend j => exact z_pend j
  | w =>
    cases v with
    | x => exact symm_walk x_w
    | y => exact symm_walk y_w
    | z => exact False.elim (hadj hadj_w_z)
    | w => exact False.elim (hne rfl)
    | clique a => exact False.elim (hadj (hadj_w_c a))
    | path p i => exact w_path p i
    | pend j => exact w_pend j
  | clique a =>
    cases v with
    | x => exact False.elim (hadj (hadj_c_x a))
    | y => exact symm_walk (y_clique a)
    | z => exact symm_walk (z_clique a)
    | w => exact False.elim (hadj (hadj_c_w a))
    | clique b =>
      by_cases hab : a = b
      · exact False.elim (hne (congrArg FKVertex.clique hab))
      · exact False.elim (hadj (hadj_c_c hab))
    | path p i => exact clique_path a p i
    | pend j =>
      by_cases haj : a.val = j.val
      · exact False.elim (hadj (hadj_c_pend j a haj.symm))
      · exact clique_pend a j haj
  | path p i =>
    cases v with
    | x =>
      by_cases hi0 : i.val = 0
      · exact False.elim (hadj (Or.inr hi0))
      · exact symm_walk (x_path p i (by omega))
    | y =>
      by_cases hit : i.val + 1 = t
      · exact False.elim (hadj (Or.inl hit))
      · exact symm_walk (y_path p i hit)
    | z =>
      by_cases hcond : m = 1 ∧ i.val = 0
      · exact False.elim (hadj (Or.inr hcond))
      · exact symm_walk (z_path p i hcond)
    | w => exact symm_walk (w_path p i)
    | clique a => exact symm_walk (clique_path a p i)
    | path q j =>
      by_cases hij : i.val ≤ j.val
      · refine path_path_le p q i j hij fun hpq ↦ ?_
        subst hpq
        have hij_ne : i.val ≠ j.val := fun h ↦ hne (congrArg (FKVertex.path p) (Fin.ext h))
        have hnot_succ : i.val + 1 ≠ j.val := fun h ↦
          hadj (Or.inl ⟨rfl, h⟩); omega
      · refine symm_walk (path_path_le q p j i (by omega) fun hqp ↦ ?_)
        subst hqp
        have hij_ne : j.val ≠ i.val := fun h ↦
          hne (congrArg (FKVertex.path q) (Fin.ext h.symm))
        have hnot_succ : j.val + 1 ≠ i.val := fun h ↦
          hadj (Or.inr ⟨rfl, h⟩); omega
    | pend j => exact symm_walk (pend_path j p i)
  | pend j =>
    cases v with
    | x => exact symm_walk (x_pend j)
    | y => exact symm_walk (y_pend j)
    | z => exact symm_walk (z_pend j)
    | w => exact symm_walk (w_pend j)
    | clique a =>
      by_cases haj : a.val = j.val
      · exact False.elim (hadj (hadj_pend_c j a haj.symm))
      · exact symm_walk (clique_pend a j haj)
    | path p i => exact pend_path j p i
    | pend j₂ =>
      by_cases hj : j = j₂
      · exact False.elim (hne (congrArg FKVertex.pend hj))
      · exact pend_pend j j₂ hj

end

end FurediKimInternal

end SimpleGraph
