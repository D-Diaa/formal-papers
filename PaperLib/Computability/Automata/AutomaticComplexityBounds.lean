/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.AutomaticComplexity

/-!
# Invariances and Upper Bounds for Nondeterministic Automatic Complexity

This module establishes the core structural invariances and the Hyde--Kjos-Hanssen linear upper
bound for exact (`NFA.exactNondetComplexity`, $A_{Ne}$) and unique (`NFA.uniqueNondetComplexity`,
$A_N$) nondeterministic automatic complexity over arbitrary alphabets, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reversal invariance**: path reversal (`NFA.Path.snoc`, `NFA.Path.reverse`,
   `NFA.Path.reverseEquiv`, `NFA.AcceptingPath.reverseEquiv`) and equality of $A_{Ne}$ and $A_N$
   under word reversal (`NFA.exactNondetComplexity_reverse`, `NFA.uniqueNondetComplexity_reverse`).
2. **Alphabet-map operations and invariance**: pushforward (`NFA.mapAlphabet`) and pullback
   (`NFA.comapAlphabet`) of NFAs along alphabet maps, accepting-path equivalences, and invariance of
   $A_{Ne}$ and $A_N$ under injective embeddings (`NFA.exactNondetComplexity_map_of_injective`,
   `NFA.uniqueNondetComplexity_map_of_injective`).
3. **Small-word values and the Hyde--Kjos-Hanssen bound**: exact complexity $1$ on words of length
   at most $1$, the one-letter increment bound $A_N(xa) \le A_N(x) + 1$, and the half-length bound
   $A_N(x) \le \lfloor |x| / 2 \rfloor + 1$ (`NFA.uniqueNondetComplexity_le_half_length_add_one`).

## Main definitions

* `NFA.Path.snoc`, `NFA.Path.reverse`, `NFA.Path.reverseEquiv`, `NFA.AcceptingPath.reverseEquiv`:
  path reversal and accepting-path equivalence under `NFA.reverse`.
* `NFA.mapAlphabet`, `NFA.comapAlphabet`, `NFA.AcceptingPath.comapAlphabetEquiv`,
  `NFA.AcceptingPath.mapAlphabetEquiv`: alphabet pushforward and pullback operations and
  corresponding accepting-path equivalences.

## Main results

* `NFA.exactNondetComplexity_reverse`, `NFA.uniqueNondetComplexity_reverse`: reversal invariance
  of `A_{Ne}` and `A_N`.
* `NFA.exactNondetComplexity_map_of_injective`, `NFA.uniqueNondetComplexity_map_of_injective`:
  invariance of `A_{Ne}` and `A_N` under injective alphabet maps.
* `NFA.exactNondetComplexity_nil`, `NFA.uniqueNondetComplexity_nil`,
  `NFA.exactNondetComplexity_singleton`, `NFA.uniqueNondetComplexity_singleton`: complexity of empty
  and one-letter words.
* `NFA.uniqueNondetComplexity_append_singleton_le`,
  `NFA.uniqueNondetComplexity_le_half_length_add_one`: the Hyde--Kjos-Hanssen upper bound
  `A_N(x) ≤ x.length / 2 + 1`.

## References

* Kayleigh K. Hyde and Bjørn Kjos-Hanssen (2015), *Nondeterministic Automatic Complexity of
  Overlap-Free and Almost Square-Free Words*, Electron. J. Combin. **22** (2015), no. 3, P3.22,
  `doi:10.37236/4851`, `arXiv:1402.3856`.
* Jeffrey Shallit and Ming-Wei Wang (2001), *Automatic complexity of strings*, J. Autom. Lang.
  Comb. **6** (2001), no. 4, 537--554, `Zbl 1004.68077`.

## Tags

nondeterministic finite automaton, automatic complexity, Hyde-Kjos-Hanssen bound, reversal
invariance
-/

public section

universe u v u'

namespace NFA

section ReversalInvariance

variable {α : Type u} {σ : Type v} {M : NFA α σ}

/-- Appends a single transition to the right end of an `NFA.Path`. -/
def Path.snoc {s t u : σ} {x : List α} {a : α} :
    M.Path s t x → u ∈ M.step t a → M.Path s u (x ++ [a])
  | .nil s, h => Path.cons u s u a [] h (Path.nil u)
  | .cons r s t b xs hr q, h => Path.cons r s u b (xs ++ [a]) hr (q.snoc h)

@[simp]
theorem Path.toList_snoc {s t u : σ} {x : List α} {a : α}
    (p : M.Path s t x) (h : u ∈ M.step t a) :
    (p.snoc h).toList = p.toList ++ [u] := by
  induction p with
  | nil s =>
    dsimp only [Path.snoc]
    rw [Path.toList_cons, Path.toList_nil, Path.toList_nil]
    rfl
  | cons r s t b xs hr q ih => simp [Path.snoc, ih]

@[simp]
private theorem toList_cast_word {M : NFA α σ} {s t : σ} {x y : List α}
    (h : x = y) (p : M.Path s t x) :
    (h ▸ p).toList = p.toList := by
  subst h
  rfl

private theorem mem_reverse_step {M : NFA α σ} {s t : σ} {a : α} :
    s ∈ M.reverse.step t a ↔ t ∈ M.step s a := Iff.rfl

/-- Reverses an `M.Path s t x` into an `M.reverse.Path t s x.reverse`. -/
def Path.reverse {s t : σ} {x : List α} : M.Path s t x → M.reverse.Path t s x.reverse
  | .nil s => Path.nil s
  | .cons _r s t a xs h q =>
    (List.reverse_cons (a := a) (as := xs)).symm ▸
      (Path.reverse q).snoc (mem_reverse_step.mpr h)

@[simp]
theorem Path.toList_reverse {s t : σ} {x : List α} (p : M.Path s t x) :
    p.reverse.toList = p.toList.reverse := by
  induction p with
  | nil s => simp [Path.reverse]
  | cons r s t a xs h q ih =>
    dsimp only [Path.reverse]
    rw [toList_cast_word, Path.toList_snoc, ih, Path.toList_cons, List.reverse_cons]

private def pathOfReverse {M : NFA α σ} {s t : σ} {y : List α} :
    M.reverse.Path t s y → M.Path s t y.reverse
  | .nil s => Path.nil s
  | .cons _r t s a xs h q =>
    (List.reverse_cons (a := a) (as := xs)).symm ▸
      (pathOfReverse q).snoc (mem_reverse_step.mp h)

private theorem toList_pathOfReverse {M : NFA α σ} {s t : σ} {y : List α}
    (q : M.reverse.Path t s y) :
    (pathOfReverse q).toList = q.toList.reverse := by
  induction q with
  | nil s => simp [pathOfReverse]
  | cons r t s a xs h q ih =>
    dsimp only [pathOfReverse]
    rw [toList_cast_word, Path.toList_snoc, ih, Path.toList_cons, List.reverse_cons]

/-- Equivalence between `M.Path s t x` and `M.reverse.Path t s x.reverse`. -/
def Path.reverseEquiv (s t : σ) (x : List α) : M.Path s t x ≃ M.reverse.Path t s x.reverse where
  toFun := Path.reverse
  invFun q := (List.reverse_reverse x) ▸ pathOfReverse q
  left_inv p := by
    apply Path.toList_injective
    dsimp only
    rw [toList_cast_word, toList_pathOfReverse, Path.toList_reverse, List.reverse_reverse]
  right_inv q := by
    apply Path.toList_injective
    dsimp only
    rw [Path.toList_reverse, toList_cast_word, toList_pathOfReverse, List.reverse_reverse]

/-- Equivalence between accepting paths of `M` on `x` and accepting paths of `M.reverse` on
`x.reverse`. -/
def AcceptingPath.reverseEquiv (M : NFA α σ) (x : List α) :
    M.AcceptingPath x ≃ M.reverse.AcceptingPath x.reverse where
  toFun p := ⟨p.finish, p.start, p.finish_mem, p.start_mem, p.path.reverse⟩
  invFun q :=
    ⟨q.finish, q.start, q.finish_mem, q.start_mem,
      (Path.reverseEquiv q.finish q.start x).symm q.path⟩
  left_inv p := by
    rw [AcceptingPath.ext_iff]
    refine ⟨rfl, rfl, ?_⟩
    exact (Path.reverseEquiv p.start p.finish x).left_inv p.path
  right_inv q := by
    rw [AcceptingPath.ext_iff]
    refine ⟨rfl, rfl, ?_⟩
    exact (Path.reverseEquiv q.finish q.start x).right_inv q.path

@[simp, grind =]
theorem exactAccepts_reverse_iff (M : NFA α σ) (x : List α) :
    M.reverse.ExactAccepts x.reverse ↔ M.ExactAccepts x := by
  simp only [exactAccepts_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨by simpa using mem_accepts_reverse.mp hx, fun y hlen hy ↦ ?_⟩
    have hyrev : y.reverse.length = x.reverse.length := by simpa using hlen
    have hy' : y.reverse ∈ M.reverse.accepts := mem_accepts_reverse.mpr (by simpa using hy)
    have hreq := h y.reverse hyrev hy'
    simpa using congrArg List.reverse hreq
  · rintro ⟨hx, h⟩
    refine ⟨mem_accepts_reverse.mpr (by simpa using hx), fun y hlen hy ↦ ?_⟩
    have hyrev : y.reverse.length = x.length := by simpa using hlen
    have hy' : y.reverse ∈ M.accepts := mem_accepts_reverse.mp hy
    have hreq := h y.reverse hyrev hy'
    simpa using congrArg List.reverse hreq

@[simp, grind =]
theorem uniqueAccepts_reverse_iff (M : NFA α σ) (x : List α) :
    M.reverse.UniqueAccepts x.reverse ↔ M.UniqueAccepts x := by
  simp only [uniqueAccepts_iff, exactAccepts_reverse_iff]
  constructor
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.reverseEquiv M x).injective.subsingleton⟩
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.reverseEquiv M x).symm.injective.subsingleton⟩

private theorem exactNondetComplexity_reverse_le (x : List α) :
    exactNondetComplexity x.reverse ≤ exactNondetComplexity x := by
  obtain ⟨M, _, hex⟩ := exists_exactAccepts_exactNondetComplexity x
  obtain ⟨ap⟩ := mem_accepts_iff_nonempty_acceptingPath.mp hex.mem_accepts
  let Mp := inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1
  have hrev_start : Mp.reverse.IsSingleStart :=
    (isSingleStart_iff Mp.reverse).mpr ⟨_, inducedBySeq_accept x _⟩
  have hrev_ex : Mp.reverse.ExactAccepts x.reverse :=
    (exactAccepts_reverse_iff Mp x).mpr (inducedBySeq_exactAccepts hex ap)
  exact (exactNondetComplexity_le_iff_fin x.reverse _).mpr ⟨Mp.reverse, hrev_start, hrev_ex⟩

/-- Exact nondeterministic automatic complexity is invariant under word reversal. -/
@[simp, grind =]
theorem exactNondetComplexity_reverse (x : List α) :
    exactNondetComplexity x.reverse = exactNondetComplexity x :=
  Nat.le_antisymm (exactNondetComplexity_reverse_le x)
    (by simpa [List.reverse_reverse] using exactNondetComplexity_reverse_le x.reverse)

private theorem uniqueNondetComplexity_reverse_le (x : List α) :
    uniqueNondetComplexity x.reverse ≤ uniqueNondetComplexity x := by
  obtain ⟨M, _, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
  obtain ⟨ap⟩ := mem_accepts_iff_nonempty_acceptingPath.mp huq.exactAccepts.mem_accepts
  let Mp := inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1
  have hrev_start : Mp.reverse.IsSingleStart :=
    (isSingleStart_iff Mp.reverse).mpr ⟨_, inducedBySeq_accept x _⟩
  have hrev_uq : Mp.reverse.UniqueAccepts x.reverse :=
    (uniqueAccepts_reverse_iff Mp x).mpr (inducedBySeq_uniqueAccepts huq ap)
  exact (uniqueNondetComplexity_le_iff_fin x.reverse _).mpr ⟨Mp.reverse, hrev_start, hrev_uq⟩

/-- Unique nondeterministic automatic complexity is invariant under word reversal. -/
@[simp, grind =]
theorem uniqueNondetComplexity_reverse (x : List α) :
    uniqueNondetComplexity x.reverse = uniqueNondetComplexity x :=
  Nat.le_antisymm (uniqueNondetComplexity_reverse_le x)
    (by simpa [List.reverse_reverse] using uniqueNondetComplexity_reverse_le x.reverse)

end ReversalInvariance

section AlphabetMapInvariance

variable {α : Type u} {σ : Type v} {β : Type u'}

/-- Pushforward of an `NFA` along an alphabet map `f : α → β`. -/
def mapAlphabet (f : α → β) (M : NFA α σ) : NFA β σ where
  step q b := { p | ∃ a : α, f a = b ∧ p ∈ M.step q a }
  start := M.start
  accept := M.accept

/-- Pullback of an `NFA` along an alphabet map `f : α → β`. -/
def comapAlphabet (f : α → β) (M : NFA β σ) : NFA α σ where
  step q a := M.step q (f a)
  start := M.start
  accept := M.accept

@[simp, grind =]
theorem mapAlphabet_step (f : α → β) (M : NFA α σ) (q : σ) (b : β) :
    (M.mapAlphabet f).step q b = { p | ∃ a : α, f a = b ∧ p ∈ M.step q a } := by
  rfl

@[simp, grind =]
theorem mapAlphabet_start (f : α → β) (M : NFA α σ) :
    (M.mapAlphabet f).start = M.start := by
  rfl

@[simp, grind =]
theorem mapAlphabet_accept (f : α → β) (M : NFA α σ) :
    (M.mapAlphabet f).accept = M.accept := by
  rfl

@[simp, grind =]
theorem comapAlphabet_step (f : α → β) (M : NFA β σ) (q : σ) (a : α) :
    (M.comapAlphabet f).step q a = M.step q (f a) := by
  rfl

@[simp, grind =]
theorem comapAlphabet_start (f : α → β) (M : NFA β σ) :
    (M.comapAlphabet f).start = M.start := by
  rfl

@[simp, grind =]
theorem comapAlphabet_accept (f : α → β) (M : NFA β σ) :
    (M.comapAlphabet f).accept = M.accept := by
  rfl

/-- State evaluation along `M.comapAlphabet f` agrees with evaluating `M` on `x.map f`. -/
theorem evalFrom_comapAlphabet (f : α → β) (M : NFA β σ) (S : Set σ) (x : List α) :
    (M.comapAlphabet f).evalFrom S x = M.evalFrom S (x.map f) := by
  induction x generalizing S with
  | nil => rfl
  | cons a x ih =>
    have hstep : (M.comapAlphabet f).stepSet S a = M.stepSet S (f a) := by
      ext p; simp [mem_stepSet]
    simp [evalFrom_cons, hstep, ih]

@[simp, grind =]
theorem mem_accepts_comapAlphabet_iff (f : α → β) (M : NFA β σ) (x : List α) :
    x ∈ (M.comapAlphabet f).accepts ↔ x.map f ∈ M.accepts := by
  simp [mem_accepts, evalFrom_comapAlphabet]

private def pathComapAlphabet (f : α → β) {M : NFA β σ} {s t : σ} {x : List α} :
    (M.comapAlphabet f).Path s t x → M.Path s t (x.map f)
  | .nil s => Path.nil s
  | .cons r s t a xs h q =>
    Path.cons r s t (f a) (xs.map f) (by simpa [comapAlphabet_step] using h) (pathComapAlphabet f q)

private theorem toList_pathComapAlphabet (f : α → β) {M : NFA β σ} {s t : σ} {x : List α}
    (p : (M.comapAlphabet f).Path s t x) :
    (pathComapAlphabet f p).toList = p.toList := by
  induction p with
  | nil _ =>
    dsimp only [pathComapAlphabet]
    rw [Path.toList_nil, Path.toList_nil]
  | cons _ _ _ _ _ _ _ ih =>
    dsimp only [pathComapAlphabet]
    rw [Path.toList_cons, Path.toList_cons, ih]

private def pathUncomapAlphabet (f : α → β) {M : NFA β σ} :
    ∀ {s t : σ} {x : List α}, M.Path s t (x.map f) → (M.comapAlphabet f).Path s t x
  | _, _, [], .nil s => Path.nil s
  | _, _, a :: xs, .cons r s t _ _ h q =>
    Path.cons r s t a xs (by simpa [comapAlphabet_step] using h) (pathUncomapAlphabet f q)

private theorem toList_pathUncomapAlphabet (f : α → β) {M : NFA β σ} {s t : σ} {x : List α}
    (q : M.Path s t (x.map f)) :
    (pathUncomapAlphabet f q).toList = q.toList := by
  induction x generalizing s with
  | nil =>
    cases q
    dsimp only [pathUncomapAlphabet]
    rw [Path.toList_nil, Path.toList_nil]
  | cons a xs ih =>
    cases q with
    | cons r _ _ _ _ h q' =>
      rw [pathUncomapAlphabet, Path.toList_cons, Path.toList_cons, ih q']

/-- Accepting paths of `M.comapAlphabet f` on `x` biject with accepting paths of `M` on
`x.map f`. -/
def AcceptingPath.comapAlphabetEquiv (f : α → β) (M : NFA β σ) (x : List α) :
    (M.comapAlphabet f).AcceptingPath x ≃ M.AcceptingPath (x.map f) where
  toFun p :=
    ⟨p.start, p.finish, p.start_mem, p.finish_mem, pathComapAlphabet f p.path⟩
  invFun q :=
    ⟨q.start, q.finish, q.start_mem, q.finish_mem, pathUncomapAlphabet f q.path⟩
  left_inv p := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, AcceptingPath.toList_def,
      toList_pathUncomapAlphabet f, toList_pathComapAlphabet f]
  right_inv q := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, AcceptingPath.toList_def,
      toList_pathComapAlphabet f, toList_pathUncomapAlphabet f]

/-- State evaluation along `M.mapAlphabet f` on `x.map f` agrees with evaluating `M` on `x` when
`f` is injective. -/
theorem evalFrom_mapAlphabet_map {f : α → β} (hf : Function.Injective f) (M : NFA α σ)
    (S : Set σ) (x : List α) :
    (M.mapAlphabet f).evalFrom S (x.map f) = M.evalFrom S x := by
  induction x generalizing S with
  | nil => rfl
  | cons a x ih =>
    have hstep : (M.mapAlphabet f).stepSet S (f a) = M.stepSet S a := by
      ext p
      simp only [mem_stepSet, mapAlphabet_step, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, a', ha', hqp⟩
        exact ⟨q, hq, hf ha' ▸ hqp⟩
      · rintro ⟨q, hq, hqp⟩
        exact ⟨q, hq, a, rfl, hqp⟩
    simp [evalFrom_cons, hstep, ih]

private theorem exists_path_of_path_mapAlphabet {f : α → β} {M : NFA α σ}
    {s t : σ} {y : List β} (p : (M.mapAlphabet f).Path s t y) :
    ∃ x : List α, x.map f = y ∧ Nonempty (M.Path s t x) := by
  induction p with
  | nil s => exact ⟨[], rfl, ⟨Path.nil s⟩⟩
  | cons r s t b xs h q ih =>
    rw [mapAlphabet_step] at h
    rcases h with ⟨a, rfl, ha⟩
    obtain ⟨zs, hzs, ⟨q'⟩⟩ := ih
    exact ⟨a :: zs, by simp [hzs], ⟨Path.cons r s t a zs ha q'⟩⟩

/-- `M.mapAlphabet f` accepts `y` iff `y = x.map f` for some `x ∈ M.accepts`, when `f` is
injective. -/
theorem mem_accepts_mapAlphabet_iff {f : α → β} (hf : Function.Injective f) (M : NFA α σ)
    (y : List β) :
    y ∈ (M.mapAlphabet f).accepts ↔ ∃ x : List α, x.map f = y ∧ x ∈ M.accepts := by
  constructor
  · intro hy
    rw [accepts_iff_exists_path] at hy
    rcases hy with ⟨s, hs, t, ht, ⟨p⟩⟩
    obtain ⟨x, rfl, ⟨q⟩⟩ := exists_path_of_path_mapAlphabet p
    exact ⟨x, rfl, accepts_iff_exists_path.mpr ⟨s, hs, t, ht, ⟨q⟩⟩⟩
  · rintro ⟨x, rfl, hx⟩
    simpa [mem_accepts, evalFrom_mapAlphabet_map hf] using hx

private def pathMapAlphabet (f : α → β) {M : NFA α σ} {s t : σ} {x : List α} :
    M.Path s t x → (M.mapAlphabet f).Path s t (x.map f)
  | .nil s => Path.nil s
  | .cons r s t a xs h q =>
    Path.cons r s t (f a) (xs.map f) (by simpa [mapAlphabet_step] using ⟨a, rfl, h⟩)
      (pathMapAlphabet f q)

private theorem toList_pathMapAlphabet (f : α → β) {M : NFA α σ} {s t : σ} {x : List α}
    (p : M.Path s t x) :
    (pathMapAlphabet f p).toList = p.toList := by
  induction p with
  | nil _ =>
    dsimp only [pathMapAlphabet]
    rw [Path.toList_nil, Path.toList_nil]
  | cons _ _ _ _ _ _ _ ih =>
    dsimp only [pathMapAlphabet]
    rw [Path.toList_cons, Path.toList_cons, ih]

private def pathUnmapAlphabet (f : α → β) (hf : Function.Injective f) {M : NFA α σ} :
    ∀ {s t : σ} {x : List α}, (M.mapAlphabet f).Path s t (x.map f) → M.Path s t x
  | _, _, [], .nil s => Path.nil s
  | _, _, a :: xs, .cons r s t _ _ h q =>
    Path.cons r s t a xs
      (by
        rw [mapAlphabet_step] at h
        rcases h with ⟨a', ha', hr⟩
        exact hf ha' ▸ hr)
      (pathUnmapAlphabet f hf q)

private theorem toList_pathUnmapAlphabet (f : α → β) (hf : Function.Injective f) {M : NFA α σ}
    {s t : σ} {x : List α} (q : (M.mapAlphabet f).Path s t (x.map f)) :
    (pathUnmapAlphabet f hf q).toList = q.toList := by
  induction x generalizing s with
  | nil =>
    cases q
    dsimp only [pathUnmapAlphabet]
    rw [Path.toList_nil, Path.toList_nil]
  | cons a xs ih =>
    cases q with
    | cons r _ _ _ _ h q' =>
      rw [pathUnmapAlphabet, Path.toList_cons, Path.toList_cons, ih q']

/-- Accepting paths of `M` on `x` biject with accepting paths of `M.mapAlphabet f` on `x.map f`
when `f` is injective. -/
def AcceptingPath.mapAlphabetEquiv {f : α → β} (hf : Function.Injective f) (M : NFA α σ)
    (x : List α) :
    M.AcceptingPath x ≃ (M.mapAlphabet f).AcceptingPath (x.map f) where
  toFun p :=
    ⟨p.start, p.finish, p.start_mem, p.finish_mem, pathMapAlphabet f p.path⟩
  invFun q :=
    ⟨q.start, q.finish, q.start_mem, q.finish_mem, pathUnmapAlphabet f hf q.path⟩
  left_inv p := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, AcceptingPath.toList_def,
      toList_pathUnmapAlphabet f hf, toList_pathMapAlphabet f]
  right_inv q := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, AcceptingPath.toList_def,
      toList_pathMapAlphabet f, toList_pathUnmapAlphabet f hf]

@[simp, grind =]
theorem isSingleStart_mapAlphabet_iff (f : α → β) (M : NFA α σ) :
    (M.mapAlphabet f).IsSingleStart ↔ M.IsSingleStart := by
  simp only [isSingleStart_iff, mapAlphabet_start]

@[simp, grind =]
theorem isSingleStart_comapAlphabet_iff (f : α → β) (M : NFA β σ) :
    (M.comapAlphabet f).IsSingleStart ↔ M.IsSingleStart := by
  simp only [isSingleStart_iff, comapAlphabet_start]

/-- Exact acceptance of `x.map f` by `M.mapAlphabet f` is equivalent to exact acceptance of `x`
by `M` when `f` is injective. -/
theorem exactAccepts_mapAlphabet_iff {f : α → β} (hf : Function.Injective f) (M : NFA α σ)
    (x : List α) :
    (M.mapAlphabet f).ExactAccepts (x.map f) ↔ M.ExactAccepts x := by
  simp only [exactAccepts_iff, mem_accepts_mapAlphabet_iff hf]
  constructor
  · rintro ⟨⟨x', hx', hx'mem⟩, hall⟩
    have hx'eq : x' = x := List.map_injective_iff.mpr hf hx'
    subst hx'eq
    refine ⟨hx'mem, fun y hlen hy ↦ ?_⟩
    have hy' := hall (y.map f) (by simpa using hlen) ⟨y, rfl, hy⟩
    exact List.map_injective_iff.mpr hf hy'
  · rintro ⟨hx, hall⟩
    refine ⟨⟨x, rfl, hx⟩, fun y hlen ⟨z, hzf, hz⟩ ↦ ?_⟩
    subst hzf
    have hzlen : z.length = x.length := by simpa using hlen
    rw [hall z hzlen hz]

/-- Unique acceptance of `x.map f` by `M.mapAlphabet f` is equivalent to unique acceptance of `x`
by `M` when `f` is injective. -/
theorem uniqueAccepts_mapAlphabet_iff {f : α → β} (hf : Function.Injective f) (M : NFA α σ)
    (x : List α) :
    (M.mapAlphabet f).UniqueAccepts (x.map f) ↔ M.UniqueAccepts x := by
  simp only [uniqueAccepts_iff, exactAccepts_mapAlphabet_iff hf]
  constructor
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.mapAlphabetEquiv hf M x).injective.subsingleton⟩
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.mapAlphabetEquiv hf M x).symm.injective.subsingleton⟩

/-- Pullback along an injective alphabet map `f` preserves exact acceptance of `x.map f`. -/
theorem ExactAccepts.comapAlphabet {f : α → β} (hf : Function.Injective f) {M : NFA β σ}
    {x : List α} (h : M.ExactAccepts (x.map f)) :
    (M.comapAlphabet f).ExactAccepts x := by
  rw [exactAccepts_iff]
  refine ⟨by simpa using h.mem_accepts, fun y hlen hy ↦ ?_⟩
  rw [mem_accepts_comapAlphabet_iff] at hy
  exact List.map_injective_iff.mpr hf (h.eq_of_mem_accepts (by simpa using hlen) hy)

/-- Pullback along an injective alphabet map `f` preserves unique acceptance of `x.map f`. -/
theorem UniqueAccepts.comapAlphabet {f : α → β} (hf : Function.Injective f) {M : NFA β σ}
    {x : List α} (h : M.UniqueAccepts (x.map f)) :
    (M.comapAlphabet f).UniqueAccepts x := by
  rw [uniqueAccepts_iff]
  refine ⟨h.exactAccepts.comapAlphabet hf, ?_⟩
  have := h.subsingleton_acceptingPath
  exact (AcceptingPath.comapAlphabetEquiv f M x).injective.subsingleton

/-- Exact nondeterministic automatic complexity is invariant under injective alphabet maps. -/
theorem exactNondetComplexity_map_of_injective {f : α → β} (hf : Function.Injective f)
    (x : List α) :
    exactNondetComplexity (x.map f) = exactNondetComplexity x := by
  apply Nat.le_antisymm
  · obtain ⟨M, hstart, hex⟩ := exists_exactAccepts_exactNondetComplexity x
    exact (exactNondetComplexity_le_iff_fin (x.map f) _).mpr
      ⟨M.mapAlphabet f, (isSingleStart_mapAlphabet_iff f M).mpr hstart,
        (exactAccepts_mapAlphabet_iff hf M x).mpr hex⟩
  · obtain ⟨N, hstart, hex⟩ := exists_exactAccepts_exactNondetComplexity (x.map f)
    exact (exactNondetComplexity_le_iff_fin x _).mpr
      ⟨N.comapAlphabet f, (isSingleStart_comapAlphabet_iff f N).mpr hstart,
        hex.comapAlphabet hf⟩

/-- Unique nondeterministic automatic complexity is invariant under injective alphabet maps. -/
theorem uniqueNondetComplexity_map_of_injective {f : α → β} (hf : Function.Injective f)
    (x : List α) :
    uniqueNondetComplexity (x.map f) = uniqueNondetComplexity x := by
  apply Nat.le_antisymm
  · obtain ⟨M, hstart, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
    exact (uniqueNondetComplexity_le_iff_fin (x.map f) _).mpr
      ⟨M.mapAlphabet f, (isSingleStart_mapAlphabet_iff f M).mpr hstart,
        (uniqueAccepts_mapAlphabet_iff hf M x).mpr huq⟩
  · obtain ⟨N, hstart, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity (x.map f)
    exact (uniqueNondetComplexity_le_iff_fin x _).mpr
      ⟨N.comapAlphabet f, (isSingleStart_comapAlphabet_iff f N).mpr hstart,
        huq.comapAlphabet hf⟩

end AlphabetMapInvariance

section HydeKjosHanssenBound

variable {α : Type u}

/-- Unique nondeterministic automatic complexity of the empty word is `1`. -/
@[simp]
theorem uniqueNondetComplexity_nil : uniqueNondetComplexity ([] : List α) = 1 :=
  Nat.le_antisymm (by simpa using uniqueNondetComplexity_le_length_add_one ([] : List α))
    (uniqueNondetComplexity_pos ([] : List α))

/-- Exact nondeterministic automatic complexity of the empty word is `1`. -/
@[simp]
theorem exactNondetComplexity_nil : exactNondetComplexity ([] : List α) = 1 :=
  Nat.le_antisymm
    ((exactNondetComplexity_le_uniqueNondetComplexity ([] : List α)).trans_eq
      uniqueNondetComplexity_nil)
    (exactNondetComplexity_pos ([] : List α))

/-- Unique nondeterministic automatic complexity of a one-letter word is `1`. -/
@[simp]
theorem uniqueNondetComplexity_singleton (a : α) : uniqueNondetComplexity [a] = 1 := by
  apply Nat.le_antisymm _ (uniqueNondetComplexity_pos [a])
  let M : NFA α (Fin 1) := inducedBySeq [a] (fun _ ↦ 0)
  refine (uniqueNondetComplexity_le_iff_fin [a] 1).mpr
    ⟨M, inducedBySeq_isSingleStart [a] _, ?_⟩
  rw [uniqueAccepts_iff, exactAccepts_iff]
  refine ⟨⟨mem_accepts_inducedBySeq [a] _, fun y hlen hy ↦ ?_⟩, ⟨fun p₁ p₂ ↦ ?_⟩⟩
  · rw [mem_accepts_iff_nonempty_acceptingPath] at hy
    rcases hy with ⟨py⟩
    have hstep := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨0, by simp [hlen]⟩
    dsimp only [M] at hstep
    rw [inducedBySeq_step] at hstep
    rcases hstep with ⟨i, _, ha, _⟩
    have hi : i = 0 := Fin.ext (by
      have hlt := i.isLt
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlt
      exact Nat.lt_one_iff.mp hlt)
    subst hi
    match y, hlen with
    | [b], _ =>
      have hab : a = b := ha
      rw [hab]
  · apply AcceptingPath.toList_injective
    apply List.ext_getElem (by simp)
    intro i _ _
    exact Subsingleton.elim _ _

/-- Exact nondeterministic automatic complexity of a one-letter word is `1`. -/
@[simp]
theorem exactNondetComplexity_singleton (a : α) : exactNondetComplexity [a] = 1 :=
  Nat.le_antisymm
    ((exactNondetComplexity_le_uniqueNondetComplexity [a]).trans_eq
      (uniqueNondetComplexity_singleton a))
    (exactNondetComplexity_pos [a])

/-- Appends a single new final state `Fin.last k` reachable solely from `f` on letter `a`. -/
private def appendTerminalState {k : ℕ} (M : NFA α (Fin k)) (s₀ f : Fin k) (a : α) :
    NFA α (Fin (k + 1)) where
  step q b :=
    { q' | (∃ r r' : Fin k, Fin.castSucc r = q ∧ Fin.castSucc r' = q' ∧ r' ∈ M.step r b) ∨
      (q = Fin.castSucc f ∧ b = a ∧ q' = Fin.last k) }
  start := {Fin.castSucc s₀}
  accept := {Fin.last k}

private theorem appendTerminalState_last_step_empty {k : ℕ} (M : NFA α (Fin k))
    (s₀ f : Fin k) (a b : α) (q' : Fin (k + 1)) :
    q' ∉ (appendTerminalState M s₀ f a).step (Fin.last k) b := by
  intro h
  rcases h with ⟨r, _, hr, _, _⟩ | ⟨hf, _, _⟩
  · exact Fin.castSucc_ne_last r hr
  · exact Fin.castSucc_ne_last f hf.symm

private theorem appendTerminalState_accept {k : ℕ} (Mp : NFA α (Fin k))
    (x : List α) (seq : Fin (x.length + 1) → Fin k)
    (hstep_mp : ∀ i : Fin x.length, seq i.succ ∈ Mp.step (seq i.castSucc) x[i])
    (a : α) :
    x ++ [a] ∈ (appendTerminalState Mp (seq 0) (seq (Fin.last x.length)) a).accepts := by
  let s₀ := seq 0
  let f := seq (Fin.last x.length)
  let N := appendTerminalState Mp s₀ f a
  refine mem_accepts_iff_nonempty_acceptingPath.mpr ⟨Fin.castSucc s₀, Fin.last k, rfl, rfl, ?_⟩
  let q : Fin ((x ++ [a]).length + 1) → Fin (k + 1) := fun j ↦
    if j.val ≤ x.length then Fin.castSucc (seq ⟨min j.val x.length, by omega⟩) else Fin.last k
  have hq_le : ∀ (j : Fin ((x ++ [a]).length + 1)) (hj : j.val ≤ x.length),
      q j = Fin.castSucc (seq ⟨j.val, by omega⟩) := by
    intro j hj
    dsimp only [q]
    simp only [hj, ↓reduceIte]
    congr 2
    ext
    exact min_eq_left hj
  have hq_gt : ∀ j : Fin ((x ++ [a]).length + 1), ¬ j.val ≤ x.length →
      q j = Fin.last k := fun j hj ↦ by simp only [q, hj, ↓reduceIte]
  refine (Path.equivStateSeq (M := N) (Fin.castSucc s₀) (Fin.last k) (x ++ [a])).symm
    ⟨q, ?_, ?_, ?_⟩
  · simp [q, s₀]
  · have hnl : ¬ x.length + 1 ≤ x.length := by omega
    simp [q, hnl]
  · intro i
    by_cases hi : i.val < x.length
    · have hqi : q i.castSucc = Fin.castSucc (seq ⟨i.val, by omega⟩) := by
        rw [hq_le _ (by simp [hi.le])]; congr 2
      have hqi1 : q i.succ = Fin.castSucc (seq ⟨i.val + 1, by omega⟩) := by
        rw [hq_le _ (by simp [hi])]; congr 2
      have hx : (x ++ [a])[i] = x[i.val] := List.getElem_append_left hi
      rw [hqi, hqi1, hx]
      exact Or.inl ⟨seq ⟨i.val, by omega⟩, seq ⟨i.val + 1, by omega⟩, rfl, rfl,
        hstep_mp ⟨i.val, hi⟩⟩
    · have hieq : i.val = x.length := by
        have hlt : i.val < (x ++ [a]).length := i.isLt
        simp only [List.length_append, List.length_singleton] at hlt
        omega
      have hqi : q i.castSucc = Fin.castSucc f := by
        rw [hq_le _ (by simp [hieq])]; congr 2; ext; simp [hieq]
      have hqi1 : q i.succ = Fin.last k := hq_gt _ (by simp [hieq])
      have hx : (x ++ [a])[i] = a := by
        change (x ++ [a])[i.val] = a
        rw [List.getElem_append_right (by omega)]
        simp [hieq]
      rw [hqi, hqi1, hx]
      exact Or.inr ⟨rfl, rfl, rfl⟩

private theorem appendTerminalState_extractPrefix {k : ℕ} (x : List α)
    (seq : Fin (x.length + 1) → Fin k) (a : α) {y : List α}
    (py : (appendTerminalState (inducedBySeq x seq) (seq 0)
      (seq (Fin.last x.length)) a).AcceptingPath y)
    (hy : y.length = x.length + 1) :
    ∃ (py' : (inducedBySeq x seq).AcceptingPath y.dropLast) (b : α),
      y = y.dropLast ++ [b] ∧ b = a ∧
      py.toList = (py'.toList.map Fin.castSucc) ++ [Fin.last k] := by
  let s₀ := seq 0
  let f := seq (Fin.last x.length)
  let Mp := inducedBySeq x seq
  let N := appendTerminalState Mp s₀ f a
  have hydl : y.dropLast.length = x.length := by simp [hy]
  set q := (Path.equivStateSeq py.start py.finish y py.path).1
  have hq0 : q 0 = Fin.castSucc s₀ := by
    dsimp only [q]
    rw [Path.equivStateSeq_apply_zero]
    exact py.start_mem
  have hqlast : q (Fin.last y.length) = Fin.last k := by
    dsimp only [q]
    rw [Path.equivStateSeq_apply_last]
    exact py.finish_mem
  have hne_last : ∀ (t : ℕ) (ht : t < y.length), q ⟨t, by omega⟩ ≠ Fin.last k := by
    intro t ht hqt
    have hst := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨t, ht⟩
    change q ⟨t + 1, by omega⟩ ∈ N.step (q ⟨t, by omega⟩) y[t] at hst
    rw [hqt] at hst
    exact appendTerminalState_last_step_empty Mp s₀ f a y[t] _ hst
  -- Step 1: Isolate the terminal transition reading `a` into `Fin.last k`.
  have hlast_step :=
    (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨x.length, by omega⟩
  have hlast_eq : (⟨x.length, by omega⟩ : Fin y.length).succ = Fin.last y.length := by
    ext; simp [hy]
  have hcast_eq : (⟨x.length, by omega⟩ : Fin y.length).castSucc = ⟨x.length, by omega⟩ := rfl
  change q (⟨x.length, by omega⟩ : Fin y.length).succ ∈
    N.step (q (⟨x.length, by omega⟩ : Fin y.length).castSucc) y[x.length] at hlast_step
  rw [hlast_eq, hcast_eq, hqlast] at hlast_step
  rcases hlast_step with ⟨_, r', _, hr', _⟩ | ⟨hfq, hba, _⟩
  · exact absurd hr' (Fin.castSucc_ne_last r')
  -- Step 2: Project the first `x.length` transitions down to `Mp : NFA α (Fin k)`.
  have hlt_all : ∀ j : Fin (x.length + 1), (q ⟨j.val, by omega⟩).val < k := by
    intro j
    have hj_lt : j.val < x.length + 1 := j.isLt
    by_cases hj : j.val < x.length
    · have hne : q ⟨j.val, by omega⟩ ≠ Fin.last k := hne_last j.val (by omega)
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (q ⟨j.val, by omega⟩).isLt)
        (fun hval ↦ hne (Fin.ext hval))
    · have hjeq : j.val = x.length := by omega
      have hqeq : q ⟨j.val, by omega⟩ = Fin.castSucc f := by
        have : (⟨j.val, by omega⟩ : Fin (y.length + 1)) = ⟨x.length, by omega⟩ := by
          ext; exact hjeq
        rw [this, hfq]
      rw [hqeq]
      exact f.isLt
  let q' : Fin (y.dropLast.length + 1) → Fin k := fun j ↦
    ⟨(q ⟨j.val, by omega⟩).val, hlt_all ⟨j.val, by omega⟩⟩
  have hq'0 : q' 0 = s₀ := by
    ext
    simpa [q'] using congrArg (Fin.val : Fin (k + 1) → ℕ) hq0
  have hq'last : q' (Fin.last y.dropLast.length) = f := by
    have hq_eq : q ⟨y.dropLast.length, by omega⟩ = Fin.castSucc f := by
      have : (⟨y.dropLast.length, by omega⟩ : Fin (y.length + 1)) = ⟨x.length, by omega⟩ := by
        ext; exact hydl
      rw [this, hfq]
    ext
    exact congrArg (Fin.val : Fin (k + 1) → ℕ) hq_eq
  have hq'step : ∀ i : Fin y.dropLast.length,
      q' i.succ ∈ Mp.step (q' i.castSucc) y.dropLast[i] := by
    intro i
    have hi_lt : i.val < x.length := hydl ▸ i.isLt
    have hst := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨i.val, by omega⟩
    rcases hst with ⟨r, r', hr, hr', hrr'⟩ | ⟨_, _, hlastk⟩
    · have hrc : q' i.castSucc = r := Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) hr.symm)
      have hrc' : q' i.succ = r' := Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) hr'.symm)
      have hyget : y.dropLast[i] = y[i.val] := by simp [List.getElem_dropLast]
      rw [hrc, hrc', hyget]
      exact hrr'
    · exact absurd hlastk (hne_last (i.val + 1) (by omega))
  let p' : Mp.Path s₀ f y.dropLast :=
    (Path.equivStateSeq s₀ f y.dropLast).symm ⟨q', hq'0, hq'last, hq'step⟩
  let py' : Mp.AcceptingPath y.dropLast := ⟨s₀, f, (by simp [Mp, s₀]), (by simp [Mp, f]), p'⟩
  -- Step 3: Reassemble `y` and `py.toList` from `py'` and the terminal step.
  refine ⟨py', y[x.length]'(by omega), ?_, hba, ?_⟩
  · refine List.ext_getElem (by simp [hy]) fun i hi1 hi2 ↦ ?_
    by_cases hi : i < x.length
    · simp [List.getElem_append_left, hydl, hi, List.getElem_dropLast]
    · have hieq : i = x.length := by omega
      subst hieq
      simp [List.getElem_append_right, hydl]
  · have hpy_list : py.toList = List.ofFn q := by
      rw [AcceptingPath.toList_def]
      exact Path.toList_eq_ofFn_equivStateSeq py.path
    have hpy'_list : py'.toList = List.ofFn q' := by
      rw [AcceptingPath.toList_def]
      exact Path.equivStateSeq_symm_toList _
    rw [hpy_list, hpy'_list]
    refine List.ext_getElem (by simp [hy, hydl]) fun i hi1 hi2 ↦ ?_
    rw [List.length_ofFn] at hi1
    by_cases hi : i ≤ x.length
    · have hlt' : i < (List.map Fin.castSucc (List.ofFn q')).length := by
        simp [hydl]; omega
      rw [List.getElem_append_left hlt']
      simp only [List.getElem_map, List.getElem_ofFn]
      ext
      simp [q']
    · have hieq : i = y.length := by omega
      subst hieq
      have hlen_m : (List.map Fin.castSucc (List.ofFn q')).length = x.length + 1 := by
        simp [hydl]
      have hge : (List.map Fin.castSucc (List.ofFn q')).length ≤ y.length := by omega
      rw [List.getElem_append_right hge, List.getElem_ofFn]
      have hieq2 : y.length - (List.map Fin.castSucc (List.ofFn q')).length = 0 := by omega
      simp only [hieq2, List.getElem_singleton]
      rw [← hqlast]
      congr 1

/-- Appending one letter increases unique nondeterministic automatic complexity by at most `1`. -/
theorem uniqueNondetComplexity_append_singleton_le (x : List α) (a : α) :
    uniqueNondetComplexity (x ++ [a]) ≤ uniqueNondetComplexity x + 1 := by
  -- Step 1: Prune a minimal uniquely accepting NFA for `x` and append a sink state `Fin.last k`.
  obtain ⟨M, _, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
  obtain ⟨ap⟩ := mem_accepts_iff_nonempty_acceptingPath.mp huq.exactAccepts.mem_accepts
  let seq := (Path.equivStateSeq ap.start ap.finish x ap.path).1
  let Mp := inducedBySeq x seq
  have hMp : Mp.UniqueAccepts x := inducedBySeq_uniqueAccepts huq ap
  let k := uniqueNondetComplexity x
  let s₀ := seq 0
  let f := seq (Fin.last x.length)
  let N := appendTerminalState Mp s₀ f a
  have hstep_mp : ∀ i : Fin x.length, seq i.succ ∈ Mp.step (seq i.castSucc) x[i] := fun i ↦ by
    simp only [Mp, inducedBySeq_step, Set.mem_ofPred_eq]
    exact ⟨i, rfl, rfl, rfl⟩
  have hN_acc : x ++ [a] ∈ N.accepts := appendTerminalState_accept Mp x seq hstep_mp a
  -- Step 2: Verify exact acceptance and unique accepting path in `N` by prefix extraction.
  refine (uniqueNondetComplexity_le_iff_fin (x ++ [a]) (k + 1)).mpr
    ⟨N, (isSingleStart_iff N).mpr ⟨Fin.castSucc s₀, rfl⟩, ?_⟩
  rw [uniqueAccepts_iff, exactAccepts_iff]
  refine ⟨⟨hN_acc, fun y hlen hy ↦ ?_⟩, ⟨fun p₁ p₂ ↦ ?_⟩⟩
  · obtain ⟨py⟩ := mem_accepts_iff_nonempty_acceptingPath.mp hy
    have hlen' : y.length = x.length + 1 := by simpa using hlen
    obtain ⟨py', _, hyb, rfl, _⟩ := appendTerminalState_extractPrefix x seq a py hlen'
    have hydl : y.dropLast.length = x.length := by simp [hlen']
    have hyx : y.dropLast = x :=
      hMp.exactAccepts.eq_of_mem_accepts hydl (mem_accepts_iff_nonempty_acceptingPath.mpr ⟨py'⟩)
    rw [hyb, hyx]
  · obtain ⟨p₁', _, _, _, h1⟩ := appendTerminalState_extractPrefix x seq a p₁ (by simp)
    obtain ⟨p₂', _, _, _, h2⟩ := appendTerminalState_extractPrefix x seq a p₂ (by simp)
    have hlen_eq : (x ++ [a]).dropLast = x := by simp
    let castWord : ∀ {w₁ w₂ : List α}, w₁ = w₂ → ∀ {s t : Fin k},
        Mp.Path s t w₁ → Mp.Path s t w₂ := fun {_ _} h {_ _} p ↦ h ▸ p
    have castWord_toList : ∀ {w₁ w₂ : List α} (h : w₁ = w₂) {s t : Fin k} (p : Mp.Path s t w₁),
        (castWord h p).toList = p.toList := fun {_ _} h {_ _} p ↦ by subst h; rfl
    have hs12 : p₁'.toList = p₂'.toList := by
      let q₁ : Mp.AcceptingPath x :=
        ⟨p₁'.start, p₁'.finish, p₁'.start_mem, p₁'.finish_mem, castWord hlen_eq p₁'.path⟩
      let q₂ : Mp.AcceptingPath x :=
        ⟨p₂'.start, p₂'.finish, p₂'.start_mem, p₂'.finish_mem, castWord hlen_eq p₂'.path⟩
      have hq : q₁ = q₂ := hMp.subsingleton_acceptingPath.elim q₁ q₂
      have hql := congrArg AcceptingPath.toList hq
      simpa [AcceptingPath.toList_def, q₁, q₂, castWord_toList] using hql
    apply AcceptingPath.toList_injective
    change p₁.toList = p₂.toList
    rw [h1, h2, hs12]

/-- Folding state sequence for odd-length words `x.length = 2 * m + 1` on `m + 1` states. -/
private def oddFoldSeq (n : ℕ) : Fin (n + 1) → Fin (n / 2 + 1) :=
  fun i ↦ if h : i.val ≤ n / 2 then ⟨i.val, by omega⟩ else ⟨n - i.val, by omega⟩

private theorem oddFoldSeq_val (n : ℕ) (i : Fin (n + 1)) :
    (oddFoldSeq n i).val = if i.val ≤ n / 2 then i.val else n - i.val := by
  dsimp only [oddFoldSeq]
  split_ifs <;> rfl

private theorem oddFoldSeq_step_rel (x : List α) {y : List α}
    (py : (inducedBySeq x (oddFoldSeq x.length)).AcceptingPath y) (t : Fin y.length) :
    let q := (Path.equivStateSeq py.start py.finish y py.path).1
    ∃ i : Fin x.length,
      oddFoldSeq x.length i.castSucc = q t.castSucc ∧
        x[i] = y[t] ∧ oddFoldSeq x.length i.succ = q t.succ := by
  have hst := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 t
  rwa [inducedBySeq_step] at hst

private theorem oddFoldSeq_acceptingPath_eq (x : List α) (hodd : x.length % 2 = 1)
    {y : List α} (hy : y.length = x.length)
    (py : (inducedBySeq x (oddFoldSeq x.length)).AcceptingPath y) :
    ∀ (k : ℕ) (hk : k ≤ x.length),
      ((Path.equivStateSeq py.start py.finish y py.path).1 ⟨k, by omega⟩).val =
        (oddFoldSeq x.length ⟨k, by omega⟩).val := by
  set n := x.length
  set m := n / 2
  let p := oddFoldSeq n
  have hp0 : (p 0).val = 0 := by simp [p, oddFoldSeq_val]
  have hpLast : (p (Fin.last n)).val = 0 := by
    rw [oddFoldSeq_val]
    have hgt : ¬ n ≤ n / 2 := by omega
    simp [hgt]
  set q := (Path.equivStateSeq py.start py.finish y py.path).1
  let qv : ℕ → ℕ := fun k ↦ if hk : k ≤ n then (q ⟨k, by omega⟩).val else 0
  have hqv_eq : ∀ (k : ℕ) (hk : k ≤ n), qv k = (q ⟨k, by omega⟩).val :=
    fun k hk ↦ by simp [qv, hk]
  have hqv0 : qv 0 = 0 := by
    have hst : py.start = p 0 := by
      have hm := py.start_mem
      rwa [inducedBySeq_start] at hm
    have h0 : q 0 = py.start := Path.equivStateSeq_apply_zero _
    rw [hqv_eq 0 (Nat.zero_le n)]
    change (q 0).val = 0
    rw [h0, hst, hp0]
  have hqvLast : qv n = 0 := by
    have hfn : py.finish = p (Fin.last n) := by
      have hm := py.finish_mem
      rwa [inducedBySeq_accept] at hm
    have hl : q (Fin.last y.length) = py.finish := Path.equivStateSeq_apply_last _
    rw [hqv_eq n (le_refl n)]
    have hfin : (⟨n, by omega⟩ : Fin (y.length + 1)) = Fin.last y.length := by ext; simp [hy]
    rw [hfin, hl, hfn, hpLast]
  -- Step 1: Establish 1-Lipschitz bounds and forward/backward envelope constraints on `qv`.
  have hdiff : ∀ t : ℕ, t < n → qv (t + 1) ≤ qv t + 1 ∧ qv t ≤ qv (t + 1) + 1 := by
    intro t ht
    rw [hqv_eq t ht.le, hqv_eq (t + 1) ht]
    obtain ⟨i, hi1, _, hi2⟩ := oddFoldSeq_step_rel x py ⟨t, by omega⟩
    have h1 : (q ⟨t, by omega⟩).val = (p i.castSucc).val := congrArg Fin.val hi1.symm
    have h2 : (q ⟨t + 1, by omega⟩).val = (p i.succ).val := congrArg Fin.val hi2.symm
    rw [h1, h2, oddFoldSeq_val, oddFoldSeq_val]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hle_fwd : ∀ k : ℕ, k ≤ n → qv k ≤ k := by
    intro k hk
    induction k with
    | zero => simpa using hqv0.le
    | succ k ih =>
      have hstep := (hdiff k (by omega)).1
      have := ih (by omega)
      omega
  have hle_bwd : ∀ k : ℕ, k ≤ n → qv (n - k) ≤ k := by
    intro k hk
    induction k with
    | zero => simp [hqvLast]
    | succ k ih =>
      have hstep := (hdiff (n - (k + 1)) (by omega)).2
      have hrew : n - (k + 1) + 1 = n - k := by omega
      rw [hrew] at hstep
      have := ih (by omega)
      omega
  -- Step 2: Parity forces at least one `m → m` self-loop at `t₀ = m`.
  have hmid : ∃ t₀ : ℕ, t₀ < n ∧ qv t₀ = m ∧ qv (t₀ + 1) = m := by
    by_contra hno
    push Not at hno
    have hpar : ∀ k : ℕ, k ≤ n → qv k % 2 = k % 2 := by
      intro k hk
      induction k with
      | zero => simp [hqv0]
      | succ k ih =>
        have hstep_par : qv (k + 1) % 2 ≠ qv k % 2 := by
          rw [hqv_eq k (by omega), hqv_eq (k + 1) hk]
          obtain ⟨i, hi1, _, hi2⟩ := oddFoldSeq_step_rel x py ⟨k, by omega⟩
          have h1 : (q ⟨k, by omega⟩).val = (p i.castSucc).val := congrArg Fin.val hi1.symm
          have h2 : (q ⟨k + 1, by omega⟩).val = (p i.succ).val := congrArg Fin.val hi2.symm
          have hneq : qv k ≠ m ∨ qv (k + 1) ≠ m := by
            by_cases hqm : qv k = m
            · exact Or.inr (hno k (by omega) hqm)
            · exact Or.inl hqm
          rw [hqv_eq k (by omega), hqv_eq (k + 1) hk] at hneq
          rw [h1, h2, oddFoldSeq_val, oddFoldSeq_val] at hneq ⊢
          simp only [Fin.val_castSucc, Fin.val_succ] at hneq ⊢
          rcases hneq with hqm | hqm <;> split_ifs at hqm ⊢ <;> omega
        have hih := ih (by omega)
        omega
    have hlast_par := hpar n (le_refl n)
    rw [hqvLast] at hlast_par
    omega
  rcases hmid with ⟨t₀, ht₀_lt, ht₀_val, ht₀1_val⟩
  have ht₀_ge : m ≤ t₀ := by have := hle_fwd t₀ ht₀_lt.le; omega
  have ht₀_le : t₀ ≤ m := by
    have := hle_bwd (n - (t₀ + 1)) (by omega)
    have hrew : n - (n - (t₀ + 1)) = t₀ + 1 := by omega
    rw [hrew, ht₀1_val] at this
    omega
  have ht₀_eq : t₀ = m := by omega
  subst ht₀_eq
  -- Step 3: Squeeze `qv` from `t₀ = m` outward to match `oddFoldSeq n` everywhere.
  have hge_left : ∀ d : ℕ, d ≤ m → m - d ≤ qv (m - d) := by
    intro d hd
    induction d with
    | zero => simpa using ht₀_val.ge
    | succ d ih =>
      have hstep := (hdiff (m - (d + 1)) (by omega)).1
      have hrew : m - (d + 1) + 1 = m - d := by omega
      rw [hrew] at hstep
      have := ih (by omega)
      omega
  have hge_right : ∀ d : ℕ, m + 1 + d ≤ n → n - (m + 1 + d) ≤ qv (m + 1 + d) := by
    intro d hd
    induction d with
    | zero =>
      have hrew : n - (m + 1 + 0) = m := by omega
      rw [hrew]
      simpa using ht₀1_val.ge
    | succ d ih =>
      have hstep := (hdiff (m + 1 + d) (by omega)).2
      have hrew : m + 1 + d + 1 = m + 1 + (d + 1) := rfl
      rw [hrew] at hstep
      have := ih (by omega)
      omega
  intro k hk
  rw [← hqv_eq k hk, oddFoldSeq_val]
  dsimp only [n]
  split_ifs with hkm
  · have hup := hle_fwd k hk
    have hdn := hge_left (m - k) (by omega)
    have hmk : m - (m - k) = k := by omega
    rw [hmk] at hdn
    omega
  · have hdn1 := hle_bwd (n - k) (by omega)
    have hnk : n - (n - k) = k := by omega
    rw [hnk] at hdn1
    have hge1 := hge_right (k - (m + 1)) (by omega)
    have hmk1 : m + 1 + (k - (m + 1)) = k := by omega
    rw [hmk1] at hge1
    omega

private theorem uniqueNondetComplexity_le_half_length_add_one_odd (x : List α)
    (hodd : x.length % 2 = 1) :
    uniqueNondetComplexity x ≤ x.length / 2 + 1 := by
  set n := x.length
  set m := n / 2
  let p := oddFoldSeq n
  let M : NFA α (Fin (m + 1)) := inducedBySeq x p
  refine (uniqueNondetComplexity_le_iff_fin x (m + 1)).mpr ⟨M, inducedBySeq_isSingleStart x p, ?_⟩
  rw [uniqueAccepts_iff, exactAccepts_iff]
  refine ⟨⟨mem_accepts_inducedBySeq x p, fun y hlen hy ↦ ?_⟩, ⟨fun p₁ p₂ ↦ ?_⟩⟩
  · -- Step 1: Every accepted word of length `n` traverses the unique folding sequence `p`.
    rw [mem_accepts_iff_nonempty_acceptingPath] at hy
    rcases hy with ⟨py⟩
    refine List.ext_getElem hlen fun t ht1 ht2 ↦ ?_
    obtain ⟨i, hi1, hchar, hi2⟩ := oddFoldSeq_step_rel x py ⟨t, ht1⟩
    have hqt := oddFoldSeq_acceptingPath_eq x hodd hlen py t (by omega)
    have hqt1 := oddFoldSeq_acceptingPath_eq x hodd hlen py (t + 1) (by omega)
    have h1 : (p i.castSucc).val = (p ⟨t, by omega⟩).val := (congrArg Fin.val hi1).trans hqt
    have h2 : (p i.succ).val = (p ⟨t + 1, by omega⟩).val := (congrArg Fin.val hi2).trans hqt1
    rw [oddFoldSeq_val, oddFoldSeq_val] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    have hieq : i.val = t := by split_ifs at h1 h2 <;> omega
    have hfi : i = ⟨t, ht2⟩ := Fin.ext hieq
    subst hfi
    simpa using hchar.symm
  · -- Step 2: Every accepting path for `x` visits `List.ofFn p`, yielding uniqueness.
    apply AcceptingPath.toList_injective
    have hto : ∀ r : M.AcceptingPath x, r.toList = List.ofFn p := by
      intro r
      have hlist : r.toList = List.ofFn (Path.equivStateSeq r.start r.finish x r.path).1 := by
        rw [AcceptingPath.toList_def]
        exact Path.toList_eq_ofFn_equivStateSeq r.path
      rw [hlist]
      refine congrArg List.ofFn (funext fun k ↦ Fin.ext ?_)
      exact oddFoldSeq_acceptingPath_eq x hodd rfl r k.val (by omega)
    change p₁.toList = p₂.toList
    rw [hto p₁, hto p₂]

/-- **Hyde--Kjos-Hanssen Upper Bound**: for any alphabet `α` and word `x : List α`,
`uniqueNondetComplexity x ≤ x.length / 2 + 1`. -/
theorem uniqueNondetComplexity_le_half_length_add_one (x : List α) :
    uniqueNondetComplexity x ≤ x.length / 2 + 1 := by
  by_cases hodd : x.length % 2 = 1
  · exact uniqueNondetComplexity_le_half_length_add_one_odd x hodd
  · match x with
    | [] => simp
    | hd :: tl =>
      have hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
      have hsplit : (hd :: tl).dropLast ++ [(hd :: tl).getLast hne] = hd :: tl :=
        List.dropLast_append_getLast hne
      have hdl_len : (hd :: tl).dropLast.length = tl.length := by simp
      simp only [List.length_cons] at hodd
      have hodd_dl : (hd :: tl).dropLast.length % 2 = 1 := by omega
      have hdl := uniqueNondetComplexity_le_half_length_add_one_odd (hd :: tl).dropLast hodd_dl
      have hstep :=
        uniqueNondetComplexity_append_singleton_le (hd :: tl).dropLast ((hd :: tl).getLast hne)
      rw [hsplit] at hstep
      have hdiv : (hd :: tl).dropLast.length / 2 + 1 + 1 = (hd :: tl).length / 2 + 1 := by
        simp only [hdl_len, List.length_cons]
        omega
      omega

end HydeKjosHanssenBound

end NFA

end
