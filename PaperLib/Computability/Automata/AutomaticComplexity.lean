module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Nondeterministic Automatic Complexity of Finite Words

This module develops the foundational definitions and structural reductions for exact and unique
nondeterministic automatic complexity of finite words on top of Mathlib's `NFA α σ`:

1. **Single-start NFAs and accepting paths**: `NFA.IsSingleStart`, `NFA.AcceptingPath`,
   state-sequence bijections (`NFA.Path.equivStateSeq`), and finiteness over finite state spaces
   (`NFA.Path.finite`, `NFA.AcceptingPath.finite`).
2. **State reindexing and extension**: `NFA.mapStates` and `NFA.extendStates`.
3. **Exact and unique acceptance**: `NFA.ExactAccepts` (accepting `x` and rejecting all distinct
   words of length `x.length`) and `NFA.UniqueAccepts` (exact acceptance with a unique accepting
   path).
4. **Path pruning and singleton final state reduction**: `NFA.inducedBySeq`,
   `NFA.inducedBySeq_exactAccepts`, `NFA.inducedBySeq_uniqueAccepts`, and
   `NFA.exists_singleton_accept_exactAccepts`.
5. **Automatic complexity measures**: `NFA.exactNondetComplexity` (`A_Ne`) and
   `NFA.uniqueNondetComplexity` (`A_N`), positivity, characterization over arbitrary finite state
   spaces, `A_Ne(x) ≤ A_N(x)`, and `A_N(x) ≤ x.length + 1`.

## Main declarations

* `NFA.IsSingleStart`, `NFA.AcceptingPath`, `NFA.Path.toList`, `NFA.Path.equivStateSeq`:
  single-start NFAs, concrete accepting paths, and state-sequence equivalences.
* `NFA.mapStates`, `NFA.extendStates`: state-space reindexing and padding operations.
* `NFA.ExactAccepts`, `NFA.UniqueAccepts`: exact and unique word acceptance by an `NFA`.
* `NFA.inducedBySeq`, `NFA.inducedBySeq_exactAccepts`, `NFA.inducedBySeq_uniqueAccepts`,
  `NFA.exists_singleton_accept_exactAccepts`: pruning along an accepting path and singleton final
  state reduction.
* `NFA.exactNondetComplexity`, `NFA.uniqueNondetComplexity`,
  `NFA.exactNondetComplexity_le_uniqueNondetComplexity`,
  `NFA.uniqueNondetComplexity_le_length_add_one`: exact and unique nondeterministic automatic
  complexity and basic bounds.
-/

public section

universe u v v'

namespace NFA

section SingleStartAndPaths

variable {α : Type u} {σ : Type v} (M : NFA α σ)

/-- An `NFA` has a single initial state if its start set is a singleton `{q₀}`. -/
def IsSingleStart : Prop :=
  ∃ q₀ : σ, M.start = {q₀}

/-- Definitional unfolding of `NFA.IsSingleStart`. -/
theorem isSingleStart_def : M.IsSingleStart = (∃ q₀ : σ, M.start = {q₀}) := by
  rfl

/-- `M.IsSingleStart` iff `M.start = {q₀}` for some state `q₀`. -/
@[grind =]
theorem isSingleStart_iff : M.IsSingleStart ↔ ∃ q₀ : σ, M.start = {q₀} := by
  rfl

/-- A single-start `NFA` has a nonempty state space. -/
theorem IsSingleStart.nonempty {M : NFA α σ} (hM : M.IsSingleStart) : Nonempty σ := by
  rcases hM with ⟨q₀, _⟩
  exact ⟨q₀⟩

/-- A single-start `NFA` on a finite state space has strictly positive state count. -/
theorem IsSingleStart.card_pos [Fintype σ] {M : NFA α σ} (hM : M.IsSingleStart) :
    0 < Fintype.card σ := by
  have := hM.nonempty
  exact Fintype.card_pos

/-- Concrete accepting path in `M` reading `x` from a start state to an accepting state. -/
structure AcceptingPath (x : List α) : Type (max u v) where
  /-- Initial state of the path. -/
  start : σ
  /-- Final state of the path. -/
  finish : σ
  /-- Witness that `start` is an initial state of `M`. -/
  start_mem : start ∈ M.start
  /-- Witness that `finish` is an accepting state of `M`. -/
  finish_mem : finish ∈ M.accept
  /-- Underlying `M.Path` from `start` to `finish` reading `x`. -/
  path : M.Path start finish x

variable {M}

/-- Extensionality for `NFA.AcceptingPath` when endpoints and paths agree. -/
theorem AcceptingPath.ext_iff {x : List α} (p₁ p₂ : M.AcceptingPath x) :
    p₁ = p₂ ↔ ∃ (hs : p₁.start = p₂.start) (hf : p₁.finish = p₂.finish),
      hs ▸ hf ▸ p₁.path = p₂.path := by
  cases p₁
  cases p₂
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hs, hf, hp⟩
    dsimp only at hs hf hp
    subst hs hf hp
    rfl

/-- Extracts the list of visited states (of length `x.length + 1`) from an `NFA.Path`. -/
def Path.toList : ∀ {s t : σ} {x : List α}, M.Path s t x → List σ
  | s, _, [], .nil _ => [s]
  | _, _, _ :: _, .cons _ s _ _ _ _ p => s :: p.toList

@[simp, grind =]
theorem Path.toList_nil (s : σ) : (Path.nil s : M.Path s s []).toList = [s] := by
  rfl

@[simp, grind =]
theorem Path.toList_cons (t s u : σ) (a : α) (x : List α) (h : t ∈ M.step s a)
    (p : M.Path t u x) :
    (Path.cons t s u a x h p).toList = s :: p.toList := by
  rfl

@[simp, grind =]
theorem Path.toList_length {s t : σ} {x : List α} (p : M.Path s t x) :
    p.toList.length = x.length + 1 := by
  induction p with
  | nil s => rfl
  | cons _ _ _ _ _ _ _ ih => simp [ih]

@[simp]
theorem Path.toList_head? {s t : σ} {x : List α} (p : M.Path s t x) :
    p.toList.head? = some s := by
  cases p <;> rfl

@[simp]
theorem Path.toList_getLast? {s t : σ} {x : List α} (p : M.Path s t x) :
    p.toList.getLast? = some t := by
  induction p with
  | nil s => rfl
  | cons t s u a x h p ih =>
    have hne : p.toList ≠ [] := List.ne_nil_of_length_pos (by simp)
    rw [Path.toList_cons, List.getLast?_cons_of_ne_nil hne]
    exact ih

/-- `NFA.Path.toList` uniquely determines a path once its endpoints and word are fixed. -/
theorem Path.toList_injective {s t : σ} {x : List α} :
    Function.Injective (fun p : M.Path s t x ↦ p.toList) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil _ =>
    cases p₂
    rfl
  | cons t₁ s₁ u₁ a x₁ h₁ q₁ ih =>
    cases p₂ with
    | cons t₂ _ _ _ _ h₂ q₂ =>
      simp only [Path.toList_cons, List.cons.injEq, true_and] at h
      have hhead : q₁.toList.head? = q₂.toList.head? := congrArg List.head? h
      simp only [Path.toList_head?, Option.some.injEq] at hhead
      subst hhead
      congr 1
      exact ih h

private theorem finite_list_length [Finite σ] (n : ℕ) :
    Finite { l : List σ // l.length = n } :=
  Finite.of_equiv (Fin n → σ)
    { toFun := fun f ↦ ⟨List.ofFn f, List.length_ofFn⟩
      invFun := fun l i ↦ l.1[i]'(l.2.symm ▸ i.isLt)
      left_inv := fun f ↦ funext fun i ↦ List.getElem_ofFn ..
      right_inv := fun l ↦ Subtype.ext
        (List.ext_getElem (by simp [l.2]) fun i hi1 hi2 ↦ by
          simp only [List.getElem_ofFn]
          rfl) }

/-- `NFA.Path s t x` is finite whenever `σ` is finite. -/
theorem Path.finite [Finite σ] (s t : σ) (x : List α) : Finite (M.Path s t x) := by
  have : Finite { l : List σ // l.length = x.length + 1 } := finite_list_length (x.length + 1)
  exact Finite.of_injective
    (fun p : M.Path s t x ↦
      (⟨p.toList, p.toList_length⟩ : { l : List σ // l.length = x.length + 1 }))
    (fun p₁ p₂ h ↦ Path.toList_injective (congrArg Subtype.val h))

/-- List of visited states of an `AcceptingPath`. -/
def AcceptingPath.toList {x : List α} (p : M.AcceptingPath x) : List σ :=
  p.path.toList

/-- Definitional unfolding of `AcceptingPath.toList`. -/
theorem AcceptingPath.toList_def {x : List α} (p : M.AcceptingPath x) :
    p.toList = p.path.toList := by
  rfl

@[simp, grind =]
theorem AcceptingPath.toList_length {x : List α} (p : M.AcceptingPath x) :
    p.toList.length = x.length + 1 :=
  p.path.toList_length

@[simp]
theorem AcceptingPath.toList_head? {x : List α} (p : M.AcceptingPath x) :
    p.toList.head? = some p.start :=
  p.path.toList_head?

@[simp]
theorem AcceptingPath.toList_getLast? {x : List α} (p : M.AcceptingPath x) :
    p.toList.getLast? = some p.finish :=
  p.path.toList_getLast?

/-- `NFA.AcceptingPath.toList` is injective. -/
theorem AcceptingPath.toList_injective {x : List α} :
    Function.Injective (fun p : M.AcceptingPath x ↦ p.toList) := by
  intro p₁ p₂ h
  have hs : p₁.start = p₂.start := by
    have := congrArg List.head? h
    simpa [AcceptingPath.toList_def] using this
  have hf : p₁.finish = p₂.finish := by
    have := congrArg List.getLast? h
    simpa [AcceptingPath.toList_def] using this
  cases p₁ with
  | mk s₁ t₁ hs₁ hf₁ q₁ =>
    cases p₂ with
    | mk s₂ t₂ hs₂ hf₂ q₂ =>
      dsimp only at hs hf
      subst hs hf
      congr 1
      exact Path.toList_injective h

/-- `NFA.AcceptingPath M x` is finite whenever `σ` is finite. -/
theorem AcceptingPath.finite [Finite σ] (x : List α) : Finite (M.AcceptingPath x) := by
  have : Finite { l : List σ // l.length = x.length + 1 } := finite_list_length (x.length + 1)
  exact Finite.of_injective
    (fun p : M.AcceptingPath x ↦
      (⟨p.toList, p.toList_length⟩ : { l : List σ // l.length = x.length + 1 }))
    (fun p₁ p₂ h ↦ AcceptingPath.toList_injective (congrArg Subtype.val h))

/-- `x ∈ M.accepts` iff there exists an `NFA.AcceptingPath` for `x` in `M`. -/
theorem mem_accepts_iff_nonempty_acceptingPath {x : List α} :
    x ∈ M.accepts ↔ Nonempty (M.AcceptingPath x) := by
  rw [accepts_iff_exists_path]
  constructor
  · rintro ⟨s, hs, t, ht, ⟨p⟩⟩
    exact ⟨⟨s, t, hs, ht, p⟩⟩
  · rintro ⟨⟨s, t, hs, ht, p⟩⟩
    exact ⟨s, hs, t, ht, ⟨p⟩⟩

private def pathOfStateSeq :
    ∀ {x : List α} {s t : σ} (p : Fin (x.length + 1) → σ),
      p 0 = s → p (Fin.last x.length) = t →
      (∀ i : Fin x.length, p i.succ ∈ M.step (p i.castSucc) x[i]) →
      M.Path s t x
  | [], _, _, p, h0, hlast, _ =>
    have hst : p 0 = p (Fin.last [].length) := rfl
    (h0.symm.trans (hst.trans hlast)) ▸ Path.nil _
  | a :: xs, s, t, p, h0, hlast, hstep =>
    let p' : Fin (xs.length + 1) → σ := fun j ↦ p j.succ
    have h0' : p' 0 = p (Fin.succ 0) := rfl
    have hlast' : p' (Fin.last xs.length) = t := by simpa [p'] using hlast
    have hstep0 : p (Fin.succ 0) ∈ M.step s a := by
      have := hstep 0
      simpa [h0] using this
    have hstep' : ∀ i : Fin xs.length, p' i.succ ∈ M.step (p' i.castSucc) xs[i] := by
      intro i
      simpa [p'] using hstep i.succ
    Path.cons (p (Fin.succ 0)) s t a xs hstep0 (pathOfStateSeq p' h0' hlast' hstep')

private def stateSeqOfPath {s t : σ} {x : List α} (p : M.Path s t x) :
    Fin (x.length + 1) → σ :=
  fun i ↦ p.toList[i.val]'(p.toList_length.symm ▸ i.isLt)

private theorem stateSeqOfPath_zero {s t : σ} {x : List α} (p : M.Path s t x) :
    stateSeqOfPath p 0 = s := by
  cases p <;> rfl

private theorem stateSeqOfPath_last {s t : σ} {x : List α} (p : M.Path s t x) :
    stateSeqOfPath p (Fin.last x.length) = t := by
  induction p with
  | nil s => rfl
  | cons _ s u a xs h p ih =>
    simpa [stateSeqOfPath] using ih

private theorem stateSeqOfPath_step {s t : σ} {x : List α} (p : M.Path s t x)
    (i : Fin x.length) :
    stateSeqOfPath p i.succ ∈ M.step (stateSeqOfPath p i.castSucc) x[i] := by
  induction p with
  | nil s => exact Fin.elim0 i
  | cons r s u a xs h p ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : stateSeqOfPath (Path.cons r s u a xs h p) 0 = s := stateSeqOfPath_zero _
      have h1 : stateSeqOfPath (Path.cons r s u a xs h p) 1 = r := by
        change (s :: p.toList)[1]'_ = r
        cases p <;> rfl
      have hs0 : (0 : Fin (xs.length + 1)).castSucc = 0 := rfl
      have hs1 : (0 : Fin (xs.length + 1)).succ = 1 := rfl
      simpa [hs0, hs1, h0, h1] using h
    | succ j =>
      exact ih j

private theorem toList_path_nil {s t : σ} (q : M.Path s t []) : q.toList = [s] := by
  cases q
  rfl

private theorem toList_pathOfStateSeq {x : List α} :
    ∀ {s t : σ} (p : Fin (x.length + 1) → σ) (h0 : p 0 = s) (hlast : p (Fin.last x.length) = t)
      (hstep : ∀ i : Fin x.length, p i.succ ∈ M.step (p i.castSucc) x[i]),
      (pathOfStateSeq p h0 hlast hstep).toList = List.ofFn p := by
  induction x with
  | nil =>
    intro s t p h0 hlast hstep
    rw [toList_path_nil, List.ofFn_succ, List.ofFn_zero, h0]
  | cons a xs ih =>
    intro s t p h0 hlast hstep
    dsimp only [pathOfStateSeq]
    rw [Path.toList_cons]
    have hrec := ih (fun j ↦ p j.succ) rfl (by simpa using hlast)
      (fun i ↦ by simpa using hstep i.succ)
    rw [hrec, ← h0]
    exact (List.ofFn_succ (f := p)).symm

/-- Equivalence between `M.Path s t x` and step-valid state sequences `Fin (x.length + 1) → σ`. -/
def Path.equivStateSeq (s t : σ) (x : List α) :
    M.Path s t x ≃
      { p : Fin (x.length + 1) → σ //
        p 0 = s ∧ p (Fin.last x.length) = t ∧
          ∀ i : Fin x.length, p i.succ ∈ M.step (p i.castSucc) x[i] } where
  toFun p :=
    ⟨stateSeqOfPath p, stateSeqOfPath_zero p, stateSeqOfPath_last p, stateSeqOfPath_step p⟩
  invFun p := pathOfStateSeq p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv p := by
    apply Path.toList_injective
    dsimp only
    rw [toList_pathOfStateSeq]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, stateSeqOfPath]
  right_inv p := by
    ext i
    have hlen : (pathOfStateSeq p.1 p.2.1 p.2.2.1 p.2.2.2).toList = List.ofFn p.1 :=
      toList_pathOfStateSeq p.1 p.2.1 p.2.2.1 p.2.2.2
    dsimp only [stateSeqOfPath]
    simp only [hlen, List.getElem_ofFn]

@[simp]
theorem Path.equivStateSeq_apply_zero {s t : σ} {x : List α} (p : M.Path s t x) :
    (Path.equivStateSeq s t x p).1 0 = s :=
  (Path.equivStateSeq s t x p).2.1

@[simp]
theorem Path.equivStateSeq_apply_last {s t : σ} {x : List α} (p : M.Path s t x) :
    (Path.equivStateSeq s t x p).1 (Fin.last x.length) = t :=
  (Path.equivStateSeq s t x p).2.2.1

@[simp]
theorem Path.equivStateSeq_symm_toList {s t : σ} {x : List α}
    (p : { p : Fin (x.length + 1) → σ //
      p 0 = s ∧ p (Fin.last x.length) = t ∧
        ∀ i : Fin x.length, p i.succ ∈ M.step (p i.castSucc) x[i] }) :
    ((Path.equivStateSeq s t x).symm p).toList = List.ofFn p.1 :=
  toList_pathOfStateSeq p.1 p.2.1 p.2.2.1 p.2.2.2

theorem Path.toList_eq_ofFn_equivStateSeq {s t : σ} {x : List α} (p : M.Path s t x) :
    p.toList = List.ofFn (Path.equivStateSeq s t x p).1 := by
  rw [← Path.equivStateSeq_symm_toList (Path.equivStateSeq s t x p)]
  congr 1
  exact ((Path.equivStateSeq s t x).left_inv p).symm

end SingleStartAndPaths

section StateMaps

variable {α : Type u} {σ : Type v} {τ : Type v'}

/-- Reindexes states of an `NFA` along a state equivalence `e : σ ≃ τ`. -/
def mapStates (e : σ ≃ τ) (M : NFA α σ) : NFA α τ where
  step q a := e '' M.step (e.symm q) a
  start := e '' M.start
  accept := e '' M.accept

@[simp, grind =]
theorem mapStates_step (e : σ ≃ τ) (M : NFA α σ) (q : τ) (a : α) :
    (M.mapStates e).step q a = e '' M.step (e.symm q) a := by
  rfl

@[simp, grind =]
theorem mapStates_start (e : σ ≃ τ) (M : NFA α σ) :
    (M.mapStates e).start = e '' M.start := by
  rfl

@[simp, grind =]
theorem mapStates_accept (e : σ ≃ τ) (M : NFA α σ) :
    (M.mapStates e).accept = e '' M.accept := by
  rfl

@[grind =]
theorem mem_mapStates_step_iff (e : σ ≃ τ) (M : NFA α σ) (q p : τ) (a : α) :
    p ∈ (M.mapStates e).step q a ↔ e.symm p ∈ M.step (e.symm q) a := by
  simp only [mapStates_step, Set.mem_image]
  exact ⟨fun ⟨r, hr, hrp⟩ ↦ hrp ▸ by simpa using hr,
    fun h ↦ ⟨e.symm p, h, e.apply_symm_apply p⟩⟩

/-- `evalFrom` commutes with `NFA.mapStates`. -/
theorem evalFrom_mapStates (e : σ ≃ τ) (M : NFA α σ) (S : Set σ) (x : List α) :
    (M.mapStates e).evalFrom (e '' S) x = e '' M.evalFrom S x := by
  induction x generalizing S with
  | nil => simp
  | cons a x ih =>
    have hstep : (M.mapStates e).stepSet (e '' S) a = e '' M.stepSet S a := by
      ext q
      simp only [mem_stepSet, mapStates_step, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, rfl⟩
        exact ⟨r, ⟨p, hp, by simpa using hr⟩, rfl⟩
      · rintro ⟨r, ⟨p, hp, hr⟩, rfl⟩
        exact ⟨e p, ⟨p, hp, rfl⟩, r, by simpa using hr, rfl⟩
    simp [evalFrom_cons, hstep, ih]

@[simp, grind =]
theorem accepts_mapStates (e : σ ≃ τ) (M : NFA α σ) :
    (M.mapStates e).accepts = M.accepts := by
  ext x
  simp only [mem_accepts, mapStates_accept, mapStates_start, evalFrom_mapStates, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, s, hs, hst⟩
    exact ⟨t, ht, e.injective hst ▸ hs⟩
  · rintro ⟨t, ht, hs⟩
    exact ⟨e t, ⟨t, ht, rfl⟩, t, hs, rfl⟩

@[simp, grind =]
theorem isSingleStart_mapStates_iff (e : σ ≃ τ) (M : NFA α σ) :
    (M.mapStates e).IsSingleStart ↔ M.IsSingleStart := by
  simp only [isSingleStart_iff, mapStates_start]
  constructor
  · rintro ⟨q₀, hq₀⟩
    refine ⟨e.symm q₀, ?_⟩
    ext s
    have hs : e s ∈ e '' M.start ↔ e s ∈ ({q₀} : Set τ) := by rw [hq₀]
    simpa [e.eq_symm_apply] using hs
  · rintro ⟨s₀, hs₀⟩
    exact ⟨e s₀, by simp [hs₀]⟩

/-- Maps an `M.Path` across `NFA.mapStates`. -/
def Path.mapStates (e : σ ≃ τ) {M : NFA α σ} {s t : σ} {x : List α} :
    M.Path s t x → (M.mapStates e).Path (e s) (e t) x
  | .nil s => Path.nil (e s)
  | .cons r s t a xs h q =>
    Path.cons (e r) (e s) (e t) a xs (by simpa using h) (q.mapStates e)

@[simp]
theorem Path.toList_mapStates (e : σ ≃ τ) {M : NFA α σ} {s t : σ} {x : List α}
    (p : M.Path s t x) :
    (p.mapStates e).toList = p.toList.map e := by
  induction p with
  | nil s => rfl
  | cons _ _ _ _ _ _ _ ih => simp [Path.mapStates, ih]

private def pathUnmapStates (e : σ ≃ τ) {M : NFA α σ} :
    ∀ {s' t' : τ} {x : List α}, (M.mapStates e).Path s' t' x → M.Path (e.symm s') (e.symm t') x
  | _, _, [], .nil s' => Path.nil (e.symm s')
  | _, _, _ :: _, .cons r' s' t' a xs h q' =>
    Path.cons (e.symm r') (e.symm s') (e.symm t') a xs (by simpa using h)
      (pathUnmapStates e q')

private theorem toList_pathUnmapStates (e : σ ≃ τ) {M : NFA α σ} {s' t' : τ} {x : List α}
    (q : (M.mapStates e).Path s' t' x) :
    (pathUnmapStates e q).toList = q.toList.map e.symm := by
  induction q with
  | nil s' => rfl
  | cons _ _ _ _ _ _ _ ih => simp [pathUnmapStates, ih]

private theorem toList_cast_endpoints {M : NFA α σ} {s s' t t' : σ} {x : List α}
    (hs : s = s') (ht : t = t') (p : M.Path s t x) :
    (hs ▸ ht ▸ p).toList = p.toList := by
  subst hs ht
  rfl

/-- Equivalence between `M.AcceptingPath x` and `(M.mapStates e).AcceptingPath x`. -/
def AcceptingPath.mapStatesEquiv (e : σ ≃ τ) (M : NFA α σ) (x : List α) :
    M.AcceptingPath x ≃ (M.mapStates e).AcceptingPath x where
  toFun p :=
    ⟨e p.start, e p.finish,
      Set.mem_image_of_mem e p.start_mem,
      Set.mem_image_of_mem e p.finish_mem,
      p.path.mapStates e⟩
  invFun q :=
    ⟨e.symm q.start, e.symm q.finish,
      (by
        have hs := q.start_mem
        rw [mapStates_start] at hs
        rcases hs with ⟨s, hs, hsq⟩
        simpa [← hsq] using hs),
      (by
        have hf := q.finish_mem
        rw [mapStates_accept] at hf
        rcases hf with ⟨t, ht, htq⟩
        simpa [← htq] using ht),
      pathUnmapStates e q.path⟩
  left_inv p := by
    rw [AcceptingPath.ext_iff]
    refine ⟨e.symm_apply_apply p.start, e.symm_apply_apply p.finish, Path.toList_injective ?_⟩
    dsimp only
    rw [toList_cast_endpoints, toList_pathUnmapStates, Path.toList_mapStates, List.map_map]
    simp [Function.comp_def]
  right_inv q := by
    rw [AcceptingPath.ext_iff]
    refine ⟨e.apply_symm_apply q.start, e.apply_symm_apply q.finish, Path.toList_injective ?_⟩
    dsimp only
    rw [toList_cast_endpoints, Path.toList_mapStates, toList_pathUnmapStates, List.map_map]
    simp [Function.comp_def]

/-- Extends a `Fin k`-state `NFA` to `Fin k'` (`k ≤ k'`) by adding isolated unreachable states. -/
def extendStates {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k') : NFA α (Fin k') where
  step q' a :=
    { p' | ∃ q p : Fin k, Fin.castLE hk q = q' ∧ Fin.castLE hk p = p' ∧ p ∈ M.step q a }
  start := Fin.castLE hk '' M.start
  accept := Fin.castLE hk '' M.accept

@[simp, grind =]
theorem extendStates_step {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k') (q' : Fin k') (a : α) :
    (M.extendStates hk).step q' a =
      { p' | ∃ q p : Fin k, Fin.castLE hk q = q' ∧ Fin.castLE hk p = p' ∧ p ∈ M.step q a } := by
  rfl

@[simp, grind =]
theorem extendStates_start {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k') :
    (M.extendStates hk).start = Fin.castLE hk '' M.start := by
  rfl

@[simp, grind =]
theorem extendStates_accept {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k') :
    (M.extendStates hk).accept = Fin.castLE hk '' M.accept := by
  rfl

theorem evalFrom_extendStates {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k')
    (S : Set (Fin k)) (x : List α) :
    (M.extendStates hk).evalFrom (Fin.castLE hk '' S) x = Fin.castLE hk '' M.evalFrom S x := by
  induction x generalizing S with
  | nil => simp
  | cons a x ih =>
    have hstep : (M.extendStates hk).stepSet (Fin.castLE hk '' S) a =
        Fin.castLE hk '' M.stepSet S a := by
      ext p'
      simp only [mem_stepSet, extendStates_step, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, q, p, hsq, rfl, hqp⟩
        have hq : s = q := Fin.castLE_injective hk hsq.symm
        subst hq
        exact ⟨p, ⟨s, hs, hqp⟩, rfl⟩
      · rintro ⟨p, ⟨s, hs, hsp⟩, rfl⟩
        exact ⟨Fin.castLE hk s, ⟨s, hs, rfl⟩, s, p, rfl, rfl, hsp⟩
    simp [evalFrom_cons, hstep, ih]

@[simp, grind =]
theorem accepts_extendStates {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k') :
    (M.extendStates hk).accepts = M.accepts := by
  ext x
  simp only [mem_accepts, extendStates_accept, extendStates_start, evalFrom_extendStates,
    Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, s, hs, hst⟩
    exact ⟨t, ht, Fin.castLE_injective hk hst ▸ hs⟩
  · rintro ⟨t, ht, hs⟩
    exact ⟨Fin.castLE hk t, ⟨t, ht, rfl⟩, t, hs, rfl⟩

theorem IsSingleStart.extendStates {k k' : ℕ} {M : NFA α (Fin k)}
    (hM : M.IsSingleStart) (hk : k ≤ k') :
    (M.extendStates hk).IsSingleStart := by
  rcases hM with ⟨q₀, hq₀⟩
  exact ⟨Fin.castLE hk q₀, by simp [hq₀]⟩

private def pathExtend {k k' : ℕ} {M : NFA α (Fin k)} (hk : k ≤ k') {s t : Fin k} {x : List α} :
    M.Path s t x → (M.extendStates hk).Path (Fin.castLE hk s) (Fin.castLE hk t) x
  | .nil s => Path.nil (Fin.castLE hk s)
  | .cons r s t a xs h q =>
    Path.cons (Fin.castLE hk r) (Fin.castLE hk s) (Fin.castLE hk t) a xs
      (by simp only [extendStates_step, Set.mem_ofPred_eq]; exact ⟨s, r, rfl, rfl, h⟩)
      (pathExtend hk q)

private theorem toList_pathExtend {k k' : ℕ} {M : NFA α (Fin k)} (hk : k ≤ k')
    {s t : Fin k} {x : List α} (p : M.Path s t x) :
    (pathExtend hk p).toList = p.toList.map (Fin.castLE hk) := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ _ _ q ih =>
    dsimp only [pathExtend]
    rw [Path.toList_cons, Path.toList_cons, List.map_cons, ih]

private theorem extendStates_seq_lt {k k' : ℕ} {M : NFA α (Fin k)} (hk : k ≤ k') {x : List α}
    (q : (M.extendStates hk).AcceptingPath x) (j : Fin (x.length + 1)) :
    ((Path.equivStateSeq q.start q.finish x q.path).1 j).val < k := by
  cases j using Fin.cases with
  | zero =>
    have hs := q.start_mem
    rw [extendStates_start] at hs
    rcases hs with ⟨s, _, hsq⟩
    have h0 := (Path.equivStateSeq q.start q.finish x q.path).2.1
    rw [h0, ← hsq]
    exact s.isLt
  | succ i =>
    have hstep := (Path.equivStateSeq q.start q.finish x q.path).2.2.2 i
    rw [extendStates_step] at hstep
    rcases hstep with ⟨_, r, _, hr, _⟩
    rw [← hr]
    exact r.isLt

/-- Accepting paths of `M.extendStates hk` correspond bijectively to accepting paths of `M`. -/
def AcceptingPath.extendStatesEquiv {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k')
    (x : List α) :
    M.AcceptingPath x ≃ (M.extendStates hk).AcceptingPath x where
  toFun p :=
    ⟨Fin.castLE hk p.start, Fin.castLE hk p.finish,
      Set.mem_image_of_mem _ p.start_mem,
      Set.mem_image_of_mem _ p.finish_mem,
      pathExtend hk p.path⟩
  invFun q :=
    let seq := Path.equivStateSeq q.start q.finish x q.path
    let hlt := extendStates_seq_lt hk q
    let seq' : Fin (x.length + 1) → Fin k := fun j ↦ ⟨(seq.1 j).val, hlt j⟩
    have hstart : seq' 0 ∈ M.start := by
      have hs := q.start_mem
      rw [extendStates_start] at hs
      rcases hs with ⟨s, hs_mem, hsq⟩
      have heq : seq' 0 = s := by
        ext
        have h0 : seq.1 0 = q.start := seq.2.1
        simpa [seq', h0] using congrArg (Fin.val : Fin k' → ℕ) hsq.symm
      exact heq ▸ hs_mem
    have hfin : seq' (Fin.last x.length) ∈ M.accept := by
      have hf := q.finish_mem
      rw [extendStates_accept] at hf
      rcases hf with ⟨t, ht_mem, htq⟩
      have heq : seq' (Fin.last x.length) = t := by
        ext
        have hl : seq.1 (Fin.last x.length) = q.finish := seq.2.2.1
        simpa [seq', hl] using congrArg (Fin.val : Fin k' → ℕ) htq.symm
      exact heq ▸ ht_mem
    have hstep : ∀ i : Fin x.length, seq' i.succ ∈ M.step (seq' i.castSucc) x[i] := by
      intro i
      have hst := seq.2.2.2 i
      rw [extendStates_step] at hst
      rcases hst with ⟨a, b, ha, hb, hab⟩
      have ha' : seq' i.castSucc = a := Fin.ext (congrArg (Fin.val : Fin k' → ℕ) ha.symm)
      have hb' : seq' i.succ = b := Fin.ext (congrArg (Fin.val : Fin k' → ℕ) hb.symm)
      rw [ha', hb']
      exact hab
    ⟨seq' 0, seq' (Fin.last x.length), hstart, hfin,
      (Path.equivStateSeq (seq' 0) (seq' (Fin.last x.length)) x).symm
        ⟨seq', rfl, rfl, hstep⟩⟩
  left_inv p := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, Path.equivStateSeq_symm_toList]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, AcceptingPath.toList_def]
    ext
    have hlt : i < (pathExtend hk p.path).toList.length := by
      rw [Path.toList_length]
      exact hi1
    change ((pathExtend hk p.path).toList[i]'hlt).val = p.path.toList[i].val
    simp only [toList_pathExtend, List.getElem_map]
    rfl
  right_inv q := by
    apply AcceptingPath.toList_injective
    dsimp only
    rw [AcceptingPath.toList_def, toList_pathExtend, Path.equivStateSeq_symm_toList]
    have hq_list : q.path.toList = List.ofFn (Path.equivStateSeq q.start q.finish x q.path).1 :=
      Path.toList_eq_ofFn_equivStateSeq q.path
    rw [AcceptingPath.toList_def, hq_list, List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    ext
    rfl

end StateMaps

section ExactAndUniqueAcceptance

variable {α : Type u} {σ : Type v} {τ : Type v'}

/-- An `NFA` `M` *exactly accepts* `x` if `M` accepts `x` and rejects every other word `y ≠ x` of
the same length `y.length = x.length`. -/
def ExactAccepts (M : NFA α σ) (x : List α) : Prop :=
  x ∈ M.accepts ∧ ∀ y : List α, y.length = x.length → y ∈ M.accepts → y = x

/-- Definitional unfolding of `NFA.ExactAccepts`. -/
theorem exactAccepts_def (M : NFA α σ) (x : List α) :
    M.ExactAccepts x =
      (x ∈ M.accepts ∧ ∀ y : List α, y.length = x.length → y ∈ M.accepts → y = x) := by
  rfl

/-- `M.ExactAccepts x` iff `M` accepts `x` and no distinct word of length `x.length`. -/
@[grind =]
theorem exactAccepts_iff (M : NFA α σ) (x : List α) :
    M.ExactAccepts x ↔
      x ∈ M.accepts ∧ ∀ y : List α, y.length = x.length → y ∈ M.accepts → y = x := by
  rfl

theorem ExactAccepts.mem_accepts {M : NFA α σ} {x : List α} (h : M.ExactAccepts x) :
    x ∈ M.accepts :=
  h.1

theorem ExactAccepts.eq_of_mem_accepts {M : NFA α σ} {x y : List α} (h : M.ExactAccepts x)
    (hlen : y.length = x.length) (hy : y ∈ M.accepts) : y = x :=
  h.2 y hlen hy

/-- An `NFA` `M` *uniquely accepts* `x` if `M` exactly accepts `x` and `x` admits at most one
accepting path in `M` (hence a unique accepting path). -/
def UniqueAccepts (M : NFA α σ) (x : List α) : Prop :=
  M.ExactAccepts x ∧ Subsingleton (M.AcceptingPath x)

/-- Definitional unfolding of `NFA.UniqueAccepts`. -/
theorem uniqueAccepts_def (M : NFA α σ) (x : List α) :
    M.UniqueAccepts x = (M.ExactAccepts x ∧ Subsingleton (M.AcceptingPath x)) := by
  rfl

/-- `M.UniqueAccepts x` iff `M.ExactAccepts x` and `Subsingleton (M.AcceptingPath x)`. -/
@[grind =]
theorem uniqueAccepts_iff (M : NFA α σ) (x : List α) :
    M.UniqueAccepts x ↔ M.ExactAccepts x ∧ Subsingleton (M.AcceptingPath x) := by
  rfl

theorem UniqueAccepts.exactAccepts {M : NFA α σ} {x : List α} (h : M.UniqueAccepts x) :
    M.ExactAccepts x :=
  h.1

theorem UniqueAccepts.subsingleton_acceptingPath {M : NFA α σ} {x : List α}
    (h : M.UniqueAccepts x) : Subsingleton (M.AcceptingPath x) :=
  h.2

/-- Over a finite state space, unique acceptance implies `Nat.card (M.AcceptingPath x) = 1`. -/
theorem UniqueAccepts.natCard_acceptingPath_eq_one [Finite σ] {M : NFA α σ} {x : List α}
    (h : M.UniqueAccepts x) :
    Nat.card (M.AcceptingPath x) = 1 := by
  have hne : Nonempty (M.AcceptingPath x) :=
    mem_accepts_iff_nonempty_acceptingPath.mp h.exactAccepts.mem_accepts
  have hsub := h.subsingleton_acceptingPath
  have := AcceptingPath.finite (M := M) x
  let := Fintype.ofFinite (M.AcceptingPath x)
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos

/-- Over a finite state space, `M.UniqueAccepts x` iff `M.ExactAccepts x` and `x` has exactly one
accepting path (`Nat.card (M.AcceptingPath x) = 1`). -/
theorem uniqueAccepts_iff_exactAccepts_and_natCard_eq_one [Finite σ] (M : NFA α σ) (x : List α) :
    M.UniqueAccepts x ↔ M.ExactAccepts x ∧ Nat.card (M.AcceptingPath x) = 1 := by
  constructor
  · intro h
    exact ⟨h.exactAccepts, h.natCard_acceptingPath_eq_one⟩
  · rintro ⟨hex, hcard⟩
    refine ⟨hex, ?_⟩
    have := AcceptingPath.finite (M := M) x
    let := Fintype.ofFinite (M.AcceptingPath x)
    rw [Nat.card_eq_fintype_card] at hcard
    exact Fintype.card_le_one_iff_subsingleton.mp hcard.le

@[simp, grind =]
theorem exactAccepts_mapStates_iff (e : σ ≃ τ) (M : NFA α σ) (x : List α) :
    (M.mapStates e).ExactAccepts x ↔ M.ExactAccepts x := by
  simp [exactAccepts_iff]

@[simp, grind =]
theorem uniqueAccepts_mapStates_iff (e : σ ≃ τ) (M : NFA α σ) (x : List α) :
    (M.mapStates e).UniqueAccepts x ↔ M.UniqueAccepts x := by
  simp only [uniqueAccepts_iff, exactAccepts_mapStates_iff]
  constructor
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.mapStatesEquiv e M x).injective.subsingleton⟩
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.mapStatesEquiv e M x).symm.injective.subsingleton⟩

@[simp, grind =]
theorem exactAccepts_extendStates_iff {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k')
    (x : List α) :
    (M.extendStates hk).ExactAccepts x ↔ M.ExactAccepts x := by
  simp [exactAccepts_iff]

@[simp, grind =]
theorem uniqueAccepts_extendStates_iff {k k' : ℕ} (M : NFA α (Fin k)) (hk : k ≤ k')
    (x : List α) :
    (M.extendStates hk).UniqueAccepts x ↔ M.UniqueAccepts x := by
  simp only [uniqueAccepts_iff, exactAccepts_extendStates_iff]
  constructor
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.extendStatesEquiv M hk x).injective.subsingleton⟩
  · rintro ⟨hex, hsub⟩
    exact ⟨hex, (AcceptingPath.extendStatesEquiv M hk x).symm.injective.subsingleton⟩

end ExactAndUniqueAcceptance

section PruningAndSingleton

variable {α : Type u} {σ : Type v}

/-- The `NFA` induced by a state sequence `p : Fin (x.length + 1) → σ` reading `x`, whose
transitions are precisely `(p i.castSucc, x[i], p i.succ)` for `i : Fin x.length`, with initial
state `p 0` and sole final state `p (Fin.last x.length)`. -/
def inducedBySeq (x : List α) (p : Fin (x.length + 1) → σ) : NFA α σ where
  step q a := { q' | ∃ i : Fin x.length, p i.castSucc = q ∧ x[i] = a ∧ p i.succ = q' }
  start := { p 0 }
  accept := { p (Fin.last x.length) }

@[simp, grind =]
theorem inducedBySeq_step (x : List α) (p : Fin (x.length + 1) → σ) (q : σ) (a : α) :
    (inducedBySeq x p).step q a =
      { q' | ∃ i : Fin x.length, p i.castSucc = q ∧ x[i] = a ∧ p i.succ = q' } := by
  rfl

@[simp, grind =]
theorem inducedBySeq_start (x : List α) (p : Fin (x.length + 1) → σ) :
    (inducedBySeq x p).start = { p 0 } := by
  rfl

@[simp, grind =]
theorem inducedBySeq_accept (x : List α) (p : Fin (x.length + 1) → σ) :
    (inducedBySeq x p).accept = { p (Fin.last x.length) } := by
  rfl

@[simp]
theorem inducedBySeq_isSingleStart (x : List α) (p : Fin (x.length + 1) → σ) :
    (inducedBySeq x p).IsSingleStart :=
  ⟨p 0, by simp⟩

/-- The state sequence `p` itself forms an accepting path for `x` in `inducedBySeq x p`. -/
def inducedBySeqAcceptingPath (x : List α) (p : Fin (x.length + 1) → σ) :
    (inducedBySeq x p).AcceptingPath x :=
  ⟨p 0, p (Fin.last x.length), (by simp), (by simp),
    (Path.equivStateSeq (M := inducedBySeq x p) (p 0) (p (Fin.last x.length)) x).symm
      ⟨p, rfl, rfl, fun i ↦ by
        simp only [inducedBySeq_step, Set.mem_ofPred_eq]
        exact ⟨i, rfl, rfl, rfl⟩⟩⟩

theorem mem_accepts_inducedBySeq (x : List α) (p : Fin (x.length + 1) → σ) :
    x ∈ (inducedBySeq x p).accepts :=
  mem_accepts_iff_nonempty_acceptingPath.mpr ⟨inducedBySeqAcceptingPath x p⟩

private def pathEmbedOfSubstep {M N : NFA α σ}
    (hstep : ∀ q a p', p' ∈ M.step q a → p' ∈ N.step q a)
    {s t : σ} {y : List α} :
    M.Path s t y → N.Path s t y
  | .nil s => Path.nil s
  | .cons r s t a xs h q => Path.cons r s t a xs (hstep s a r h) (pathEmbedOfSubstep hstep q)

private theorem toList_pathEmbedOfSubstep {M N : NFA α σ}
    (hstep : ∀ q a p', p' ∈ M.step q a → p' ∈ N.step q a)
    {s t : σ} {y : List α} (p : M.Path s t y) :
    (pathEmbedOfSubstep hstep p).toList = p.toList := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ _ _ q ih =>
    dsimp only [pathEmbedOfSubstep]
    rw [Path.toList_cons, Path.toList_cons, ih]

private theorem acceptingPath_injective_of_sub {M N : NFA α σ}
    (hstart : M.start ⊆ N.start) (haccept : M.accept ⊆ N.accept)
    (hstep : ∀ q a p', p' ∈ M.step q a → p' ∈ N.step q a) (y : List α) :
    Function.Injective (fun p : M.AcceptingPath y ↦
      (⟨p.start, p.finish, hstart p.start_mem, haccept p.finish_mem,
        pathEmbedOfSubstep hstep p.path⟩ : N.AcceptingPath y)) := by
  intro p₁ p₂ h
  apply AcceptingPath.toList_injective
  have h1 := congrArg AcceptingPath.toList h
  simpa [AcceptingPath.toList_def, toList_pathEmbedOfSubstep] using h1

private theorem inducedBySeq_start_subset {M : NFA α σ} {x : List α} (ap : M.AcceptingPath x) :
    (inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1).start ⊆ M.start := by
  intro s hs
  have hseq : s = ap.start := by simpa using hs
  exact hseq ▸ ap.start_mem

private theorem inducedBySeq_accept_subset {M : NFA α σ} {x : List α} (ap : M.AcceptingPath x) :
    (inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1).accept ⊆ M.accept := by
  intro t ht
  have hteq : t = ap.finish := by simpa using ht
  exact hteq ▸ ap.finish_mem

private theorem inducedBySeq_step_subset {M : NFA α σ} {x : List α} (ap : M.AcceptingPath x) :
    ∀ q a p',
      p' ∈ (inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1).step q a →
        p' ∈ M.step q a := by
  intro q a p' hmem
  rw [inducedBySeq_step] at hmem
  rcases hmem with ⟨i, rfl, rfl, rfl⟩
  exact (Path.equivStateSeq ap.start ap.finish x ap.path).2.2.2 i

/-- **Automaton Pruning (Exact Acceptance)**: If `M` exactly accepts `x` and `ap` is an accepting
path for `x` in `M`, then pruning `M` to `inducedBySeq` along `ap`'s state sequence still
exactly accepts `x`. -/
theorem inducedBySeq_exactAccepts {M : NFA α σ} {x : List α} (hM : M.ExactAccepts x)
    (ap : M.AcceptingPath x) :
    (inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1).ExactAccepts x := by
  refine ⟨mem_accepts_inducedBySeq x _, fun y hlen hy ↦ ?_⟩
  rw [mem_accepts_iff_nonempty_acceptingPath] at hy
  rcases hy with ⟨py⟩
  have hyM : y ∈ M.accepts :=
    mem_accepts_iff_nonempty_acceptingPath.mpr
      ⟨⟨py.start, py.finish, inducedBySeq_start_subset ap py.start_mem,
        inducedBySeq_accept_subset ap py.finish_mem,
        pathEmbedOfSubstep (inducedBySeq_step_subset ap) py.path⟩⟩
  exact hM.eq_of_mem_accepts hlen hyM

/-- **Automaton Pruning (Unique Acceptance)**: If `M` uniquely accepts `x` and `ap` is an
accepting path for `x` in `M`, then the pruned automaton `inducedBySeq` along `ap` also uniquely
accepts `x`. -/
theorem inducedBySeq_uniqueAccepts {M : NFA α σ} {x : List α} (hM : M.UniqueAccepts x)
    (ap : M.AcceptingPath x) :
    (inducedBySeq x (Path.equivStateSeq ap.start ap.finish x ap.path).1).UniqueAccepts x := by
  refine ⟨inducedBySeq_exactAccepts hM.exactAccepts ap, ?_⟩
  have := hM.subsingleton_acceptingPath
  exact (acceptingPath_injective_of_sub (inducedBySeq_start_subset ap)
    (inducedBySeq_accept_subset ap) (inducedBySeq_step_subset ap) x).subsingleton

/-- **Singleton Accepting State Reduction**: If `M` is an `NFA` that exactly accepts `x`, then
keeping a single accepting state `f ∈ M.accept` preserves exact acceptance of `x`. -/
theorem exists_singleton_accept_exactAccepts {M : NFA α σ} {x : List α}
    (hM : M.ExactAccepts x) :
    ∃ f : σ, f ∈ M.accept ∧ ({ M with accept := {f} } : NFA α σ).ExactAccepts x := by
  obtain ⟨ap⟩ := mem_accepts_iff_nonempty_acceptingPath.mp hM.mem_accepts
  let M' : NFA α σ := { M with accept := {ap.finish} }
  refine ⟨ap.finish, ap.finish_mem, ?_, fun y hlen hy ↦ ?_⟩
  · exact mem_accepts_iff_nonempty_acceptingPath.mpr
      ⟨⟨ap.start, ap.finish, ap.start_mem, rfl,
        pathEmbedOfSubstep (M := M) (N := M') (fun _ _ _ h ↦ h) ap.path⟩⟩
  · rw [mem_accepts_iff_nonempty_acceptingPath] at hy
    rcases hy with ⟨py⟩
    have hf : py.finish ∈ M.accept := by
      have hfin : py.finish = ap.finish := py.finish_mem
      rw [hfin]
      exact ap.finish_mem
    have hyM : y ∈ M.accepts :=
      mem_accepts_iff_nonempty_acceptingPath.mpr
        ⟨⟨py.start, py.finish, py.start_mem, hf,
          pathEmbedOfSubstep (M := M') (N := M) (fun _ _ _ h ↦ h) py.path⟩⟩
    exact hM.eq_of_mem_accepts hlen hyM

end PruningAndSingleton

section ComplexityDefinitions

variable {α : Type u}

/-- Linear-chain `(x.length + 1)`-state `NFA` uniquely accepting `x`. -/
private def linearChainNFA (x : List α) : NFA α (Fin (x.length + 1)) :=
  inducedBySeq x id

private theorem linearChainNFA_uniqueAccepts (x : List α) :
    (linearChainNFA x).IsSingleStart ∧ (linearChainNFA x).UniqueAccepts x := by
  refine ⟨inducedBySeq_isSingleStart x id, ⟨mem_accepts_inducedBySeq x id, fun y hlen hy ↦ ?_⟩,
    ⟨fun p₁ p₂ ↦ ?_⟩⟩
  · rw [mem_accepts_iff_nonempty_acceptingPath] at hy
    rcases hy with ⟨py⟩
    set q := (Path.equivStateSeq py.start py.finish y py.path).1
    have hq0 : q 0 = 0 := by
      dsimp only [q]
      rw [Path.equivStateSeq_apply_zero]
      exact py.start_mem
    have hval : ∀ (k : ℕ) (hk : k ≤ y.length), (q ⟨k, by omega⟩).val = k := by
      intro k hk
      induction k with
      | zero => simpa using hq0
      | succ k ih =>
        have hk0 : k < y.length := by omega
        have hstep := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨k, hk0⟩
        dsimp only [linearChainNFA] at hstep
        rw [inducedBySeq_step] at hstep
        rcases hstep with ⟨i, hi1, _, hi2⟩
        have hih := ih (by omega)
        have hqval : (q ⟨k, by omega⟩).val = i.val := congrArg Fin.val hi1.symm
        have hsucc : (q ⟨k + 1, by omega⟩).val = i.val + 1 := congrArg Fin.val hi2.symm
        omega
    refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
    have hstep := (Path.equivStateSeq py.start py.finish y py.path).2.2.2 ⟨j, hj1⟩
    dsimp only [linearChainNFA] at hstep
    rw [inducedBySeq_step] at hstep
    rcases hstep with ⟨i, hi1, hchar, _⟩
    have hjval := hval j hj1.le
    have hij : i.val = j := by
      have : i.val = (q ⟨j, by omega⟩).val := congrArg Fin.val hi1
      omega
    have heq : i = ⟨j, hj2⟩ := Fin.ext hij
    subst heq
    simpa using hchar.symm
  · apply AcceptingPath.toList_injective
    have hstep_eq : ∀ {s t : Fin (x.length + 1)} (p : (linearChainNFA x).Path s t x),
        s = 0 → ∀ (k : ℕ) (hk : k ≤ x.length),
          ((Path.equivStateSeq s t x p).1 ⟨k, by omega⟩).val = k := by
      intro s t p hs k hk
      induction k with
      | zero => simp [hs]
      | succ k ih =>
        have hstep := (Path.equivStateSeq s t x p).2.2.2 ⟨k, by omega⟩
        dsimp only [linearChainNFA] at hstep
        rw [inducedBySeq_step] at hstep
        rcases hstep with ⟨i, hi1, _, hi2⟩
        have hih := ih (by omega)
        have hqval : ((Path.equivStateSeq s t x p).1 ⟨k, by omega⟩).val = i.val :=
          congrArg Fin.val hi1.symm
        have hsucc : ((Path.equivStateSeq s t x p).1 ⟨k + 1, by omega⟩).val = i.val + 1 :=
          congrArg Fin.val hi2.symm
        omega
    have hto : ∀ p : (linearChainNFA x).AcceptingPath x, p.toList = List.ofFn id := by
      intro p
      have hs : p.start = 0 := p.start_mem
      have hseq_eq : (Path.equivStateSeq p.start p.finish x p.path).1 = id := by
        ext k
        exact hstep_eq p.path hs k.val (by omega)
      have hlist : p.toList = List.ofFn (Path.equivStateSeq p.start p.finish x p.path).1 := by
        rw [AcceptingPath.toList_def]
        exact Path.toList_eq_ofFn_equivStateSeq p.path
      rw [hlist, hseq_eq]
    change p₁.toList = p₂.toList
    rw [hto p₁, hto p₂]

/-- **Exact nondeterministic automatic complexity** `A_{Ne}(x)`: the minimum number of states of a
single-start `NFA` that exactly accepts `x`. -/
noncomputable def exactNondetComplexity (x : List α) : ℕ :=
  sInf { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.ExactAccepts x }

/-- **Unique nondeterministic automatic complexity** `A_N(x)`: the minimum number of states of a
single-start `NFA` that uniquely accepts `x`. -/
noncomputable def uniqueNondetComplexity (x : List α) : ℕ :=
  sInf { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.UniqueAccepts x }

/-- Definitional unfolding of `NFA.exactNondetComplexity`. -/
theorem exactNondetComplexity_def (x : List α) :
    exactNondetComplexity x =
      sInf { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.ExactAccepts x } := by
  rfl

/-- Definitional unfolding of `NFA.uniqueNondetComplexity`. -/
theorem uniqueNondetComplexity_def (x : List α) :
    uniqueNondetComplexity x =
      sInf { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.UniqueAccepts x } := by
  rfl

/-- There exists an `exactNondetComplexity x`-state single-start `NFA` that exactly accepts `x`. -/
theorem exists_exactAccepts_exactNondetComplexity (x : List α) :
    ∃ M : NFA α (Fin (exactNondetComplexity x)), M.IsSingleStart ∧ M.ExactAccepts x := by
  have hne : { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.ExactAccepts x }.Nonempty :=
    let h := linearChainNFA_uniqueAccepts x
    ⟨x.length + 1, linearChainNFA x, h.1, h.2.exactAccepts⟩
  exact Nat.sInf_mem hne

/-- There exists a `uniqueNondetComplexity x`-state single-start `NFA` that uniquely accepts `x`. -/
theorem exists_uniqueAccepts_uniqueNondetComplexity (x : List α) :
    ∃ M : NFA α (Fin (uniqueNondetComplexity x)), M.IsSingleStart ∧ M.UniqueAccepts x := by
  have hne : { k : ℕ | ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.UniqueAccepts x }.Nonempty :=
    let h := linearChainNFA_uniqueAccepts x
    ⟨x.length + 1, linearChainNFA x, h.1, h.2⟩
  exact Nat.sInf_mem hne

/-- `exactNondetComplexity x` is strictly positive for every word `x`. -/
theorem exactNondetComplexity_pos (x : List α) : 0 < exactNondetComplexity x := by
  obtain ⟨M, hstart, _⟩ := exists_exactAccepts_exactNondetComplexity x
  simpa using hstart.card_pos

/-- `uniqueNondetComplexity x` is strictly positive for every word `x`. -/
theorem uniqueNondetComplexity_pos (x : List α) : 0 < uniqueNondetComplexity x := by
  obtain ⟨M, hstart, _⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
  simpa using hstart.card_pos

/-- `exactNondetComplexity x ≤ k` iff some `k`-state single-start `NFA` on `Fin k` exactly
accepts `x`. -/
theorem exactNondetComplexity_le_iff_fin (x : List α) (k : ℕ) :
    exactNondetComplexity x ≤ k ↔
      ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.ExactAccepts x := by
  constructor
  · intro hk
    obtain ⟨M, hstart, hex⟩ := exists_exactAccepts_exactNondetComplexity x
    exact ⟨M.extendStates hk, hstart.extendStates hk,
      (exactAccepts_extendStates_iff M hk x).mpr hex⟩
  · intro h
    exact Nat.sInf_le h

/-- `uniqueNondetComplexity x ≤ k` iff some `k`-state single-start `NFA` on `Fin k` uniquely
accepts `x`. -/
theorem uniqueNondetComplexity_le_iff_fin (x : List α) (k : ℕ) :
    uniqueNondetComplexity x ≤ k ↔
      ∃ M : NFA α (Fin k), M.IsSingleStart ∧ M.UniqueAccepts x := by
  constructor
  · intro hk
    obtain ⟨M, hstart, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
    exact ⟨M.extendStates hk, hstart.extendStates hk,
      (uniqueAccepts_extendStates_iff M hk x).mpr huq⟩
  · intro h
    exact Nat.sInf_le h

/-- Universe-polymorphic characterization of `exactNondetComplexity x ≤ k` over arbitrary finite
state spaces `σ : Type v` of cardinality `k`. -/
theorem exactNondetComplexity_le_iff (x : List α) (k : ℕ) :
    exactNondetComplexity x ≤ k ↔
      ∃ (σ : Type v) (_ : Fintype σ) (M : NFA α σ),
        Fintype.card σ = k ∧ M.IsSingleStart ∧ M.ExactAccepts x := by
  rw [exactNondetComplexity_le_iff_fin]
  constructor
  · rintro ⟨M, hstart, hex⟩
    refine ⟨ULift.{v, 0} (Fin k), inferInstance, M.mapStates Equiv.ulift.symm, by simp,
      (isSingleStart_mapStates_iff _ _).mpr hstart,
      (exactAccepts_mapStates_iff _ _ _).mpr hex⟩
  · rintro ⟨σ, _, M, hcard, hstart, hex⟩
    let e : σ ≃ Fin k := Fintype.equivFinOfCardEq hcard
    exact ⟨M.mapStates e, (isSingleStart_mapStates_iff _ _).mpr hstart,
      (exactAccepts_mapStates_iff _ _ _).mpr hex⟩

/-- Universe-polymorphic characterization of `uniqueNondetComplexity x ≤ k` over arbitrary finite
state spaces `σ : Type v` of cardinality `k`. -/
theorem uniqueNondetComplexity_le_iff (x : List α) (k : ℕ) :
    uniqueNondetComplexity x ≤ k ↔
      ∃ (σ : Type v) (_ : Fintype σ) (M : NFA α σ),
        Fintype.card σ = k ∧ M.IsSingleStart ∧ M.UniqueAccepts x := by
  rw [uniqueNondetComplexity_le_iff_fin]
  constructor
  · rintro ⟨M, hstart, huq⟩
    refine ⟨ULift.{v, 0} (Fin k), inferInstance, M.mapStates Equiv.ulift.symm, by simp,
      (isSingleStart_mapStates_iff _ _).mpr hstart,
      (uniqueAccepts_mapStates_iff _ _ _).mpr huq⟩
  · rintro ⟨σ, _, M, hcard, hstart, huq⟩
    let e : σ ≃ Fin k := Fintype.equivFinOfCardEq hcard
    exact ⟨M.mapStates e, (isSingleStart_mapStates_iff _ _).mpr hstart,
      (uniqueAccepts_mapStates_iff _ _ _).mpr huq⟩

/-- `k ≤ exactNondetComplexity x` iff no single-start `NFA` with strictly fewer than `k` states
exactly accepts `x`. -/
theorem le_exactNondetComplexity_iff (x : List α) (k : ℕ) :
    k ≤ exactNondetComplexity x ↔
      ∀ m < k, ∀ (M : NFA α (Fin m)), M.IsSingleStart → ¬ M.ExactAccepts x := by
  constructor
  · intro hk m hm M hstart hex
    have hle : exactNondetComplexity x ≤ m :=
      (exactNondetComplexity_le_iff_fin x m).mpr ⟨M, hstart, hex⟩
    omega
  · intro hno
    by_contra hlt
    have hle : exactNondetComplexity x < k := Nat.lt_of_not_le hlt
    obtain ⟨M, hstart, hex⟩ := exists_exactAccepts_exactNondetComplexity x
    exact hno (exactNondetComplexity x) hle M hstart hex

/-- `k ≤ uniqueNondetComplexity x` iff no single-start `NFA` with strictly fewer than `k` states
uniquely accepts `x`. -/
theorem le_uniqueNondetComplexity_iff (x : List α) (k : ℕ) :
    k ≤ uniqueNondetComplexity x ↔
      ∀ m < k, ∀ (M : NFA α (Fin m)), M.IsSingleStart → ¬ M.UniqueAccepts x := by
  constructor
  · intro hk m hm M hstart huq
    have hle : uniqueNondetComplexity x ≤ m :=
      (uniqueNondetComplexity_le_iff_fin x m).mpr ⟨M, hstart, huq⟩
    omega
  · intro hno
    by_contra hlt
    have hle : uniqueNondetComplexity x < k := Nat.lt_of_not_le hlt
    obtain ⟨M, hstart, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
    exact hno (uniqueNondetComplexity x) hle M hstart huq

/-- Every uniquely accepting NFA is in particular exactly accepting, so
`exactNondetComplexity x ≤ uniqueNondetComplexity x`. -/
theorem exactNondetComplexity_le_uniqueNondetComplexity (x : List α) :
    exactNondetComplexity x ≤ uniqueNondetComplexity x := by
  obtain ⟨M, hstart, huq⟩ := exists_uniqueAccepts_uniqueNondetComplexity x
  exact (exactNondetComplexity_le_iff_fin x _).mpr ⟨M, hstart, huq.exactAccepts⟩

/-- Trivial upper bound `uniqueNondetComplexity x ≤ x.length + 1`. -/
theorem uniqueNondetComplexity_le_length_add_one (x : List α) :
    uniqueNondetComplexity x ≤ x.length + 1 := by
  obtain ⟨hstart, huq⟩ := linearChainNFA_uniqueAccepts x
  exact (uniqueNondetComplexity_le_iff_fin x (x.length + 1)).mpr ⟨linearChainNFA x, hstart, huq⟩

end ComplexityDefinitions

end NFA

end
