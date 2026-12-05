module

public import PaperLib.Computability.TuringMachine.PostCorrespondence.Basic
public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic
public import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Post's Two-Phase Semigroup Simulation of Single-Tape Turing Machines

This module constructs Post's (1947) finite symmetric semigroup presentation simulating an arbitrary
finite deterministic single-tape Turing machine `M : Turing.TM0.Machine Γ Λ`, proves Post's
shortest-path lemma on special words, and establishes the exact halting reduction.

## Main declarations

- `SemigroupPresentation.PostSym`, `SemigroupPresentation.PostSym.equivSum`,
  `SemigroupPresentation.PostSym.instFintype`, `SemigroupPresentation.PostSym.instPrimcodable`:
  finite primitive-codable alphabet for Post's two-phase `TM0` semigroup simulation.
- `SemigroupPresentation.postDirRels`, `SemigroupPresentation.postSymRels`,
  `SemigroupPresentation.postSymRels_symm`, `SemigroupPresentation.postInitWord`,
  `SemigroupPresentation.postHaltWord`, `SemigroupPresentation.primrec_postInitWord`:
  finite directed and symmetric defining relations, initial/halting words, and primitive
  recursiveness of the input word encoding.
- `SemigroupPresentation.IsDirStep`, `SemigroupPresentation.IsSpecialWord`,
  `SemigroupPresentation.IsDirStep.deterministic_of_isSpecialWord`,
  `SemigroupPresentation.not_isDirStep_postHaltWord`,
  `SemigroupPresentation.con_postSymRels_iff_reflTransGen_isDirStep`:
  forward rewriting, special-word invariance, determinism, and Post's shortest-path lemma.
- `SemigroupPresentation.con_postSymRels_postInitWord_iff`: exact equivalence between
  `con (postSymRels M : Set _) (postInitWord input) postHaltWord` and
  `(Turing.TM0.eval M input).Dom`.
-/

public section

universe u v

namespace SemigroupPresentation

open scoped PaperLib.FreeSemigroup

/-! ### 1. Simulation Alphabet and Finite Presentation -/

/-- Simulation alphabet for Post's two-phase deterministic `TM0` encoding into a finite symmetric
semigroup presentation. -/
inductive PostSym (Γ : Type u) (Λ : Type v) : Type max u v
  | sym : Γ → PostSym Γ Λ
  | state : Λ → PostSym Γ Λ
  | haltR : PostSym Γ Λ
  | haltL : PostSym Γ Λ
  | endMarker : PostSym Γ Λ
  deriving DecidableEq

namespace PostSym

/-- Equivalence between `PostSym Γ Λ` and `(Γ ⊕ Λ) ⊕ Fin 3` for finiteness and codability. -/
def equivSum (Γ : Type u) (Λ : Type v) : PostSym Γ Λ ≃ (Γ ⊕ Λ) ⊕ Fin 3 where
  toFun
    | .sym a => Sum.inl (Sum.inl a)
    | .state q => Sum.inl (Sum.inr q)
    | .haltR => Sum.inr 0
    | .haltL => Sum.inr 1
    | .endMarker => Sum.inr 2
  invFun
    | Sum.inl (Sum.inl a) => .sym a
    | Sum.inl (Sum.inr q) => .state q
    | Sum.inr ⟨0, _⟩ => .haltR
    | Sum.inr ⟨1, _⟩ => .haltL
    | Sum.inr ⟨2, _⟩ => .endMarker
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with (a | q) | ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

/-- Definitional unfolding of `PostSym.equivSum`. -/
theorem equivSum_def (Γ : Type u) (Λ : Type v) :
    equivSum Γ Λ =
      { toFun := fun
          | .sym a => Sum.inl (Sum.inl a)
          | .state q => Sum.inl (Sum.inr q)
          | .haltR => Sum.inr 0
          | .haltL => Sum.inr 1
          | .endMarker => Sum.inr 2
        invFun := fun
          | Sum.inl (Sum.inl a) => .sym a
          | Sum.inl (Sum.inr q) => .state q
          | Sum.inr ⟨0, _⟩ => .haltR
          | Sum.inr ⟨1, _⟩ => .haltL
          | Sum.inr ⟨2, _⟩ => .endMarker
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun y ↦ by
          rcases y with (a | q) | ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega } := by
  unfold equivSum; rfl

@[simp, grind =] theorem equivSum_sym {Γ : Type u} {Λ : Type v} (a : Γ) :
    equivSum Γ Λ (.sym a) = Sum.inl (Sum.inl a) := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_state {Γ : Type u} {Λ : Type v} (q : Λ) :
    equivSum Γ Λ (.state q) = Sum.inl (Sum.inr q) := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_haltR {Γ : Type u} {Λ : Type v} :
    equivSum Γ Λ .haltR = Sum.inr 0 := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_haltL {Γ : Type u} {Λ : Type v} :
    equivSum Γ Λ .haltL = Sum.inr 1 := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_endMarker {Γ : Type u} {Λ : Type v} :
    equivSum Γ Λ .endMarker = Sum.inr 2 := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_symm_inl_inl {Γ : Type u} {Λ : Type v} (a : Γ) :
    (equivSum Γ Λ).symm (Sum.inl (Sum.inl a)) = .sym a := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_symm_inl_inr {Γ : Type u} {Λ : Type v} (q : Λ) :
    (equivSum Γ Λ).symm (Sum.inl (Sum.inr q)) = .state q := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_symm_inr_zero {Γ : Type u} {Λ : Type v} :
    (equivSum Γ Λ).symm (Sum.inr 0) = .haltR := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_symm_inr_one {Γ : Type u} {Λ : Type v} :
    (equivSum Γ Λ).symm (Sum.inr 1) = .haltL := by unfold equivSum; rfl

@[simp, grind =] theorem equivSum_symm_inr_two {Γ : Type u} {Λ : Type v} :
    (equivSum Γ Λ).symm (Sum.inr 2) = .endMarker := by unfold equivSum; rfl

/-- `PostSym Γ Λ` is finite whenever `Γ` and `Λ` are finite. -/
instance instFintype {Γ : Type u} {Λ : Type v} [Fintype Γ] [Fintype Λ] :
    Fintype (PostSym Γ Λ) :=
  Fintype.ofEquiv ((Γ ⊕ Λ) ⊕ Fin 3) (equivSum Γ Λ).symm

/-- `PostSym Γ Λ` is primitive-codable whenever `Γ` and `Λ` are primitive-codable. -/
instance instPrimcodable {Γ : Type u} {Λ : Type v} [Primcodable Γ] [Primcodable Λ] :
    Primcodable (PostSym Γ Λ) :=
  Primcodable.ofEquiv ((Γ ⊕ Λ) ⊕ Fin 3) (equivSum Γ Λ)

end PostSym

section PostSimulation

variable {Γ : Type u} {Λ : Type v}

private def w2 {A : Type*} (a b : A) : FreeSemigroup A :=
  FreeSemigroup.of a * FreeSemigroup.of b

private def w3 {A : Type*} (a b c : A) : FreeSemigroup A :=
  FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c

private def w4 {A : Type*} (a b c d : A) : FreeSemigroup A :=
  FreeSemigroup.of a * FreeSemigroup.of b * FreeSemigroup.of c * FreeSemigroup.of d

private lemma toList_w2 {A : Type*} (a b : A) : (w2 a b).toList = [a, b] := rfl

private lemma toList_w3 {A : Type*} (a b c : A) : (w3 a b c).toList = [a, b, c] := rfl

private lemma toList_w4 {A : Type*} (a b c d : A) : (w4 a b c d).toList = [a, b, c, d] := rfl

private def postRuleFor [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Inhabited Λ] [DecidableEq Λ]
    (M : Turing.TM0.Machine Γ Λ) (q : Λ) (a : Γ) :
    Finset (FreeSemigroup (PostSym Γ Λ) × FreeSemigroup (PostSym Γ Λ)) :=
  match M q a with
  | some (q', .write b) =>
      {(w2 (.state q) (.sym a), w2 (.state q') (.sym b))}
  | some (q', .move .right) =>
      insert
        (w3 (.state q) (.sym a) .endMarker, w4 (.sym a) (.state q') (.sym default) .endMarker)
        (Finset.univ.image fun c : Γ ↦
          (w3 (.state q) (.sym a) (.sym c), w3 (.sym a) (.state q') (.sym c)))
  | some (q', .move .left) =>
      insert
        (w3 .endMarker (.state q) (.sym a), w4 .endMarker (.state q') (.sym default) (.sym a))
        (Finset.univ.image fun c : Γ ↦
          (w3 (.sym c) (.state q) (.sym a), w3 (.state q') (.sym c) (.sym a)))
  | none =>
      {(w2 (.state q) (.sym a), FreeSemigroup.of .haltR)}

private def postCleanRels (Γ : Type u) (Λ : Type v) [Fintype Γ] [DecidableEq Γ] [DecidableEq Λ] :
    Finset (FreeSemigroup (PostSym Γ Λ) × FreeSemigroup (PostSym Γ Λ)) :=
  insert (w2 .haltR .endMarker, w2 .haltL .endMarker)
    ((Finset.univ.image fun c : Γ ↦ (w2 .haltR (.sym c), FreeSemigroup.of .haltR)) ∪
     (Finset.univ.image fun c : Γ ↦ (w2 (.sym c) .haltL, FreeSemigroup.of .haltL)))

/-- Directed defining relations for Post's two-phase deterministic `TM0` simulation. -/
def postDirRels [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ] [DecidableEq Λ]
    (M : Turing.TM0.Machine Γ Λ) :
    Finset (FreeSemigroup (PostSym Γ Λ) × FreeSemigroup (PostSym Γ Λ)) :=
  (Finset.univ.biUnion fun p : Λ × Γ ↦ postRuleFor M p.1 p.2) ∪ postCleanRels Γ Λ

/-- Symmetrized finite defining relations for Post's `TM0` semigroup presentation. -/
def postSymRels [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ] [DecidableEq Λ]
    (M : Turing.TM0.Machine Γ Λ) :
    Finset (FreeSemigroup (PostSym Γ Λ) × FreeSemigroup (PostSym Γ Λ)) :=
  postDirRels M ∪ (postDirRels M).image Prod.swap

/-- Definitional unfolding of `SemigroupPresentation.postSymRels`. -/
theorem postSymRels_def [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ]
    [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ) :
    postSymRels M = postDirRels M ∪ (postDirRels M).image Prod.swap := by
  unfold postSymRels; rfl

/-- Every pair in `postSymRels M` has its swapped pair in `postSymRels M`. -/
theorem postSymRels_symm [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ]
    [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ) :
    ∀ p ∈ postSymRels M, (p.2, p.1) ∈ postSymRels M := by
  intro p hp
  rw [postSymRels_def, Finset.mem_union, Finset.mem_image] at hp ⊢
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact Or.inr ⟨p, hp, rfl⟩
  · exact Or.inl hq

/-- Initial semigroup word encoding a `TM0` machine starting on `input : List Γ`. -/
def postInitWord [Inhabited Γ] [Inhabited Λ] (input : List Γ) :
    FreeSemigroup (PostSym Γ Λ) :=
  ⟨.endMarker, .state default :: .sym input.headI :: (input.tail.map .sym ++ [.endMarker])⟩

/-- Definitional unfolding of `SemigroupPresentation.postInitWord`. -/
theorem postInitWord_def [Inhabited Γ] [Inhabited Λ] (input : List Γ) :
    postInitWord (Λ := Λ) input =
      ⟨.endMarker,
        .state default :: .sym input.headI :: (input.tail.map .sym ++ [.endMarker])⟩ := by
  unfold postInitWord; rfl

/-- Target halting word `endMarker * haltL * endMarker` of Post's two-phase simulation. -/
def postHaltWord : FreeSemigroup (PostSym Γ Λ) :=
  FreeSemigroup.of .endMarker * FreeSemigroup.of .haltL * FreeSemigroup.of .endMarker

/-- Definitional unfolding of `SemigroupPresentation.postHaltWord`. -/
theorem postHaltWord_def :
    postHaltWord (Γ := Γ) (Λ := Λ) =
      FreeSemigroup.of .endMarker * FreeSemigroup.of .haltL * FreeSemigroup.of .endMarker := by
  unfold postHaltWord; rfl

/-- Encoding an input list into `postInitWord` is primitive recursive. -/
theorem primrec_postInitWord {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
    [Primcodable Γ] [Primcodable Λ] :
    Primrec (postInitWord (Γ := Γ) (Λ := Λ)) := by
  refine (Primrec.of_equiv_iff (PaperLib.FreeSemigroup.equivProdList (PostSym Γ Λ))).1 ?_
  have hsym : Primrec (PostSym.sym (Γ := Γ) (Λ := Λ)) :=
    ((Primrec.of_equiv_symm (e := PostSym.equivSum Γ Λ)).comp
      (Primrec.sumInl.comp Primrec.sumInl)).of_eq fun _ ↦ rfl
  have htail : Primrec (fun l : List Γ ↦ l.tail.map (PostSym.sym (Λ := Λ)) ++ [.endMarker]) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.list_tail (hsym.comp Primrec.snd).to₂)
      (Primrec.const [PostSym.endMarker])
  have hrest : Primrec (fun l : List Γ ↦
      PostSym.state (default : Λ) :: PostSym.sym l.headI ::
        (l.tail.map PostSym.sym ++ [.endMarker])) :=
    Primrec₂.comp Primrec.list_cons (Primrec.const (PostSym.state default))
      (Primrec₂.comp Primrec.list_cons (hsym.comp Primrec.list_headI) htail)
  exact (Primrec.pair (Primrec.const (PostSym.endMarker (Γ := Γ) (Λ := Λ))) hrest).of_eq
    fun _ ↦ by simp [postInitWord_def]

/-! ### 2. Directed Rewriting, Special Words, and Post's Shortest-Path Lemma -/

/-- A single forward rewriting step using a directed rule `(r, s) ∈ postDirRels M`. -/
def IsDirStep [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ] [DecidableEq Λ]
    (M : Turing.TM0.Machine Γ Λ) (u v : FreeSemigroup (PostSym Γ Λ)) : Prop :=
  ∃ (p q : FreeMonoid (PostSym Γ Λ)) (r s : FreeSemigroup (PostSym Γ Λ)),
    (r, s) ∈ postDirRels M ∧
      u.toList = p.toList ++ r.toList ++ q.toList ∧
      v.toList = p.toList ++ s.toList ++ q.toList

/-- Definitional unfolding of `SemigroupPresentation.IsDirStep`. -/
theorem isDirStep_def [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ]
    [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ) (u v : FreeSemigroup (PostSym Γ Λ)) :
    IsDirStep M u v =
      ∃ (p q : FreeMonoid (PostSym Γ Λ)) (r s : FreeSemigroup (PostSym Γ Λ)),
        (r, s) ∈ postDirRels M ∧
          u.toList = p.toList ++ r.toList ++ q.toList ∧
          v.toList = p.toList ++ s.toList ++ q.toList := by
  unfold IsDirStep; rfl

@[simp, grind =]
theorem isDirStep_iff [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ] [Inhabited Λ]
    [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ} {u v : FreeSemigroup (PostSym Γ Λ)} :
    IsDirStep M u v ↔
      ∃ (p q : FreeMonoid (PostSym Γ Λ)) (r s : FreeSemigroup (PostSym Γ Λ)),
        (r, s) ∈ postDirRels M ∧
          u.toList = p.toList ++ r.toList ++ q.toList ∧
          v.toList = p.toList ++ s.toList ++ q.toList := by
  unfold IsDirStep; exact Iff.rfl

/-- A word `w : FreeSemigroup (PostSym Γ Λ)` is a *special word* if it has the form
`endMarker :: u.map .sym ++ [h] ++ v.map .sym ++ [endMarker]` with a unique head symbol `h`
that is either `.state q` with `v ≠ []`, `.haltR`, or `.haltL` with `v = []`. -/
def IsSpecialWord (w : FreeSemigroup (PostSym Γ Λ)) : Prop :=
  ∃ (u v : List Γ) (h : PostSym Γ Λ),
    w.toList = .endMarker :: u.map .sym ++ h :: v.map .sym ++ [.endMarker] ∧
      ((∃ q, h = .state q ∧ v ≠ []) ∨ h = .haltR ∨ (h = .haltL ∧ v = []))

/-- Definitional unfolding of `SemigroupPresentation.IsSpecialWord`. -/
theorem isSpecialWord_def (w : FreeSemigroup (PostSym Γ Λ)) :
    IsSpecialWord w =
      ∃ (u v : List Γ) (h : PostSym Γ Λ),
        w.toList = .endMarker :: u.map .sym ++ h :: v.map .sym ++ [.endMarker] ∧
          ((∃ q, h = .state q ∧ v ≠ []) ∨ h = .haltR ∨ (h = .haltL ∧ v = [])) := by
  unfold IsSpecialWord; rfl

private inductive SpecialCfg (Γ : Type u) (Λ : Type v) : Type max u v
  | run : List Γ → Λ → Γ → List Γ → SpecialCfg Γ Λ
  | cleanR : List Γ → List Γ → SpecialCfg Γ Λ
  | cleanL : List Γ → SpecialCfg Γ Λ

private def specialWord : SpecialCfg Γ Λ → FreeSemigroup (PostSym Γ Λ)
  | .run uRev q a v =>
      ⟨.endMarker, uRev.reverse.map .sym ++ .state q :: .sym a :: v.map .sym ++ [.endMarker]⟩
  | .cleanR uRev v =>
      ⟨.endMarker, uRev.reverse.map .sym ++ .haltR :: v.map .sym ++ [.endMarker]⟩
  | .cleanL uRev =>
      ⟨.endMarker, uRev.reverse.map .sym ++ [.haltL, .endMarker]⟩

private lemma toList_specialWord_run (uRev : List Γ) (q : Λ) (a : Γ) (v : List Γ) :
    (specialWord (.run uRev q a v)).toList =
      (.endMarker :: uRev.reverse.map .sym) ++ .state q :: (.sym a :: v.map .sym ++ [.endMarker]) :=
  by simp [specialWord, FreeSemigroup.toList_def, List.append_assoc]

private lemma toList_specialWord_cleanR (uRev v : List Γ) :
    (specialWord (.cleanR uRev v : SpecialCfg Γ Λ)).toList =
      (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) := by
  simp [specialWord, FreeSemigroup.toList_def, List.append_assoc]

private lemma toList_specialWord_cleanL (uRev : List Γ) :
    (specialWord (.cleanL uRev : SpecialCfg Γ Λ)).toList =
      (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] := by
  simp [specialWord, FreeSemigroup.toList_def]

private lemma isSpecialWord_iff_exists_specialCfg (w : FreeSemigroup (PostSym Γ Λ)) :
    IsSpecialWord w ↔ ∃ c : SpecialCfg Γ Λ, w = specialWord c := by
  constructor
  · rintro ⟨u, v, h, hw, (⟨q, rfl, hv⟩ | rfl | ⟨rfl, rfl⟩)⟩
    · rcases v with _ | ⟨a, v'⟩
      · exact (hv rfl).elim
      · refine ⟨.run u.reverse q a v', FreeSemigroup.toList_injective ?_⟩
        simpa [toList_specialWord_run, List.append_assoc] using hw
    · refine ⟨.cleanR u.reverse v, FreeSemigroup.toList_injective ?_⟩
      simpa [toList_specialWord_cleanR, List.append_assoc] using hw
    · refine ⟨.cleanL u.reverse, FreeSemigroup.toList_injective ?_⟩
      simpa [toList_specialWord_cleanL, List.append_assoc] using hw
  · rintro ⟨c, rfl⟩
    cases c with
    | run uRev q a v =>
      exact ⟨uRev.reverse, a :: v, .state q, by
        simp [toList_specialWord_run, List.append_assoc], Or.inl ⟨q, rfl, List.cons_ne_nil _ _⟩⟩
    | cleanR uRev v =>
      exact ⟨uRev.reverse, v, .haltR, by
        simp [toList_specialWord_cleanR, List.append_assoc], Or.inr (Or.inl rfl)⟩
    | cleanL uRev =>
      exact ⟨uRev.reverse, [], .haltL, by
        simp [toList_specialWord_cleanL, List.append_assoc], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma postInitWord_eq_specialWord [Inhabited Γ] [Inhabited Λ] (input : List Γ) :
    postInitWord (Λ := Λ) input = specialWord (.run [] default input.headI input.tail) := by
  unfold postInitWord specialWord; simp

private lemma postHaltWord_eq_specialWord :
    postHaltWord (Γ := Γ) (Λ := Λ) = specialWord (.cleanL []) := by
  apply FreeSemigroup.toList_injective
  simp [postHaltWord_def, toList_specialWord_cleanL, FreeSemigroup.toList_mul,
    FreeSemigroup.toList_of]

/-- Every initial word `postInitWord input` is a special word. -/
theorem isSpecialWord_postInitWord [Inhabited Γ] [Inhabited Λ] (input : List Γ) :
    IsSpecialWord (postInitWord (Λ := Λ) input) :=
  (isSpecialWord_iff_exists_specialCfg _).2 ⟨_, postInitWord_eq_specialWord input⟩

/-- The target halting word `postHaltWord` is a special word. -/
theorem isSpecialWord_postHaltWord : IsSpecialWord (postHaltWord (Γ := Γ) (Λ := Λ)) :=
  (isSpecialWord_iff_exists_specialCfg _).2 ⟨_, postHaltWord_eq_specialWord⟩

private def IsHead : PostSym Γ Λ → Prop
  | .state _ => True
  | .haltR => True
  | .haltL => True
  | .sym _ => False
  | .endMarker => False

private lemma not_isHead_left (u : List Γ) :
    ∀ x ∈ (.endMarker :: u.map (PostSym.sym (Λ := Λ))), ¬ IsHead x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact id
  · rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    exact id

private lemma not_isHead_right (v : List Γ) :
    ∀ x ∈ (v.map (PostSym.sym (Λ := Λ)) ++ [.endMarker]), ¬ IsHead x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    exact id
  · rcases List.mem_singleton.1 hx with rfl
    exact id

private lemma list_split_unique_head {α : Type*} {P : α → Prop}
    {L₁ R₁ L₂ R₂ : List α} {x₁ x₂ : α}
    (hEq : L₁ ++ x₁ :: R₁ = L₂ ++ x₂ :: R₂)
    (hL : ∀ a ∈ L₁, ¬ P a) (hR : ∀ a ∈ R₁, ¬ P a) (hx₂ : P x₂) :
    L₁ = L₂ ∧ x₁ = x₂ ∧ R₁ = R₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (L₁ ++ x₁ :: R₁)[L₂.length]'(by
          rw [hEq, List.length_append, List.length_cons]; omega) = x₂ := by
        simp [hEq]
      have hmem : x₂ ∈ R₁ := by
        rw [← hget, List.getElem_append_right (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, L₂.length - L₁.length = k + 1 :=
          ⟨L₂.length - L₁.length - 1, by omega⟩
        simp only [hk, List.getElem_cons_succ]
        exact List.getElem_mem _
      exact hR x₂ hmem hx₂
    · have hget : (L₁ ++ x₁ :: R₁)[L₂.length]'(by
          rw [hEq, List.length_append, List.length_cons]; omega) = x₂ := by
        simp [hEq]
      have hmem : x₂ ∈ L₁ := by
        rw [← hget, List.getElem_append_left hgt]
        exact List.getElem_mem _
      exact hL x₂ hmem hx₂
  have hpair := List.append_inj hEq hlen
  exact ⟨hpair.1, (List.cons.inj hpair.2).1, (List.cons.inj hpair.2).2⟩

private lemma split_left_sym {p : List (PostSym Γ Λ)} {uRev : List Γ} {c : Γ}
    (h : .endMarker :: uRev.reverse.map .sym = p ++ [.sym c]) :
    ∃ uRev', uRev = c :: uRev' ∧ p = .endMarker :: uRev'.reverse.map .sym := by
  cases uRev with
  | nil =>
    cases p with
    | nil => simp at h
    | cons a p' =>
      have := congrArg List.length h
      simp at this
  | cons c' uRev' =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    have hpair := List.append_inj_right' h rfl
    have hleft := List.append_inj_left' h rfl
    have hc : c' = c := by simpa using hpair
    exact ⟨uRev', hc ▸ rfl, hleft.symm⟩

private lemma split_left_end {p : List (PostSym Γ Λ)} {uRev : List Γ}
    (h : .endMarker :: uRev.reverse.map .sym = p ++ [.endMarker]) :
    uRev = [] ∧ p = [] := by
  cases uRev with
  | nil =>
    cases p with
    | nil => exact ⟨rfl, rfl⟩
    | cons a p' =>
      have := congrArg List.length h
      simp at this
  | cons c uRev' =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    have hpair := List.append_inj_right' h rfl
    simp at hpair

private lemma split_right_sym {q : List (PostSym Γ Λ)} {v : List Γ} {a : Γ}
    (h : v.map .sym ++ [.endMarker] = .sym a :: q) :
    ∃ v', v = a :: v' ∧ q = v'.map .sym ++ [.endMarker] := by
  cases v with
  | nil => simp at h
  | cons a' v' =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq, PostSym.sym.injEq] at h
    exact ⟨v', h.1 ▸ rfl, h.2.symm⟩

private lemma split_right_end {q : List (PostSym Γ Λ)} {v : List Γ}
    (h : v.map .sym ++ [.endMarker] = .endMarker :: q) :
    v = [] ∧ q = [] := by
  cases v with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h.symm⟩
  | cons a v' => simp at h

private inductive IsPostDirRule [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) :
    FreeSemigroup (PostSym Γ Λ) → FreeSemigroup (PostSym Γ Λ) → Prop
  | write (q q' : Λ) (a b : Γ) (h : M q a = some (q', .write b)) :
      IsPostDirRule M (w2 (.state q) (.sym a)) (w2 (.state q') (.sym b))
  | moveRight (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .right)) :
      IsPostDirRule M (w3 (.state q) (.sym a) (.sym c)) (w3 (.sym a) (.state q') (.sym c))
  | moveRightEnd (q q' : Λ) (a : Γ) (h : M q a = some (q', .move .right)) :
      IsPostDirRule M
        (w3 (.state q) (.sym a) .endMarker) (w4 (.sym a) (.state q') (.sym default) .endMarker)
  | moveLeft (q q' : Λ) (a c : Γ) (h : M q a = some (q', .move .left)) :
      IsPostDirRule M (w3 (.sym c) (.state q) (.sym a)) (w3 (.state q') (.sym c) (.sym a))
  | moveLeftEnd (q q' : Λ) (a : Γ) (h : M q a = some (q', .move .left)) :
      IsPostDirRule M
        (w3 .endMarker (.state q) (.sym a)) (w4 .endMarker (.state q') (.sym default) (.sym a))
  | halt (q : Λ) (a : Γ) (h : M q a = none) :
      IsPostDirRule M (w2 (.state q) (.sym a)) (FreeSemigroup.of .haltR)
  | cleanR (c : Γ) :
      IsPostDirRule M (w2 .haltR (.sym c)) (FreeSemigroup.of .haltR)
  | cleanTurn :
      IsPostDirRule M (w2 .haltR .endMarker) (w2 .haltL .endMarker)
  | cleanL (c : Γ) :
      IsPostDirRule M (w2 (.sym c) .haltL) (FreeSemigroup.of .haltL)

private lemma mem_postDirRels_iff [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ]
    [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {r s : FreeSemigroup (PostSym Γ Λ)} :
    (r, s) ∈ postDirRels M ↔ IsPostDirRule M r s := by
  constructor
  · intro h
    simp only [postDirRels, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    rcases h with ⟨⟨q, a⟩, hqa⟩ | hcl
    · simp only [postRuleFor] at hqa
      rcases hm : M q a with _ | ⟨q', st⟩
      · rw [hm] at hqa
        rcases Finset.mem_singleton.1 hqa with hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .halt q a hm
      · cases st with
        | write b =>
          rw [hm] at hqa
          rcases Prod.mk.inj (Finset.mem_singleton.1 hqa) with ⟨rfl, rfl⟩
          exact .write q q' a b hm
        | move d =>
          cases d with
          | right =>
            rw [hm] at hqa
            rcases Finset.mem_insert.1 hqa with hEq | himg
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact .moveRightEnd q q' a hm
            · rcases Finset.mem_image.1 himg with ⟨c, _, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact .moveRight q q' a c hm
          | left =>
            rw [hm] at hqa
            rcases Finset.mem_insert.1 hqa with hEq | himg
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact .moveLeftEnd q q' a hm
            · rcases Finset.mem_image.1 himg with ⟨c, _, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact .moveLeft q q' a c hm
    · simp only [postCleanRels, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hcl
      rcases hcl with hEq | ⟨c, hEq⟩ | ⟨c, hEq⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .cleanTurn
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .cleanR c
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact .cleanL c
  · intro h
    simp only [postDirRels, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    cases h with
    | write q q' a b hm =>
      exact Or.inl ⟨(q, a), by simp [postRuleFor, hm]⟩
    | moveRight q q' a c hm =>
      exact Or.inl ⟨(q, a), by
        simp only [postRuleFor, hm, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨c, rfl⟩⟩
    | moveRightEnd q q' a hm =>
      exact Or.inl ⟨(q, a), by simp [postRuleFor, hm]⟩
    | moveLeft q q' a c hm =>
      exact Or.inl ⟨(q, a), by
        simp only [postRuleFor, hm, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨c, rfl⟩⟩
    | moveLeftEnd q q' a hm =>
      exact Or.inl ⟨(q, a), by simp [postRuleFor, hm]⟩
    | halt q a hm =>
      exact Or.inl ⟨(q, a), by simp [postRuleFor, hm]⟩
    | cleanR c =>
      exact Or.inr (by simp [postCleanRels])
    | cleanTurn =>
      exact Or.inr (by simp [postCleanRels])
    | cleanL c =>
      exact Or.inr (by simp [postCleanRels])

private def postNext [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) :
    SpecialCfg Γ Λ → Option (SpecialCfg Γ Λ)
  | .run uRev q a v =>
      match M q a with
      | some (q', .write b) => some (.run uRev q' b v)
      | some (q', .move .right) =>
          match v with
          | c :: v' => some (.run (a :: uRev) q' c v')
          | [] => some (.run (a :: uRev) q' default [])
      | some (q', .move .left) =>
          match uRev with
          | c :: uRev' => some (.run uRev' q' c (a :: v))
          | [] => some (.run [] q' default (a :: v))
      | none => some (.cleanR uRev v)
  | .cleanR uRev v =>
      match v with
      | _ :: v' => some (.cleanR uRev v')
      | [] => some (.cleanL uRev)
  | .cleanL uRev =>
      match uRev with
      | _ :: uRev' => some (.cleanL uRev')
      | [] => none

private lemma isDirStep_of_rule [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ]
    [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {u v r s : FreeSemigroup (PostSym Γ Λ)} (p q : List (PostSym Γ Λ))
    (hr : IsPostDirRule M r s)
    (hu : u.toList = p ++ r.toList ++ q) (hv : v.toList = p ++ s.toList ++ q) :
    IsDirStep M u v :=
  ⟨FreeMonoid.ofList p, FreeMonoid.ofList q, r, s, mem_postDirRels_iff.2 hr, hu, hv⟩

private lemma isDirStep_specialWord_of_postNext [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {c c' : SpecialCfg Γ Λ} (h : postNext M c = some c') :
    IsDirStep M (specialWord c) (specialWord c') := by
  cases c with
  | run uRev q a v =>
    simp only [postNext] at h
    rcases hm : M q a with _ | ⟨q', st⟩
    · rw [hm] at h; cases h
      exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym) (v.map .sym ++ [.endMarker])
        (.halt q a hm)
        (by simp [toList_specialWord_run, toList_w2, List.append_assoc])
        (by simp [toList_specialWord_cleanR, FreeSemigroup.toList_of, List.append_assoc])
    · cases st with
      | write b =>
        rw [hm] at h; cases h
        exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym) (v.map .sym ++ [.endMarker])
          (.write q q' a b hm)
          (by simp [toList_specialWord_run, toList_w2, List.append_assoc])
          (by simp [toList_specialWord_run, toList_w2, List.append_assoc])
      | move d =>
        cases d with
        | right =>
          cases v with
          | nil =>
            rw [hm] at h; cases h
            exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym) []
              (.moveRightEnd q q' a hm)
              (by simp [toList_specialWord_run, toList_w3])
              (by simp [toList_specialWord_run, toList_w4])
          | cons c v' =>
            rw [hm] at h; cases h
            exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym)
              (v'.map .sym ++ [.endMarker])
              (.moveRight q q' a c hm)
              (by simp [toList_specialWord_run, toList_w3])
              (by simp [toList_specialWord_run, toList_w3])
        | left =>
          cases uRev with
          | nil =>
            rw [hm] at h; cases h
            exact isDirStep_of_rule [] (v.map .sym ++ [.endMarker])
              (.moveLeftEnd q q' a hm)
              (by simp [toList_specialWord_run, toList_w3])
              (by simp [toList_specialWord_run, toList_w4])
          | cons c uRev' =>
            rw [hm] at h; cases h
            exact isDirStep_of_rule (.endMarker :: uRev'.reverse.map .sym)
              (v.map .sym ++ [.endMarker])
              (.moveLeft q q' a c hm)
              (by simp [toList_specialWord_run, toList_w3])
              (by simp [toList_specialWord_run, toList_w3])
  | cleanR uRev v =>
    cases v with
    | nil =>
      simp only [postNext, Option.some.injEq] at h; subst h
      exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym) []
        .cleanTurn
        (by simp [toList_specialWord_cleanR, toList_w2])
        (by simp [toList_specialWord_cleanL, toList_w2])
    | cons c v' =>
      simp only [postNext, Option.some.injEq] at h; subst h
      exact isDirStep_of_rule (.endMarker :: uRev.reverse.map .sym) (v'.map .sym ++ [.endMarker])
        (.cleanR c)
        (by simp [toList_specialWord_cleanR, toList_w2])
        (by simp [toList_specialWord_cleanR, FreeSemigroup.toList_of, List.append_assoc])
  | cleanL uRev =>
    cases uRev with
    | nil => simp [postNext] at h
    | cons c uRev' =>
      simp only [postNext, Option.some.injEq] at h; subst h
      exact isDirStep_of_rule (.endMarker :: uRev'.reverse.map .sym) [.endMarker]
        (.cleanL c)
        (by simp [toList_specialWord_cleanL, toList_w2])
        (by simp [toList_specialWord_cleanL, FreeSemigroup.toList_of, List.append_assoc])

private lemma postNext_of_isDirStep_specialWord [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {c : SpecialCfg Γ Λ} {w : FreeSemigroup (PostSym Γ Λ)}
    (h : IsDirStep M (specialWord c) w) :
    ∃ c', postNext M c = some c' ∧ w = specialWord c' := by
  rcases h with ⟨p, q, r, s, hrs, hu, hv⟩
  have hrule := mem_postDirRels_iff.1 hrs
  cases c with
  | run uRev st a v =>
    rw [toList_specialWord_run] at hu
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR : ∀ x ∈ (.sym a :: v.map (PostSym.sym (Λ := Λ)) ++ [.endMarker]), ¬ IsHead x := by
      simpa [List.map_cons] using not_isHead_right (Λ := Λ) (a :: v)
    cases hrule with
    | write q₁ q' a₁ b hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      refine ⟨.run uRev q' b v, by simp [postNext, hm], FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, ← hq', toList_specialWord_run]
    | moveRight q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      rcases split_right_sym hq' with ⟨v', rfl, hq''⟩
      refine ⟨.run (a :: uRev) q' c₁ v', by simp [postNext, hm], FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, hq'', toList_specialWord_run, List.append_assoc]
    | moveRightEnd q₁ q' a₁ hm =>
      simp only [toList_w3, toList_w4, List.append_assoc, List.cons_append, List.nil_append]
        at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      rcases split_right_end hq' with ⟨rfl, hq''⟩
      refine ⟨.run (a :: uRev) q' default [], by simp [postNext, hm],
        FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, hq'', toList_specialWord_run, List.append_assoc]
    | moveLeft q₁ q' a₁ c₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym a :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym c₁]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      rcases split_left_sym hp with ⟨uRev', rfl, hp'⟩
      refine ⟨.run uRev' q' c₁ (a :: v), by simp [postNext, hm], FreeSemigroup.toList_injective ?_⟩
      simp [hv, toList_w3, hp', ← hq', toList_specialWord_run, List.append_assoc]
    | moveLeftEnd q₁ q' a₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym a :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.endMarker]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      rcases split_left_end hp with ⟨rfl, hp'⟩
      refine ⟨.run [] q' default (a :: v), by simp [postNext, hm],
        FreeSemigroup.toList_injective ?_⟩
      simp [hv, toList_w4, hp', ← hq', toList_specialWord_run]
    | halt q₁ a₁ hm =>
      simp only [toList_w2, FreeSemigroup.toList_of, List.append_assoc, List.cons_append,
        List.nil_append] at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨ha, hq'⟩
      cases ha
      refine ⟨.cleanR uRev v, by simp [postNext, hm], FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, ← hq', toList_specialWord_cleanR]
    | cleanR c₁ =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanL c₁ =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym a :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym c₁]) ++ .haltL :: q.toList := by
        simpa [toList_w2, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
  | cleanR uRev v =>
    rw [toList_specialWord_cleanR] at hu
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR := not_isHead_right (Λ := Λ) v
    cases hrule with
    | write q₁ q' a₁ b hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveRight q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveRightEnd q₁ q' a₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveLeft q₁ q' a₁ c₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym c₁]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
    | moveLeftEnd q₁ q' a₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.endMarker]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
    | halt q₁ a₁ hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanR c₁ =>
      simp only [toList_w2, FreeSemigroup.toList_of, List.append_assoc, List.cons_append,
        List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      rcases split_right_sym hq with ⟨v', rfl, hq'⟩
      refine ⟨.cleanR uRev v', by simp [postNext], FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, hq', toList_specialWord_cleanR]
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hu hL hR (by trivial)
      rcases split_right_end hq with ⟨rfl, hq'⟩
      refine ⟨.cleanL uRev, by simp [postNext], FreeSemigroup.toList_injective ?_⟩
      simp [hv, ← hp, hq', toList_specialWord_cleanL]
    | cleanL c₁ =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym c₁]) ++ .haltL :: q.toList := by
        simpa [toList_w2, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
  | cleanL uRev =>
    rw [toList_specialWord_cleanL] at hu
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR : ∀ x ∈ ([PostSym.endMarker] : List (PostSym Γ Λ)), ¬ IsHead x := by
      simpa using not_isHead_right (Γ := Γ) (Λ := Λ) []
    cases hrule with
    | write q₁ q' a₁ b hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveRight q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveRightEnd q₁ q' a₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | moveLeft q₁ q' a₁ c₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.sym c₁]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
    | moveLeftEnd q₁ q' a₁ hm =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.endMarker]) ++ .state q₁ :: (.sym a₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu' hL hR (by trivial)
      cases hst
    | halt q₁ a₁ hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanR c₁ =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu
      have ⟨_, hst, _⟩ := list_split_unique_head hu hL hR (by trivial)
      cases hst
    | cleanL c₁ =>
      have hu' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.sym c₁]) ++ .haltL :: q.toList := by
        simpa [toList_w2, List.append_assoc] using hu
      have ⟨hp, _, hq⟩ := list_split_unique_head hu' hL hR (by trivial)
      rcases split_left_sym hp with ⟨uRev', rfl, hp'⟩
      refine ⟨.cleanL uRev', by simp [postNext], FreeSemigroup.toList_injective ?_⟩
      simp [hv, FreeSemigroup.toList_of, hp', ← hq, toList_specialWord_cleanL, List.append_assoc]

private lemma isDirStep_specialWord_iff [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ]
    [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {c : SpecialCfg Γ Λ} {w : FreeSemigroup (PostSym Γ Λ)} :
    IsDirStep M (specialWord c) w ↔ ∃ c', postNext M c = some c' ∧ w = specialWord c' :=
  ⟨postNext_of_isDirStep_specialWord, fun ⟨_, hc', hw⟩ ↦ hw ▸ isDirStep_specialWord_of_postNext hc'⟩

private lemma exists_specialCfg_of_isDirStep_right [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {w : FreeSemigroup (PostSym Γ Λ)} {c' : SpecialCfg Γ Λ}
    (h : IsDirStep M w (specialWord c')) :
    ∃ c : SpecialCfg Γ Λ, w = specialWord c := by
  rcases h with ⟨p, q, r, s, hrs, hu, hv⟩
  have hrule := mem_postDirRels_iff.1 hrs
  cases c' with
  | run uRev st b v =>
    rw [toList_specialWord_run] at hv
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR : ∀ x ∈ (.sym b :: v.map (PostSym.sym (Λ := Λ)) ++ [.endMarker]), ¬ IsHead x := by
      simpa [List.map_cons] using not_isHead_right (Λ := Λ) (b :: v)
    cases hrule with
    | write q₁ q' a₁ b₁ hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨hb, hq'⟩
      cases hb
      refine ⟨.run uRev q₁ a₁ v, FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, ← hq', toList_specialWord_run]
    | moveRight q₁ q' a₁ c₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym b :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym c₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨hc, hq'⟩
      cases hc
      rcases split_left_sym hp with ⟨uRev', rfl, hp'⟩
      refine ⟨.run uRev' q₁ a₁ (b :: v), FreeSemigroup.toList_injective ?_⟩
      simp [hu, toList_w3, hp', ← hq', toList_specialWord_run, List.append_assoc]
    | moveRightEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym b :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym default :: .endMarker :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨_, hq'⟩
      rcases split_right_end hq' with ⟨rfl, hq''⟩
      rcases split_left_sym hp with ⟨uRev', rfl, hp'⟩
      refine ⟨.run uRev' q₁ a₁ [], FreeSemigroup.toList_injective ?_⟩
      simp [hu, toList_w3, hp', hq'', toList_specialWord_run]
    | moveLeft q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨hc, hq'⟩
      cases hc
      rcases split_right_sym hq' with ⟨v', rfl, hq''⟩
      refine ⟨.run (b :: uRev) q₁ a₁ v', FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, hq'', toList_specialWord_run, List.append_assoc]
    | moveLeftEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++
          .state st :: (.sym b :: v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.endMarker]) ++ .state q' :: (.sym default :: .sym a₁ :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨hp, hst, hq⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
      rcases List.cons.inj hq with ⟨_, hq'⟩
      rcases split_right_sym hq' with ⟨v', rfl, hq''⟩
      rcases split_left_end hp with ⟨rfl, hp'⟩
      refine ⟨.run [] q₁ a₁ v', FreeSemigroup.toList_injective ?_⟩
      simp [hu, toList_w3, hp', hq'', toList_specialWord_run]
    | halt q₁ a₁ hm =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanR c₁ =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanL c₁ =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
  | cleanR uRev v =>
    rw [toList_specialWord_cleanR] at hv
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR := not_isHead_right (Λ := Λ) v
    cases hrule with
    | write q₁ q' a₁ b₁ hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | moveRight q₁ q' a₁ c₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym c₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | moveRightEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym default :: .endMarker :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | moveLeft q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | moveLeftEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltR :: (v.map .sym ++ [.endMarker]) =
          (p.toList ++ [.endMarker]) ++ .state q' :: (.sym default :: .sym a₁ :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | halt q₁ a₁ hm =>
      simp only [toList_w2, FreeSemigroup.toList_of, List.append_assoc, List.cons_append,
        List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      refine ⟨.run uRev q₁ a₁ v, FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, ← hq, toList_specialWord_run]
    | cleanR c₁ =>
      simp only [toList_w2, FreeSemigroup.toList_of, List.append_assoc, List.cons_append,
        List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      refine ⟨.cleanR uRev (c₁ :: v), FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, ← hq, toList_specialWord_cleanR]
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanL c₁ =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
  | cleanL uRev =>
    rw [toList_specialWord_cleanL] at hv
    have hL := not_isHead_left (Λ := Λ) uRev.reverse
    have hR : ∀ x ∈ ([PostSym.endMarker] : List (PostSym Γ Λ)), ¬ IsHead x := by
      simpa using not_isHead_right (Γ := Γ) (Λ := Λ) []
    cases hrule with
    | write q₁ q' a₁ b₁ hm =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | moveRight q₁ q' a₁ c₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym c₁ :: q.toList) := by
        simpa [toList_w3, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | moveRightEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.sym a₁]) ++ .state q' :: (.sym default :: .endMarker :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | moveLeft q₁ q' a₁ c₁ hm =>
      simp only [toList_w3, List.append_assoc, List.cons_append, List.nil_append] at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | moveLeftEnd q₁ q' a₁ hm =>
      have hv' : (.endMarker :: uRev.reverse.map .sym) ++ .haltL :: [.endMarker] =
          (p.toList ++ [.endMarker]) ++ .state q' :: (.sym default :: .sym a₁ :: q.toList) := by
        simpa [toList_w4, List.append_assoc] using hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv' hL hR (by trivial)
      cases hst
    | halt q₁ a₁ hm =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanR c₁ =>
      simp only [FreeSemigroup.toList_of, List.append_assoc, List.cons_append, List.nil_append]
        at hv
      have ⟨_, hst, _⟩ := list_split_unique_head hv hL hR (by trivial)
      cases hst
    | cleanTurn =>
      simp only [toList_w2, List.append_assoc, List.cons_append, List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      rcases List.cons.inj hq with ⟨_, hq'⟩
      refine ⟨.cleanR uRev [], FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, ← hq', toList_specialWord_cleanR]
    | cleanL c₁ =>
      simp only [toList_w2, FreeSemigroup.toList_of, List.append_assoc, List.cons_append,
        List.nil_append] at hu hv
      have ⟨hp, _, hq⟩ := list_split_unique_head hv hL hR (by trivial)
      refine ⟨.cleanL (c₁ :: uRev), FreeSemigroup.toList_injective ?_⟩
      simp [hu, ← hp, ← hq, toList_specialWord_cleanL, List.append_assoc]

/-- Forward directed rewriting is deterministic on special words. -/
theorem IsDirStep.deterministic_of_isSpecialWord [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {w w₁ w₂ : FreeSemigroup (PostSym Γ Λ)} (hw : IsSpecialWord w)
    (h₁ : IsDirStep M w w₁) (h₂ : IsDirStep M w w₂) : w₁ = w₂ := by
  rcases (isSpecialWord_iff_exists_specialCfg w).1 hw with ⟨c, rfl⟩
  rcases isDirStep_specialWord_iff.1 h₁ with ⟨c₁, hc₁, rfl⟩
  rcases isDirStep_specialWord_iff.1 h₂ with ⟨c₂, hc₂, rfl⟩
  rw [hc₁] at hc₂
  cases Option.some.inj hc₂
  rfl

/-- The target halting word `postHaltWord` has no outgoing forward rewriting step. -/
theorem not_isDirStep_postHaltWord [Fintype Γ] [Inhabited Γ] [DecidableEq Γ] [Fintype Λ]
    [Inhabited Λ] [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ)
    (w : FreeSemigroup (PostSym Γ Λ)) : ¬ IsDirStep M postHaltWord w := by
  rw [postHaltWord_eq_specialWord, isDirStep_specialWord_iff]
  rintro ⟨c', hc', _⟩
  simp [postNext] at hc'

private lemma isElementaryStep_postSymRels_iff [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {u v : FreeSemigroup (PostSym Γ Λ)} :
    IsElementaryStep (postSymRels M : Set _) u v ↔ IsDirStep M u v ∨ IsDirStep M v u := by
  constructor
  · rintro ⟨p, q, r, s, hrs, hu, hv⟩
    have hdir : (r, s) ∈ postDirRels M ∨ (s, r) ∈ postDirRels M := by
      simp only [symmMem_iff, SetLike.mem_coe, postSymRels_def, Finset.mem_union,
        Finset.mem_image] at hrs
      rcases hrs with (h | ⟨⟨a, b⟩, hab, hEq⟩) | (h | ⟨⟨a, b⟩, hab, hEq⟩)
      · exact Or.inl h
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact Or.inr hab
      · exact Or.inr h
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact Or.inl hab
    rcases hdir with h | h
    · exact Or.inl ⟨p, q, r, s, h, hu, hv⟩
    · exact Or.inr ⟨p, q, s, r, h, hv, hu⟩
  · rintro (⟨p, q, r, s, h, hu, hv⟩ | ⟨p, q, r, s, h, hv, hu⟩)
    · exact ⟨p, q, r, s, Or.inl (Finset.mem_union_left _ h), hu, hv⟩
    · exact ⟨p, q, s, r, Or.inr (Finset.mem_union_left _ h), hu, hv⟩

private lemma isSpecialWord_of_isElementaryStep_postSymRels [Fintype Γ] [Inhabited Γ]
    [DecidableEq Γ] [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {u v : FreeSemigroup (PostSym Γ Λ)} (hu : IsSpecialWord u)
    (hstep : IsElementaryStep (postSymRels M : Set _) u v) : IsSpecialWord v := by
  rcases (isSpecialWord_iff_exists_specialCfg u).1 hu with ⟨c, rfl⟩
  rcases isElementaryStep_postSymRels_iff.1 hstep with hfwd | hbwd
  · rcases isDirStep_specialWord_iff.1 hfwd with ⟨c', _, rfl⟩
    exact (isSpecialWord_iff_exists_specialCfg _).2 ⟨c', rfl⟩
  · rcases exists_specialCfg_of_isDirStep_right hbwd with ⟨c', rfl⟩
    exact (isSpecialWord_iff_exists_specialCfg _).2 ⟨c', rfl⟩

/-- **Post's Shortest-Path Lemma**: from any special word `w`, congruence to `postHaltWord` modulo
the symmetric presentation `postSymRels M` holds if and only if `postHaltWord` is reachable from
`w` by forward directed rewriting steps `IsDirStep M`. -/
theorem con_postSymRels_iff_reflTransGen_isDirStep [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    {w : FreeSemigroup (PostSym Γ Λ)} (hw : IsSpecialWord w) :
    SemigroupPresentation.con (postSymRels M : Set _) w postHaltWord ↔
      Relation.ReflTransGen (IsDirStep M) w postHaltWord := by
  constructor
  · intro hcon
    rcases con_iff_exists_elementarySeq.1 hcon with ⟨n, seq, h0, hn, hsteps⟩
    suffices haux : ∀ n : ℕ, ∀ seq : Fin (n + 1) → FreeSemigroup (PostSym Γ Λ),
        IsSpecialWord (seq 0) → seq (Fin.last n) = postHaltWord →
        (∀ i : Fin n, IsElementaryStep (postSymRels M : Set _) (seq i.castSucc) (seq i.succ)) →
        Relation.ReflTransGen (IsDirStep M) (seq 0) postHaltWord by
      simpa [h0] using haux n seq (h0.symm ▸ hw) hn hsteps
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro seq hseq0 hseqm hst
      classical
      have hspec : ∀ k : Fin (m + 1), IsSpecialWord (seq k) := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact hseq0
        | succ k ihk =>
          exact isSpecialWord_of_isElementaryStep_postSymRels (ihk (by omega))
            (hst ⟨k, by omega⟩)
      by_cases hall : ∀ i : Fin m, IsDirStep M (seq i.castSucc) (seq i.succ)
      · have hreach : ∀ k : ℕ, (hk : k ≤ m) →
            Relation.ReflTransGen (IsDirStep M) (seq 0) (seq ⟨k, Nat.lt_succ_of_le hk⟩) := by
          intro k
          induction k with
          | zero => intro _; exact .refl
          | succ k ihk =>
            intro hk
            exact (ihk (Nat.le_of_succ_le hk)).tail (hall ⟨k, hk⟩)
        rw [← hseqm]; exact hreach m le_rfl
      · push Not at hall
        let bad : Finset (Fin m) :=
          Finset.univ.filter fun i : Fin m ↦ ¬ IsDirStep M (seq i.castSucc) (seq i.succ)
        have hbad_ne : bad.Nonempty := by
          rcases hall with ⟨i, hi⟩
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ : Fin m := bad.max' hbad_ne
        have hi₀_mem : i₀ ∈ bad := Finset.max'_mem bad hbad_ne
        have hi₀_not_fwd : ¬ IsDirStep M (seq i₀.castSucc) (seq i₀.succ) :=
          (Finset.mem_filter.1 hi₀_mem).2
        have hi₀_bwd : IsDirStep M (seq i₀.succ) (seq i₀.castSucc) :=
          (isElementaryStep_postSymRels_iff.1 (hst i₀)).resolve_left hi₀_not_fwd
        have hi₀_lt : i₀.1 + 1 < m := by
          by_contra hge
          have heq : i₀.succ = Fin.last m := by
            ext; simp [Fin.succ, Fin.last]; omega
          rw [heq, hseqm] at hi₀_bwd
          exact not_isDirStep_postHaltWord M _ hi₀_bwd
        let i₁ : Fin m := ⟨i₀.1 + 1, hi₀_lt⟩
        have hi₁_fwd : IsDirStep M (seq i₁.castSucc) (seq i₁.succ) := by
          by_contra hnot
          have hmem : i₁ ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hnot⟩
          have hle : i₁ ≤ i₀ := Finset.le_max' bad i₁ hmem
          exact absurd hle (not_le_of_gt (show i₀ < i₁ from Nat.lt_succ_self i₀.1))
        have hi₁_cast : i₁.castSucc = i₀.succ := by
          ext; rfl
        have hdet : seq i₀.castSucc = seq i₁.succ :=
          IsDirStep.deterministic_of_isSpecialWord (hspec i₀.succ) hi₀_bwd
            (hi₁_cast ▸ hi₁_fwd)
        let seq' : Fin (m - 2 + 1) → FreeSemigroup (PostSym Γ Λ) := fun j ↦
          if hj : j.1 ≤ i₀.1 then seq ⟨j.1, by omega⟩ else seq ⟨j.1 + 2, by omega⟩
        have hseq'0 : seq' 0 = seq 0 := by
          simp [seq']
        have hseq'last : seq' (Fin.last (m - 2)) = postHaltWord := by
          simp only [seq', Fin.val_last]
          split_ifs with hj
          · have hEq : i₀.1 = m - 2 := by omega
            have h1 : (⟨m - 2, by omega⟩ : Fin (m + 1)) = i₀.castSucc := by
              ext; simp [hEq]
            have h2 : i₁.succ = Fin.last m := by
              ext; simp [i₁, Fin.succ, Fin.last]; omega
            rw [h1, hdet, h2, hseqm]
          · have h2 : (⟨m - 2 + 2, by omega⟩ : Fin (m + 1)) = Fin.last m := by
              ext; simp [Fin.last]; omega
            rw [h2, hseqm]
        have hseq'st : ∀ j : Fin (m - 2),
            IsElementaryStep (postSymRels M : Set _) (seq' j.castSucc) (seq' j.succ) := by
          intro j
          simp only [seq', Fin.val_castSucc, Fin.val_succ]
          by_cases h1 : j.1 + 1 ≤ i₀.1
          · have h0 : j.1 ≤ i₀.1 := by omega
            simp only [h0, h1, ↓reduceDIte]
            exact hst ⟨j.1, by omega⟩
          · by_cases h0 : j.1 ≤ i₀.1
            · have hEq : j.1 = i₀.1 := by omega
              simp only [h0, h1, ↓reduceDIte]
              have hleft : (⟨j.1, by omega⟩ : Fin (m + 1)) = i₀.castSucc := by
                ext; exact hEq
              have hright : (⟨j.1 + 1 + 2, by omega⟩ : Fin (m + 1)) =
                  (⟨i₀.1 + 2, by omega⟩ : Fin m).succ := by
                ext; simp [Fin.succ, hEq]
              have hmid : i₁.succ = (⟨i₀.1 + 2, by omega⟩ : Fin m).castSucc := by
                ext; simp [i₁, Fin.succ]
              rw [hleft, hdet, hmid, hright]
              exact hst ⟨i₀.1 + 2, by omega⟩
            · simp only [h0, h1, ↓reduceDIte]
              exact hst ⟨j.1 + 2, by omega⟩
        have hres := ih (m - 2) (by omega) seq' (hseq'0.symm ▸ hseq0) hseq'last hseq'st
        rwa [hseq'0] at hres
  · intro h
    refine con_iff_reflTransGen_isElementaryStep.2 ?_
    generalize postHaltWord = y at h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (isElementaryStep_postSymRels_iff.2 (Or.inl hstep))

/-! ### 3. `TM0` Simulation and Halting Reduction -/

private def toTM0Cfg [Inhabited Γ]
    (uRev : List Γ) (q : Λ) (a : Γ) (v : List Γ) : Turing.TM0.Cfg Γ Λ :=
  ⟨q, Turing.Tape.mk' (Turing.ListBlank.mk uRev) (Turing.ListBlank.mk (a :: v))⟩

private lemma listBlank_mk_singleton_default [Inhabited Γ] :
    Turing.ListBlank.mk ([default] : List Γ) = Turing.ListBlank.mk [] := by
  apply Turing.ListBlank.ext
  intro i
  cases i with
  | zero => simp
  | succ n => simp

private lemma toTM0Cfg_init [Inhabited Γ] [Inhabited Λ] (input : List Γ) :
    toTM0Cfg [] (default : Λ) input.headI input.tail = Turing.TM0.init input := by
  cases input with
  | nil =>
    simp [toTM0Cfg, Turing.TM0.init, Turing.Tape.mk₁, Turing.Tape.mk₂,
      listBlank_mk_singleton_default]
  | cons a as =>
    simp [toTM0Cfg, Turing.TM0.init, Turing.Tape.mk₁, Turing.Tape.mk₂]

private lemma reaches_cleanL [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) :
    ∀ uRev : List Γ, StateTransition.Reaches (postNext M) (.cleanL uRev) (.cleanL [])
  | [] => .refl
  | c :: uRev' =>
      Relation.ReflTransGen.head (by simp [postNext]) (reaches_cleanL M uRev')

private lemma reaches_cleanR [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (uRev : List Γ) :
    ∀ v : List Γ, StateTransition.Reaches (postNext M) (.cleanR uRev v) (.cleanL [])
  | [] =>
      Relation.ReflTransGen.head (by simp [postNext]) (reaches_cleanL M uRev)
  | c :: v' =>
      Relation.ReflTransGen.head (by simp [postNext]) (reaches_cleanR M uRev v')

private lemma postNext_step_none [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (uRev : List Γ) (q : Λ) (a : Γ) (v : List Γ)
    (hnone : Turing.TM0.step M (toTM0Cfg uRev q a v) = none) :
    postNext M (.run uRev q a v) = some (.cleanR uRev v) := by
  have hm : M q a = none := by
    simpa [Turing.TM0.step, toTM0Cfg, Turing.Tape.mk'_head, Turing.ListBlank.head_mk] using hnone
  simp [postNext, hm]

private lemma postNext_step_some [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ)
    (uRev : List Γ) (q : Λ) (a : Γ) (v : List Γ) (cfg' : Turing.TM0.Cfg Γ Λ)
    (hsome : Turing.TM0.step M (toTM0Cfg uRev q a v) = some cfg') :
    ∃ uRev' q' a' v',
      postNext M (.run uRev q a v) = some (.run uRev' q' a' v') ∧
      toTM0Cfg uRev' q' a' v' = cfg' := by
  simp only [Turing.TM0.step, toTM0Cfg, Turing.Tape.mk'_head, Turing.ListBlank.head_mk,
    List.headI_cons, Option.map_eq_some_iff] at hsome
  rcases hsome with ⟨⟨q', st⟩, hm, rfl⟩
  cases st with
  | write b =>
    refine ⟨uRev, q', b, v, by simp [postNext, hm], ?_⟩
    simp [toTM0Cfg, Turing.Tape.write, Turing.Tape.mk', Turing.ListBlank.head_mk,
      Turing.ListBlank.tail_mk]
  | move d =>
    cases d with
    | right =>
      cases v with
      | nil =>
        refine ⟨a :: uRev, q', default, [], by simp [postNext, hm], ?_⟩
        simp [toTM0Cfg, Turing.Tape.move_right_mk', Turing.ListBlank.head_mk,
          Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk, listBlank_mk_singleton_default]
      | cons c v' =>
        refine ⟨a :: uRev, q', c, v', by simp [postNext, hm], ?_⟩
        simp [toTM0Cfg, Turing.Tape.move_right_mk', Turing.ListBlank.head_mk,
          Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
    | left =>
      cases uRev with
      | nil =>
        refine ⟨[], q', default, a :: v, by simp [postNext, hm], ?_⟩
        simp [toTM0Cfg, Turing.Tape.move_left_mk', Turing.ListBlank.head_mk,
          Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]
      | cons c uRev' =>
        refine ⟨uRev', q', c, a :: v, by simp [postNext, hm], ?_⟩
        simp [toTM0Cfg, Turing.Tape.move_left_mk', Turing.ListBlank.head_mk,
          Turing.ListBlank.tail_mk, Turing.ListBlank.cons_mk]

private lemma reaches_postNext_iff_eval_dom [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (uRev : List Γ) (q : Λ) (a : Γ) (v : List Γ) :
    StateTransition.Reaches (postNext M) (.run uRev q a v) (.cleanL []) ↔
      (StateTransition.eval (Turing.TM0.step M) (toTM0Cfg uRev q a v)).Dom := by
  constructor
  · intro h
    suffices haux : ∀ c : SpecialCfg Γ Λ,
        StateTransition.Reaches (postNext M) c (.cleanL []) →
        ∀ uRev q a v, c = .run uRev q a v →
          (StateTransition.eval (Turing.TM0.step M) (toTM0Cfg uRev q a v)).Dom from
      haux _ h uRev q a v rfl
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ _ _ _ heq
      cases heq
    | @head c₁ c₂ hstep _ ih =>
      intro uRev q a v hc₁
      subst hc₁
      cases htm : Turing.TM0.step M (toTM0Cfg uRev q a v) with
      | none =>
        exact Part.dom_iff_mem.2 ⟨toTM0Cfg uRev q a v, StateTransition.mem_eval.2 ⟨.refl, htm⟩⟩
      | some cfg' =>
        rcases postNext_step_some M uRev q a v cfg' htm with ⟨uRev', q', a', v', hnext, rfl⟩
        have hc₂ : c₂ = .run uRev' q' a' v' := Option.some.inj (hstep.symm.trans hnext)
        have hdom' := ih uRev' q' a' v' hc₂
        rwa [StateTransition.reaches_eval (Relation.ReflTransGen.single htm)]
  · intro hdom
    rcases Part.dom_iff_mem.1 hdom with ⟨cfgEnd, hmem⟩
    rcases StateTransition.mem_eval.1 hmem with ⟨hreach, hterm⟩
    suffices haux : ∀ cfg : Turing.TM0.Cfg Γ Λ,
        StateTransition.Reaches (Turing.TM0.step M) cfg cfgEnd →
        ∀ uRev q a v, cfg = toTM0Cfg uRev q a v →
          StateTransition.Reaches (postNext M) (.run uRev q a v) (.cleanL []) from
      haux _ hreach uRev q a v rfl
    intro cfg hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro uRev q a v hcfg
      rw [hcfg] at hterm
      exact Relation.ReflTransGen.head (postNext_step_none M uRev q a v hterm)
        (reaches_cleanR M uRev v)
    | @head cfg₁ cfg₂ hstep _ ih =>
      intro uRev q a v hcfg₁
      subst hcfg₁
      rcases postNext_step_some M uRev q a v cfg₂ hstep with ⟨uRev', q', a', v', hnext, hcfg₂⟩
      exact Relation.ReflTransGen.head hnext (ih uRev' q' a' v' hcfg₂.symm)

private lemma reflTransGen_isDirStep_iff_reaches_postNext [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ] {M : Turing.TM0.Machine Γ Λ}
    (c : SpecialCfg Γ Λ) :
    Relation.ReflTransGen (IsDirStep M) (specialWord c) postHaltWord ↔
      StateTransition.Reaches (postNext M) c (.cleanL []) := by
  constructor
  · intro h
    suffices haux : ∀ u : FreeSemigroup (PostSym Γ Λ),
        Relation.ReflTransGen (IsDirStep M) u postHaltWord →
        ∀ c : SpecialCfg Γ Λ, u = specialWord c →
          StateTransition.Reaches (postNext M) c (.cleanL []) from
      haux _ h c rfl
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro c hc
      rw [postHaltWord_eq_specialWord] at hc
      have hlist := congrArg FreeSemigroup.toList hc
      cases c with
      | run uRev q a v =>
        simp only [toList_specialWord_run, toList_specialWord_cleanL] at hlist
        have hL := not_isHead_left (Λ := Λ) uRev.reverse
        have hR : ∀ x ∈ (.sym a :: v.map (PostSym.sym (Λ := Λ)) ++ [.endMarker]), ¬ IsHead x := by
          simpa [List.map_cons] using not_isHead_right (Λ := Λ) (a :: v)
        have ⟨_, hst, _⟩ := list_split_unique_head hlist.symm hL hR (by trivial)
        cases hst
      | cleanR uRev v =>
        simp only [toList_specialWord_cleanR, toList_specialWord_cleanL] at hlist
        have ⟨_, hst, _⟩ := list_split_unique_head hlist.symm
          (not_isHead_left uRev.reverse) (not_isHead_right v) (by trivial)
        cases hst
      | cleanL uRev =>
        simp only [toList_specialWord_cleanL] at hlist
        have ⟨hleft, _, _⟩ := list_split_unique_head hlist.symm
          (not_isHead_left uRev.reverse) (by simpa using not_isHead_right (Γ := Γ) (Λ := Λ) [])
          (by trivial)
        have hnil : uRev = [] := by
          cases uRev with
          | nil => rfl
          | cons a as => simp at hleft
        subst hnil
        exact .refl
    | @head u₁ u₂ hstep _ ih =>
      intro c hu₁
      subst hu₁
      rcases isDirStep_specialWord_iff.1 hstep with ⟨c₂, hnext, rfl⟩
      exact Relation.ReflTransGen.head hnext (ih c₂ rfl)
  · intro h
    rw [postHaltWord_eq_specialWord]
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head c₁ c₂ hstep _ ih =>
      exact Relation.ReflTransGen.head (isDirStep_specialWord_of_postNext hstep) ih

/-- Exact halting reduction for Post's finite symmetric semigroup presentation:
`postInitWord input` is congruent to `postHaltWord` modulo `postSymRels M` if and only if
`Turing.TM0.eval M input` halts. -/
theorem con_postSymRels_postInitWord_iff [Fintype Γ] [Inhabited Γ] [DecidableEq Γ]
    [Fintype Λ] [Inhabited Λ] [DecidableEq Λ]
    (M : Turing.TM0.Machine Γ Λ) (input : List Γ) :
    SemigroupPresentation.con (postSymRels M : Set _) (postInitWord (Λ := Λ) input) postHaltWord ↔
      (Turing.TM0.eval M input).Dom := by
  rw [con_postSymRels_iff_reflTransGen_isDirStep (isSpecialWord_postInitWord input),
    postInitWord_eq_specialWord, reflTransGen_isDirStep_iff_reaches_postNext,
    reaches_postNext_iff_eval_dom, toTM0Cfg_init]
  simp [Turing.TM0.eval]

end PostSimulation

end SemigroupPresentation
