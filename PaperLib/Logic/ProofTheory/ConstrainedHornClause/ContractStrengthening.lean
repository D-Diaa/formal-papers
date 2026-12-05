module

public import PaperLib.Logic.ProofTheory.ConstrainedHornClause.Defs

/-!
# Functional Contracts, List Catamorphisms, and CHC Contract Strengthening

Defines Floyd--Hoare functional contracts (precondition/postcondition pairs and contract
strengthening), the list catamorphism recursion schema together with its two-clause CHC
characterization, and proves the general soundness theorem for strengthening function contracts from
models of transformed constrained Horn clauses, together with a non-degenerate sharpness
counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.CHC.Contract`, `PaperLib.CHC.Contract.Holds`, `PaperLib.CHC.Contract.Strengthens`:
  functional contracts, validity for a total function, and postcondition strengthening.
- `PaperLib.CHC.listCatamorphism`, `PaperLib.CHC.listCatamorphismSig`,
  `PaperLib.CHC.listCatamorphismNilClause`, `PaperLib.CHC.listCatamorphismConsClause`,
  `PaperLib.CHC.listCatamorphismProgram`: the list catamorphism recursion schema
  `h(x, []) = b x`, `h(x, a :: t) = c x a (f x t) (h x t)` and its two-clause CHC encoding.
- `PaperLib.CHC.contractGoal`, `PaperLib.CHC.newPredDefClause`: the canonical constrained goal
  `G` encoding a catamorphism-specified contract and the canonical auxiliary predicate definition
  clause `D`.

## Main results

- `PaperLib.CHC.Contract.Holds.of_strengthens`, `PaperLib.CHC.listCatamorphism_nil`,
  `PaperLib.CHC.listCatamorphism_cons`, `PaperLib.CHC.leastModel_listCatamorphismProgram_iff`,
  `PaperLib.CHC.listCatamorphismProgram_fixedPoint_iff`, `PaperLib.CHC.contractGoal_models_iff`,
  `PaperLib.CHC.newPredDefClause_models_iff`.
- `PaperLib.CHC.leastModel_newPred_imp_of_model`,
  `PaperLib.CHC.leastModel_insert_newPred_imp_of_sound_transformation`,
  `PaperLib.CHC.leastModel_strengthened_clause`, `PaperLib.CHC.strengthened_contract_valid`: the
  four-step general soundness theorem for CHC-based contract strengthening.
- `PaperLib.CHC.not_strengthened_contract_without_sound_transformation`: non-degenerate sharpness
  counterexample showing that omitting transformation soundness invalidates contract strengthening
  even when all remaining hypotheses hold.

## References

- E. De Angelis, F. Fioravanti, A. Pettorossi, and M. Proietti, *Verifying Catamorphism-Based
  Contracts using Constrained Horn Clauses*, Theory and Practice of Logic Programming (2022),
  `doi:10.1017/s1471068422000175`.
- E. De Angelis, F. Fioravanti, A. Pettorossi, and M. Proietti, *Contract Strengthening through
  Constrained Horn Clause Verification*, Electronic Proceedings in Theoretical Computer Science 373
  (2022), `doi:10.4204/eptcs.373.3`.
- A. Komuravelli, N. Bjørner, A. Gurfinkel, and K. L. McMillan, *Compositional verification of
  procedural programs using horn clauses over integers and arrays*, FMCAD (2015),
  `doi:10.1109/fmcad.2015.7542257`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `doi:10.1017/cbo9780511809088`.

## Tags

constrained horn clauses, functional contracts, catamorphisms, contract strengthening
-/

public section

namespace PaperLib.CHC

universe u v w

/-- A functional contract `(pre, post)` for functions from `α` to `β`, represented by a
precondition set `pre : Set α` and a postcondition relation set `post : Set (α × β)`. -/
@[ext]
structure Contract (α : Type u) (β : Type v) where
  /-- The set of inputs satisfying the precondition. -/
  pre : Set α
  /-- The input--output relation characterizing the postcondition. -/
  post : Set (α × β)

/-- A contract `C` holds (is valid) for a total function `f : α → β` if
`x ∈ C.pre → (x, f x) ∈ C.post` for every input `x`. -/
@[expose]
def Contract.Holds {α : Type u} {β : Type v} (C : Contract α β) (f : α → β) : Prop :=
  ∀ x : α, x ∈ C.pre → (x, f x) ∈ C.post

/-- Characterization of contract validity for a total function `f : α → β`. -/
@[grind =]
theorem Contract.holds_iff {α : Type u} {β : Type v} (C : Contract α β) (f : α → β) :
    C.Holds f ↔ ∀ x : α, x ∈ C.pre → (x, f x) ∈ C.post :=
  Iff.rfl

/-- Contract `C₂` strengthens `C₁` if it shares the same precondition and its postcondition
relation is contained in `C₁.post`. -/
@[expose]
def Contract.Strengthens {α : Type u} {β : Type v} (C₂ C₁ : Contract α β) : Prop :=
  C₂.pre = C₁.pre ∧ C₂.post ⊆ C₁.post

/-- Characterization of contract strengthening `C₂.Strengthens C₁`. -/
@[grind =]
theorem Contract.strengthens_iff {α : Type u} {β : Type v} (C₂ C₁ : Contract α β) :
    C₂.Strengthens C₁ ↔ C₂.pre = C₁.pre ∧ C₂.post ⊆ C₁.post :=
  Iff.rfl

/-- Validity of a strengthened contract implies validity of the original contract. -/
theorem Contract.Holds.of_strengthens {α : Type u} {β : Type v} {C₁ C₂ : Contract α β}
    {f : α → β} (hstr : C₂.Strengthens C₁) (hvalid : C₂.Holds f) : C₁.Holds f := by
  intro x hpre
  exact hstr.2 (hvalid x (hstr.1 ▸ hpre))

/-- The general list catamorphism schema `h(x, l)` defined by structural recursion on `l` using a
base value `base x`, an auxiliary list function `aux x t`, and a combining function
`combine x a (aux x t) (h x t)`. -/
@[expose]
def listCatamorphism {X : Type*} {E : Type*} {Rf : Type*} {R : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R)
    (x : X) : List E → R
  | [] => base x
  | a :: t => combine x a (aux x t) (listCatamorphism base aux combine x t)

/-- Base case for `PaperLib.CHC.listCatamorphism` on the empty list. -/
@[simp, grind =]
theorem listCatamorphism_nil {X E Rf R : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R) (x : X) :
    listCatamorphism base aux combine x [] = base x :=
  rfl

/-- Recursive step for `PaperLib.CHC.listCatamorphism` on `a :: t`. -/
@[simp, grind =]
theorem listCatamorphism_cons {X E Rf R : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R)
    (x : X) (a : E) (t : List E) :
    listCatamorphism base aux combine x (a :: t) =
      combine x a (aux x t) (listCatamorphism base aux combine x t) :=
  rfl

section CatamorphismCHC

/-- Single-predicate signature for the relational graph `(x, l, r)` of a list catamorphism. -/
@[expose]
def listCatamorphismSig (X E R : Type u) : Signature.{0, u} where
  Pred := Unit
  Arg := fun _ ↦ X × List E × R

/-- Definite CHC encoding the empty-list base equation `h(x, []) = base x` of
`listCatamorphism`. -/
@[expose]
def listCatamorphismNilClause {X E R : Type u} (base : X → R) :
    DefiniteClause.{0, u, u} (listCatamorphismSig X E R) where
  Env := X
  constraint := Set.univ
  body := fun _ ↦ []
  head := fun x ↦ ⟨(), (x, [], base x)⟩

/-- Definite CHC encoding the non-empty list step
`h(x, a :: t) = combine x a (aux x t) r` from `h(x, t) = r`. -/
@[expose]
def listCatamorphismConsClause {X E R : Type u} {Rf : Type*}
    (aux : X → List E → Rf) (combine : X → E → Rf → R → R) :
    DefiniteClause.{0, u, u} (listCatamorphismSig X E R) where
  Env := X × E × List E × R
  constraint := Set.univ
  body := fun ⟨x, _, t, r⟩ ↦ [⟨(), (x, t, r)⟩]
  head := fun ⟨x, a, t, r⟩ ↦ ⟨(), (x, a :: t, combine x a (aux x t) r)⟩

/-- Two-clause definite CHC program defining the relational graph of `listCatamorphism`. -/
@[expose]
def listCatamorphismProgram {X E R : Type u} {Rf : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R) :
    Program.{0, u, u} (listCatamorphismSig X E R) :=
  {listCatamorphismNilClause base, listCatamorphismConsClause aux combine}

/-- The least model of the two-clause program `listCatamorphismProgram base aux combine`
coincides with the functional graph `(x, l, r) ↦ r = listCatamorphism base aux combine x l`. -/
theorem leastModel_listCatamorphismProgram_iff {X E R : Type u} {Rf : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R)
    (x : X) (l : List E) (r : R) :
    (listCatamorphismProgram base aux combine).leastModel () (x, l, r) ↔
      r = listCatamorphism base aux combine x l := by
  set P := listCatamorphismProgram base aux combine
  constructor
  · let G : Interp (listCatamorphismSig X E R) :=
      fun _ arg ↦ arg.2.2 = listCatamorphism base aux combine arg.1 arg.2.1
    have hmodel : P.Models G := by
      intro C hC
      rcases hC with rfl | rfl
      · intro x' _ _
        rfl
      · intro ⟨x', a, t, r'⟩ _ hbody
        have hr' : r' = listCatamorphism base aux combine x' t :=
          (Interp.satisfiesAtom_mk G () (x', t, r')).1
            (hbody ⟨(), (x', t, r')⟩ (by simp [listCatamorphismConsClause]))
        change G () (x', a :: t, combine x' a (aux x' t) r')
        exact congrArg (combine x' a (aux x' t)) hr'
    exact P.leastModel_le_of_models hmodel () (x, l, r)
  · rintro rfl
    induction l with
    | nil =>
      exact P.leastModel_models (listCatamorphismNilClause base) (Set.mem_insert _ _)
        x (Set.mem_univ x) (by simp [listCatamorphismNilClause])
    | cons a t ih =>
      refine P.leastModel_models (listCatamorphismConsClause aux combine)
        (by simp [P, listCatamorphismProgram])
        (x, a, t, listCatamorphism base aux combine x t) (Set.mem_univ _) ?_
      intro a' ha'
      simp only [listCatamorphismConsClause, List.mem_singleton] at ha'
      rcases ha' with rfl
      exact ih

/-- Uniqueness of the fixed point: an interpretation `I` is a fixed point of the
immediate-consequence operator of `listCatamorphismProgram` if and only if `I` coincides with the
functional graph of `listCatamorphism`. -/
theorem listCatamorphismProgram_fixedPoint_iff {X E R : Type u} {Rf : Type*}
    (base : X → R) (aux : X → List E → Rf) (combine : X → E → Rf → R → R)
    (I : Interp (listCatamorphismSig X E R)) :
    (listCatamorphismProgram base aux combine).immediateConsequence I = I ↔
      ∀ x l r, I () (x, l, r) ↔ r = listCatamorphism base aux combine x l := by
  set P := listCatamorphismProgram base aux combine
  constructor
  · intro hfix x l r
    induction l generalizing r with
    | nil =>
      constructor
      · intro hI
        rw [← hfix] at hI
        rw [Program.immediateConsequence_apply P I () (x, [], r)] at hI
        rcases hI with ⟨C, hC, σ, _, hbody, hhead⟩
        rcases hC with rfl | rfl
        · have harg : (σ, ([] : List E), base σ) = (x, [], r) := by
            simpa [listCatamorphismNilClause] using congrArg Atom.arg hhead
          have hx : σ = x := congrArg Prod.fst harg
          have hr : base σ = r := congrArg (fun p ↦ p.2.2) harg
          rw [← hr, hx]
          rfl
        · have harg : (σ.1, σ.2.1 :: σ.2.2.1, combine σ.1 σ.2.1 (aux σ.1 σ.2.2.1) σ.2.2.2) =
              (x, [], r) := by
            simpa [listCatamorphismConsClause] using congrArg Atom.arg hhead
          exact False.elim (List.cons_ne_nil _ _ (congrArg (fun p ↦ p.2.1) harg))
      · rintro rfl
        rw [← hfix]
        rw [Program.immediateConsequence_apply P I ()
          (x, [], listCatamorphism base aux combine x [])]
        exact ⟨listCatamorphismNilClause base, Set.mem_insert _ _, x, Set.mem_univ _,
          by simp [listCatamorphismNilClause], rfl⟩
    | cons a t ih =>
      constructor
      · intro hI
        rw [← hfix] at hI
        rw [Program.immediateConsequence_apply P I () (x, a :: t, r)] at hI
        rcases hI with ⟨C, hC, σ, _, hbody, hhead⟩
        rcases hC with rfl | rfl
        · have harg : (σ, [], base σ) = (x, a :: t, r) := by
            simpa [listCatamorphismNilClause] using congrArg Atom.arg hhead
          exact False.elim (List.cons_ne_nil _ _ (congrArg (fun p ↦ p.2.1) harg).symm)
        · rcases σ with ⟨x', a', t', r'⟩
          have harg : (x', a' :: t', combine x' a' (aux x' t') r') = (x, a :: t, r) := by
            simpa [listCatamorphismConsClause] using congrArg Atom.arg hhead
          have hx : x' = x := congrArg Prod.fst harg
          have hlist : a' :: t' = a :: t := congrArg (fun p ↦ p.2.1) harg
          have ht : t' = t := (List.cons.inj hlist).2
          have hr : combine x' a' (aux x' t') r' = r := congrArg (fun p ↦ p.2.2) harg
          have ha : a' = a := (List.cons.inj hlist).1
          have hr' : I () (x', t', r') :=
            hbody ⟨(), (x', t', r')⟩ (by simp [listCatamorphismConsClause])
          rw [hx, ht, ih] at hr'
          rw [← hr, hx, ha, ht, hr']
          rfl
      · rintro rfl
        rw [← hfix]
        rw [Program.immediateConsequence_apply P I ()
          (x, a :: t, listCatamorphism base aux combine x (a :: t))]
        refine ⟨listCatamorphismConsClause aux combine, by simp [P, listCatamorphismProgram],
          (x, a, t, listCatamorphism base aux combine x t), Set.mem_univ _, ?_, rfl⟩
        intro a' ha'
        simp only [listCatamorphismConsClause, List.mem_singleton] at ha'
        rcases ha' with rfl
        exact (ih (listCatamorphism base aux combine x t)).2 rfl
  · intro hI
    have heq : I = P.leastModel := by
      funext u ⟨x, l, r⟩
      cases u
      exact propext
        ((hI x l r).trans (leastModel_listCatamorphismProgram_iff base aux combine x l r).symm)
    rw [heq]
    exact P.immediateConsequence_leastModel

end CatamorphismCHC

section StrengtheningSoundness

/-- Canonical constrained goal `G` encoding validity of a contract
`∀ x y v₁ v₂, rel_f(x, y) ∧ rel_p₁(x, v₁) ∧ rel_p₂(y, v₂) → c(v₁, v₂)` as
`false :- ¬c(v₁, v₂), rel_f(x, y), rel_p₁(x, v₁), rel_p₂(y, v₂)`. -/
@[expose]
def contractGoal {sig : Signature.{u, v}} {α β V₁ V₂ : Type w}
    (mkF : α → β → Atom sig) (mkP₁ : α → V₁ → Atom sig) (mkP₂ : β → V₂ → Atom sig)
    (c : V₁ → V₂ → Prop) : Goal.{u, v, w} sig where
  Env := α × β × V₁ × V₂
  constraint := {σ | ¬ c σ.2.2.1 σ.2.2.2}
  body := fun ⟨x, y, v₁, v₂⟩ ↦ [mkF x y, mkP₁ x v₁, mkP₂ y v₂]

/-- Characterization of when an interpretation `I` models `contractGoal`. -/
theorem contractGoal_models_iff {sig : Signature.{u, v}} {α β V₁ V₂ : Type w}
    (mkF : α → β → Atom sig) (mkP₁ : α → V₁ → Atom sig) (mkP₂ : β → V₂ → Atom sig)
    (c : V₁ → V₂ → Prop) (I : Interp sig) :
    (contractGoal mkF mkP₁ mkP₂ c).Models I ↔
      ∀ x y v₁ v₂, I.SatisfiesAtom (mkF x y) → I.SatisfiesAtom (mkP₁ x v₁) →
        I.SatisfiesAtom (mkP₂ y v₂) → c v₁ v₂ := by
  constructor
  · intro h x y v₁ v₂ hf hp₁ hp₂
    by_contra hnc
    refine h (x, y, v₁, v₂) hnc ?_
    intro a ha
    simp only [contractGoal, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · intro h ⟨x, y, v₁, v₂⟩ hnc hbody
    exact hnc (h x y v₁ v₂
      (hbody (mkF x y) (by simp [contractGoal]))
      (hbody (mkP₁ x v₁) (by simp [contractGoal]))
      (hbody (mkP₂ y v₂) (by simp [contractGoal])))

/-- Canonical definition clause `D` introducing an auxiliary basic-sort predicate `newf` from the
relation atoms for `f`, `p₁`, `q₁`, `p₂`, and `q₂`:
`newf(v₁, w₁, v₂, w₂) :- f(x, y), p₁(x, v₁), q₁(x, w₁), p₂(y, v₂), q₂(y, w₂)`. -/
@[expose]
def newPredDefClause {sig : Signature.{u, v}} {α β V₁ W₁ V₂ W₂ : Type w}
    (mkNewF : V₁ → W₁ → V₂ → W₂ → Atom sig)
    (mkF : α → β → Atom sig) (mkP₁ : α → V₁ → Atom sig) (mkQ₁ : α → W₁ → Atom sig)
    (mkP₂ : β → V₂ → Atom sig) (mkQ₂ : β → W₂ → Atom sig) :
    DefiniteClause.{u, v, w} sig where
  Env := α × β × V₁ × W₁ × V₂ × W₂
  constraint := Set.univ
  body := fun ⟨x, y, v₁, w₁, v₂, w₂⟩ ↦
    [mkF x y, mkP₁ x v₁, mkQ₁ x w₁, mkP₂ y v₂, mkQ₂ y w₂]
  head := fun ⟨_, _, v₁, w₁, v₂, w₂⟩ ↦ mkNewF v₁ w₁ v₂ w₂

/-- Characterization of when an interpretation `I` models `newPredDefClause`. -/
theorem newPredDefClause_models_iff {sig : Signature.{u, v}} {α β V₁ W₁ V₂ W₂ : Type w}
    (mkNewF : V₁ → W₁ → V₂ → W₂ → Atom sig)
    (mkF : α → β → Atom sig) (mkP₁ : α → V₁ → Atom sig) (mkQ₁ : α → W₁ → Atom sig)
    (mkP₂ : β → V₂ → Atom sig) (mkQ₂ : β → W₂ → Atom sig) (I : Interp sig) :
    (newPredDefClause mkNewF mkF mkP₁ mkQ₁ mkP₂ mkQ₂).Models I ↔
      ∀ x y v₁ w₁ v₂ w₂,
        I.SatisfiesAtom (mkF x y) → I.SatisfiesAtom (mkP₁ x v₁) →
        I.SatisfiesAtom (mkQ₁ x w₁) → I.SatisfiesAtom (mkP₂ y v₂) →
        I.SatisfiesAtom (mkQ₂ y w₂) → I.SatisfiesAtom (mkNewF v₁ w₁ v₂ w₂) := by
  constructor
  · intro h x y v₁ w₁ v₂ w₂ hf hp₁ hq₁ hp₂ hq₂
    refine h (x, y, v₁, w₁, v₂, w₂) (Set.mem_univ _) ?_
    intro a ha
    simp only [newPredDefClause, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h ⟨x, y, v₁, w₁, v₂, w₂⟩ _ hbody
    exact h x y v₁ w₁ v₂ w₂
      (hbody (mkF x y) (by simp [newPredDefClause]))
      (hbody (mkP₁ x v₁) (by simp [newPredDefClause]))
      (hbody (mkQ₁ x w₁) (by simp [newPredDefClause]))
      (hbody (mkP₂ y v₂) (by simp [newPredDefClause]))
      (hbody (mkQ₂ y w₂) (by simp [newPredDefClause]))

/-- Step 1 of contract strengthening soundness: if `J` is a model of the transformed program `P'`
whose interpretation of `newf` implies a constraint `d`, then the least model `M(P')` also
satisfies `newf(v₁, w₁, v₂, w₂) → d(v₁, w₁, v₂, w₂)`. -/
theorem leastModel_newPred_imp_of_model {sig' : Signature.{u, v}} {V₁ W₁ V₂ W₂ : Type*}
    {P' : Program.{u, v, w} sig'} {mkNewF' : V₁ → W₁ → V₂ → W₂ → Atom sig'}
    {d : V₁ → W₁ → V₂ → W₂ → Prop} {J : Interp sig'}
    (hJ : P'.Models J)
    (hJd : ∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂) :
    ∀ v₁ w₁ v₂ w₂, P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂ :=
  fun v₁ w₁ v₂ w₂ h ↦ hJd v₁ w₁ v₂ w₂ (h.mono (P'.leastModel_le_of_models hJ))

/-- Step 2 of contract strengthening soundness: combining transformation soundness
`M(P ∪ {D}) ⊨ newf → M(P') ⊨ newf` with Step 1 yields
`M(P ∪ {D}) ⊨ newf(v₁, w₁, v₂, w₂) → d(v₁, w₁, v₂, w₂)`. -/
theorem leastModel_insert_newPred_imp_of_sound_transformation
    {sig sig' : Signature.{u, v}} {V₁ W₁ V₂ W₂ : Type*}
    {P : Program.{u, v, w} sig} {D : DefiniteClause.{u, v, w} sig}
    {P' : Program.{u, v, w} sig'}
    {mkNewF : V₁ → W₁ → V₂ → W₂ → Atom sig} {mkNewF' : V₁ → W₁ → V₂ → W₂ → Atom sig'}
    {d : V₁ → W₁ → V₂ → W₂ → Prop} {J : Interp sig'}
    (hsound : ∀ v₁ w₁ v₂ w₂,
      (insert D P).leastModel.SatisfiesAtom (mkNewF v₁ w₁ v₂ w₂) →
        P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂))
    (hJ : P'.Models J)
    (hJd : ∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂) :
    ∀ v₁ w₁ v₂ w₂,
      (insert D P).leastModel.SatisfiesAtom (mkNewF v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂ :=
  fun v₁ w₁ v₂ w₂ h ↦
    leastModel_newPred_imp_of_model hJ hJd v₁ w₁ v₂ w₂ (hsound v₁ w₁ v₂ w₂ h)

/-- Step 3 of contract strengthening soundness: in the least model `M(P)`, combining the original
contract goal `G`, the definition clause `D`, transformation soundness, and the solver model `J`
of `P'` establishes the strengthened relational implication `(SC)`:
`f(x, y), p₁(x, v₁), q₁(x, w₁), p₂(y, v₂), q₂(y, w₂) → c(v₁, v₂) ∧ d(v₁, w₁, v₂, w₂)`. -/
theorem leastModel_strengthened_clause
    {sig sig' : Signature.{u, v}} {α β V₁ W₁ V₂ W₂ : Type w}
    {P : Program.{u, v, w} sig} {P' : Program.{u, v, w} sig'}
    {mkNewF : V₁ → W₁ → V₂ → W₂ → Atom sig} {mkNewF' : V₁ → W₁ → V₂ → W₂ → Atom sig'}
    {mkF : α → β → Atom sig} {mkP₁ : α → V₁ → Atom sig} {mkQ₁ : α → W₁ → Atom sig}
    {mkP₂ : β → V₂ → Atom sig} {mkQ₂ : β → W₂ → Atom sig}
    {c : V₁ → V₂ → Prop} {d : V₁ → W₁ → V₂ → W₂ → Prop} {J : Interp sig'}
    (hsat : IsSatisfiable P {contractGoal mkF mkP₁ mkP₂ c})
    (hsound : ∀ v₁ w₁ v₂ w₂,
      (insert (newPredDefClause mkNewF mkF mkP₁ mkQ₁ mkP₂ mkQ₂) P).leastModel.SatisfiesAtom
        (mkNewF v₁ w₁ v₂ w₂) → P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂))
    (hJ : P'.Models J)
    (hJd : ∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂) :
    ∀ x y v₁ w₁ v₂ w₂,
      P.leastModel.SatisfiesAtom (mkF x y) →
      P.leastModel.SatisfiesAtom (mkP₁ x v₁) →
      P.leastModel.SatisfiesAtom (mkQ₁ x w₁) →
      P.leastModel.SatisfiesAtom (mkP₂ y v₂) →
      P.leastModel.SatisfiesAtom (mkQ₂ y w₂) →
      c v₁ v₂ ∧ d v₁ w₁ v₂ w₂ := by
  intro x y v₁ w₁ v₂ w₂ hf hp₁ hq₁ hp₂ hq₂
  set D := newPredDefClause mkNewF mkF mkP₁ mkQ₁ mkP₂ mkQ₂
  have hc : c v₁ v₂ := by
    have hG : (contractGoal mkF mkP₁ mkP₂ c).Models P.leastModel :=
      (isSatisfiable_iff_leastModel_models_goals P _).1 hsat _ (Set.mem_singleton _)
    exact (contractGoal_models_iff mkF mkP₁ mkP₂ c P.leastModel).1 hG x y v₁ v₂ hf hp₁ hp₂
  have hle : P.leastModel ≤ (insert D P).leastModel :=
    Program.leastModel_mono (Set.subset_insert D P)
  have hD : D.Models (insert D P).leastModel :=
    (insert D P).leastModel_models D (Set.mem_insert D P)
  have hnew : (insert D P).leastModel.SatisfiesAtom (mkNewF v₁ w₁ v₂ w₂) :=
    (newPredDefClause_models_iff mkNewF mkF mkP₁ mkQ₁ mkP₂ mkQ₂ _).1 hD
      x y v₁ w₁ v₂ w₂ (hf.mono hle) (hp₁.mono hle) (hq₁.mono hle) (hp₂.mono hle) (hq₂.mono hle)
  exact ⟨hc, leastModel_insert_newPred_imp_of_sound_transformation hsound hJ hJd v₁ w₁ v₂ w₂ hnew⟩

/-- Step 4 (main functional soundness theorem): if `P` faithfully encodes `f` and total
catamorphisms `p₁, q₁, p₂, q₂` in its least model, `P ∪ {G}` is satisfiable, the transformation
producing `P'` is sound for `newf`, and `P'` admits a model `J` bounded by `d` on `newf`, then the
strengthened functional contract `c(p₁ x, p₂ (f x)) ∧ d(p₁ x, q₁ x, p₂ (f x), q₂ (f x))` holds for
all inputs `x : α`. -/
theorem strengthened_contract_valid
    {sig sig' : Signature.{u, v}} {α β V₁ W₁ V₂ W₂ : Type w}
    {P : Program.{u, v, w} sig} {P' : Program.{u, v, w} sig'}
    {mkNewF : V₁ → W₁ → V₂ → W₂ → Atom sig} {mkNewF' : V₁ → W₁ → V₂ → W₂ → Atom sig'}
    {mkF : α → β → Atom sig} {mkP₁ : α → V₁ → Atom sig} {mkQ₁ : α → W₁ → Atom sig}
    {mkP₂ : β → V₂ → Atom sig} {mkQ₂ : β → W₂ → Atom sig}
    {f : α → β} {p₁ : α → V₁} {q₁ : α → W₁} {p₂ : β → V₂} {q₂ : β → W₂}
    {c : V₁ → V₂ → Prop} {d : V₁ → W₁ → V₂ → W₂ → Prop} {J : Interp sig'}
    (hF : ∀ x, P.leastModel.SatisfiesAtom (mkF x (f x)))
    (hP₁ : ∀ x, P.leastModel.SatisfiesAtom (mkP₁ x (p₁ x)))
    (hQ₁ : ∀ x, P.leastModel.SatisfiesAtom (mkQ₁ x (q₁ x)))
    (hP₂ : ∀ y, P.leastModel.SatisfiesAtom (mkP₂ y (p₂ y)))
    (hQ₂ : ∀ y, P.leastModel.SatisfiesAtom (mkQ₂ y (q₂ y)))
    (hsat : IsSatisfiable P {contractGoal mkF mkP₁ mkP₂ c})
    (hsound : ∀ v₁ w₁ v₂ w₂,
      (insert (newPredDefClause mkNewF mkF mkP₁ mkQ₁ mkP₂ mkQ₂) P).leastModel.SatisfiesAtom
        (mkNewF v₁ w₁ v₂ w₂) → P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂))
    (hJ : P'.Models J)
    (hJd : ∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂) :
    ∀ x : α, c (p₁ x) (p₂ (f x)) ∧ d (p₁ x) (q₁ x) (p₂ (f x)) (q₂ (f x)) :=
  fun x ↦ leastModel_strengthened_clause hsat hsound hJ hJd
    x (f x) (p₁ x) (q₁ x) (p₂ (f x)) (q₂ (f x))
    (hF x) (hP₁ x) (hQ₁ x) (hP₂ (f x)) (hQ₂ (f x))

private inductive RevWitnessPred
  | relF
  | relP₁
  | relQ₁
  | relP₂
  | relQ₂
  | newF

private def revWitnessSig : Signature.{0, 0} where
  Pred := RevWitnessPred
  Arg
    | .relF => List ℤ × List ℤ
    | .relP₁ => List ℤ × Bool
    | .relQ₁ => List ℤ × ℕ
    | .relP₂ => List ℤ × Bool
    | .relQ₂ => List ℤ × ℕ
    | .newF => Bool × ℕ × Bool × ℕ

private def revIsAsc (l : List ℤ) : Bool :=
  decide (l.Pairwise (· ≤ ·))

private def revIsDesc (l : List ℤ) : Bool :=
  decide (l.Pairwise (· ≥ ·))

private lemma revIsAsc_imp_revIsDesc (l : List ℤ) (h : revIsAsc l = true) :
    revIsDesc l.reverse = true := by
  simp only [revIsAsc, revIsDesc, decide_eq_true_eq, List.pairwise_reverse] at h ⊢
  exact h

private def revMkF (x y : List ℤ) : Atom revWitnessSig := ⟨.relF, (x, y)⟩

private def revMkP₁ (x : List ℤ) (v₁ : Bool) : Atom revWitnessSig := ⟨.relP₁, (x, v₁)⟩

private def revMkQ₁ (x : List ℤ) (w₁ : ℕ) : Atom revWitnessSig := ⟨.relQ₁, (x, w₁)⟩

private def revMkP₂ (y : List ℤ) (v₂ : Bool) : Atom revWitnessSig := ⟨.relP₂, (y, v₂)⟩

private def revMkQ₂ (y : List ℤ) (w₂ : ℕ) : Atom revWitnessSig := ⟨.relQ₂, (y, w₂)⟩

private def revMkNewF (v₁ : Bool) (w₁ : ℕ) (v₂ : Bool) (w₂ : ℕ) : Atom revWitnessSig :=
  ⟨.newF, (v₁, w₁, v₂, w₂)⟩

private def revContract (v₁ v₂ : Bool) : Prop :=
  v₁ = true → v₂ = true

private def revFactClause {α : Type 0} (mk : α → Atom revWitnessSig) :
    DefiniteClause.{0, 0, 0} revWitnessSig where
  Env := ULift α
  constraint := Set.univ
  body := fun _ ↦ []
  head := fun a ↦ mk a.down

private def revWitnessProgram : Program.{0, 0, 0} revWitnessSig :=
  { revFactClause (fun x : List ℤ ↦ revMkF x x.reverse),
    revFactClause (fun x : List ℤ ↦ revMkP₁ x (revIsAsc x)),
    revFactClause (fun x : List ℤ ↦ revMkQ₁ x x.length),
    revFactClause (fun y : List ℤ ↦ revMkP₂ y (revIsDesc y)),
    revFactClause (fun y : List ℤ ↦ revMkQ₂ y y.length) }

private def revExactInterp (newRel : Bool → ℕ → Bool → ℕ → Prop) : Interp revWitnessSig
  | .relF, (x, y) => y = x.reverse
  | .relP₁, (x, v₁) => v₁ = revIsAsc x
  | .relQ₁, (x, w₁) => w₁ = x.length
  | .relP₂, (y, v₂) => v₂ = revIsDesc y
  | .relQ₂, (y, w₂) => w₂ = y.length
  | .newF, (v₁, w₁, v₂, w₂) => newRel v₁ w₁ v₂ w₂

private lemma revWitnessProgram_models_exact (newRel : Bool → ℕ → Bool → ℕ → Prop) :
    revWitnessProgram.Models (revExactInterp newRel) := by
  intro C hC
  rcases hC with rfl | rfl | rfl | rfl | rfl <;> exact fun _ _ _ ↦ rfl

private lemma revWitnessProgram_faithful :
    (∀ x, revWitnessProgram.leastModel.SatisfiesAtom (revMkF x x.reverse)) ∧
    (∀ x, revWitnessProgram.leastModel.SatisfiesAtom (revMkP₁ x (revIsAsc x))) ∧
    (∀ x, revWitnessProgram.leastModel.SatisfiesAtom (revMkQ₁ x x.length)) ∧
    (∀ y, revWitnessProgram.leastModel.SatisfiesAtom (revMkP₂ y (revIsDesc y))) ∧
    (∀ y, revWitnessProgram.leastModel.SatisfiesAtom (revMkQ₂ y y.length)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine revWitnessProgram.leastModel_models
      (revFactClause (fun x : List ℤ ↦ revMkF x x.reverse))
      (by simp [revWitnessProgram]) ⟨x⟩ (Set.mem_univ _) ?_
    simp [revFactClause]
  · intro x
    refine revWitnessProgram.leastModel_models
      (revFactClause (fun x : List ℤ ↦ revMkP₁ x (revIsAsc x)))
      (by simp [revWitnessProgram]) ⟨x⟩ (Set.mem_univ _) ?_
    simp [revFactClause]
  · intro x
    refine revWitnessProgram.leastModel_models
      (revFactClause (fun x : List ℤ ↦ revMkQ₁ x x.length))
      (by simp [revWitnessProgram]) ⟨x⟩ (Set.mem_univ _) ?_
    simp [revFactClause]
  · intro y
    refine revWitnessProgram.leastModel_models
      (revFactClause (fun y : List ℤ ↦ revMkP₂ y (revIsDesc y)))
      (by simp [revWitnessProgram]) ⟨y⟩ (Set.mem_univ _) ?_
    simp [revFactClause]
  · intro y
    refine revWitnessProgram.leastModel_models
      (revFactClause (fun y : List ℤ ↦ revMkQ₂ y y.length))
      (by simp [revWitnessProgram]) ⟨y⟩ (Set.mem_univ _) ?_
    simp [revFactClause]

private lemma revWitnessProgram_isSatisfiable :
    IsSatisfiable revWitnessProgram {contractGoal revMkF revMkP₁ revMkP₂ revContract} := by
  refine ⟨revExactInterp (fun _ _ _ _ ↦ False), revWitnessProgram_models_exact _, ?_⟩
  intro g hg
  simp only [Set.mem_singleton_iff] at hg
  rcases hg with rfl
  rw [contractGoal_models_iff]
  intro x y v₁ v₂ hf hp₁ hp₂
  change y = x.reverse at hf
  change v₁ = revIsAsc x at hp₁
  change v₂ = revIsDesc y at hp₂
  subst hf hp₁ hp₂
  exact revIsAsc_imp_revIsDesc x

/-- Unconditional non-degenerate joint-hypothesis witness on `List ℤ` for
`PaperLib.CHC.strengthened_contract_valid`. -/
example :
    ∀ x : List ℤ,
      revContract (revIsAsc x) (revIsDesc x.reverse) ∧ x.length = x.reverse.length := by
  let sig' : Signature.{0, 0} := ⟨Unit, fun _ ↦ Bool × ℕ × Bool × ℕ⟩
  let mkNewF' : Bool → ℕ → Bool → ℕ → Atom sig' := fun v₁ w₁ v₂ w₂ ↦ ⟨(), (v₁, w₁, v₂, w₂)⟩
  let C' : DefiniteClause.{0, 0, 0} sig' :=
    { Env := ULift (Bool × ℕ × Bool)
      constraint := {σ | revContract σ.down.1 σ.down.2.2}
      body := fun _ ↦ []
      head := fun σ ↦ mkNewF' σ.down.1 σ.down.2.1 σ.down.2.2 σ.down.2.1 }
  let P' : Program.{0, 0, 0} sig' := {C'}
  let J : Interp sig' := fun _ ⟨v₁, w₁, v₂, w₂⟩ ↦ revContract v₁ v₂ ∧ w₁ = w₂
  let d : Bool → ℕ → Bool → ℕ → Prop := fun _ w₁ _ w₂ ↦ w₁ = w₂
  have hF := revWitnessProgram_faithful
  have hsat := revWitnessProgram_isSatisfiable
  have hJ : P'.Models J := by
    intro C hC
    rcases hC with rfl
    intro σ hσ _
    exact ⟨hσ, rfl⟩
  have hJd : ∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂ :=
    fun _ _ _ _ h ↦ h.2
  have hsound : ∀ v₁ w₁ v₂ w₂,
      (insert (newPredDefClause revMkNewF revMkF revMkP₁ revMkQ₁ revMkP₂ revMkQ₂)
        revWitnessProgram).leastModel.SatisfiesAtom (revMkNewF v₁ w₁ v₂ w₂) →
        P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) := by
    let K : Interp revWitnessSig :=
      revExactInterp (fun v₁ w₁ v₂ w₂ ↦ P'.leastModel.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂))
    have hK : (insert (newPredDefClause revMkNewF revMkF revMkP₁ revMkQ₁ revMkP₂ revMkQ₂)
        revWitnessProgram).Models K := by
      intro C hC
      rcases hC with rfl | hC'
      · rw [newPredDefClause_models_iff]
        intro x y v₁ w₁ v₂ w₂ hf hp₁ hq₁ hp₂ hq₂
        change y = x.reverse at hf
        change v₁ = revIsAsc x at hp₁
        change w₁ = x.length at hq₁
        change v₂ = revIsDesc y at hp₂
        change w₂ = y.length at hq₂
        subst hf hp₁ hq₁ hp₂ hq₂
        have hc : revContract (revIsAsc x) (revIsDesc x.reverse) := revIsAsc_imp_revIsDesc x
        have hlen : x.length = x.reverse.length := List.length_reverse.symm
        rw [← hlen]
        exact P'.leastModel_models C' (Set.mem_singleton C')
          ⟨(revIsAsc x, x.length, revIsDesc x.reverse)⟩ hc (by simp [C'])
      · exact revWitnessProgram_models_exact _ C hC'
    intro v₁ w₁ v₂ w₂ h
    exact Program.leastModel_le_of_models _ hK .newF (v₁, w₁, v₂, w₂) h
  exact strengthened_contract_valid hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2
    hsat hsound hJ hJd

/-- Non-degenerate sharpness counterexample on `List ℤ`: when all hypotheses of
`PaperLib.CHC.strengthened_contract_valid` other than transformation soundness hold, the
strengthened contract conclusion can fail even when `P'` admits a model `J` satisfying
`J(newf) → d`. -/
theorem not_strengthened_contract_without_sound_transformation :
    ∃ (sig sig' : Signature.{0, 0})
      (P : Program.{0, 0, 0} sig) (P' : Program.{0, 0, 0} sig')
      (_mkNewF : Bool → ℕ → Bool → ℕ → Atom sig)
      (mkNewF' : Bool → ℕ → Bool → ℕ → Atom sig')
      (mkF : List ℤ → List ℤ → Atom sig)
      (mkP₁ : List ℤ → Bool → Atom sig) (mkQ₁ : List ℤ → ℕ → Atom sig)
      (mkP₂ : List ℤ → Bool → Atom sig) (mkQ₂ : List ℤ → ℕ → Atom sig)
      (f : List ℤ → List ℤ)
      (p₁ : List ℤ → Bool) (q₁ : List ℤ → ℕ)
      (p₂ : List ℤ → Bool) (q₂ : List ℤ → ℕ)
      (c : Bool → Bool → Prop) (d : Bool → ℕ → Bool → ℕ → Prop)
      (J : Interp sig'),
      (∀ x, P.leastModel.SatisfiesAtom (mkF x (f x))) ∧
      (∀ x, P.leastModel.SatisfiesAtom (mkP₁ x (p₁ x))) ∧
      (∀ x, P.leastModel.SatisfiesAtom (mkQ₁ x (q₁ x))) ∧
      (∀ y, P.leastModel.SatisfiesAtom (mkP₂ y (p₂ y))) ∧
      (∀ y, P.leastModel.SatisfiesAtom (mkQ₂ y (q₂ y))) ∧
      IsSatisfiable P {contractGoal mkF mkP₁ mkP₂ c} ∧
      P'.Models J ∧
      (∀ v₁ w₁ v₂ w₂, J.SatisfiesAtom (mkNewF' v₁ w₁ v₂ w₂) → d v₁ w₁ v₂ w₂) ∧
      ¬ (∀ x : List ℤ, c (p₁ x) (p₂ (f x)) ∧ d (p₁ x) (q₁ x) (p₂ (f x)) (q₂ (f x))) := by
  let sig' : Signature.{0, 0} := ⟨Unit, fun _ ↦ Bool × ℕ × Bool × ℕ⟩
  let P' : Program.{0, 0, 0} sig' := ∅
  let J : Interp sig' := fun _ _ ↦ False
  let mkNewF' : Bool → ℕ → Bool → ℕ → Atom sig' := fun v₁ w₁ v₂ w₂ ↦ ⟨(), (v₁, w₁, v₂, w₂)⟩
  let d : Bool → ℕ → Bool → ℕ → Prop := fun _ _ _ _ ↦ False
  have hF := revWitnessProgram_faithful
  refine ⟨revWitnessSig, sig', revWitnessProgram, P',
    revMkNewF, mkNewF', revMkF, revMkP₁, revMkQ₁, revMkP₂, revMkQ₂,
    List.reverse, revIsAsc, List.length, revIsDesc, List.length,
    revContract, d, J,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2,
    revWitnessProgram_isSatisfiable, ?_, ?_, ?_⟩
  · intro _ hC
    exact False.elim hC
  · intro _ _ _ _ h
    exact h
  · intro h
    exact (h []).2

end StrengtheningSoundness

end PaperLib.CHC
