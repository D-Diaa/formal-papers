module

public import PaperLib.Logic.Modal.DescriptionLogic.Standpoint

/-!
# Syntactic Translation from Standpoint Logic to $\mathsf{S5}_{\mathcal{ALC}^u}$

This module formalizes the syntactic translation from Standpoint Logic over $\mathcal{ALC}^u$
(`PaperLib.Logic.Modal.DescriptionLogic.Standpoint`) into $\mathsf{S5}_{\mathcal{ALC}^u}$
(`ALCS.Concept`, `ALCS.ConceptInclusion`, `ALCS.Ontology` from
`PaperLib.Logic.Modal.DescriptionLogic.Syntax`):
- Syntactic translation `Standpoint.Expr.toALCS` of Boolean standpoint expressions into
  $\mathsf{S5}_{\mathcal{ALC}^u}$-concepts over `(C ⊕ S, R)` and its signature characterization
  `Standpoint.Expr.sigSet_toALCS`.
- Syntactic translation `Standpoint.Concept.toALCS` of standpoint concepts into
  $\mathsf{S5}_{\mathcal{ALC}^u}$-concepts over `(C ⊕ S, R)` and its signature characterization
  `Standpoint.Concept.sigSet_toALCS`.
- Syntactic translation `Standpoint.Inclusion.toALCS` of standpoint concept inclusions into
  $\mathsf{S5}_{\mathcal{ALC}^u}$ concept inclusions and its signature characterization
  `Standpoint.Inclusion.sigSet_toALCS`.
- Proposition-like axioms `Standpoint.propAxiom` and `Standpoint.propAxioms` enforcing global
  uniformity of standpoint atoms across domain objects, together with membership and signature
  characterizations (`Standpoint.mem_propAxioms_iff`, `Standpoint.sigSet_propAxiom`,
  `Standpoint.sigSet_propAxioms`) and a nontriviality witness
  `Standpoint.exists_toALCS_nontrivial`.

## Main declarations

- `Standpoint.Expr.toALCS`, `Standpoint.Expr.sigSet_toALCS`: translation of standpoint
  expressions and its reindexed signature set.
- `Standpoint.Concept.toALCS`, `Standpoint.Concept.sigSet_toALCS`: translation of standpoint
  concepts and its reindexed signature set.
- `Standpoint.Inclusion.toALCS`, `Standpoint.Inclusion.sigSet_toALCS`: translation of standpoint
  inclusions and its reindexed signature set.
- `Standpoint.propAxiom`, `Standpoint.propAxioms`, `Standpoint.mem_propAxioms_iff`,
  `Standpoint.sigSet_propAxiom`, `Standpoint.sigSet_propAxioms`: proposition-like axioms,
  membership, and signature sets.
- `Standpoint.exists_toALCS_nontrivial`: nontriviality witness for the translation.
-/

@[expose] public section

universe u

namespace Standpoint

section TranslationToALCS

variable {C R S : Type u}

/-- Syntactic translation $e^\dagger$ of a standpoint expression `e : Expr S` into an
$\mathsf{S5}_{\mathcal{ALC}^u}$-concept over concept names `C ⊕ S` and role names `R`. -/
def Expr.toALCS : Expr S → ALCS.Concept (C ⊕ S) R
  | .star => .top
  | .atom s => .atom (Sum.inr s)
  | .neg e => .neg e.toALCS
  | .and e₁ e₂ => .and e₁.toALCS e₂.toALCS

lemma Expr.toALCS_def (e : Expr S) :
    (e.toALCS : ALCS.Concept (C ⊕ S) R) = match e with
      | .star => .top
      | .atom s => .atom (Sum.inr s)
      | .neg x => .neg x.toALCS
      | .and x y => .and x.toALCS y.toALCS := by
  cases e <;> rfl

@[simp, grind =] theorem Expr.toALCS_star :
    (Expr.star.toALCS : ALCS.Concept (C ⊕ S) R) = .top := rfl

@[simp, grind =] theorem Expr.toALCS_atom (s : S) :
    ((Expr.atom s).toALCS : ALCS.Concept (C ⊕ S) R) = .atom (Sum.inr s) := rfl

@[simp, grind =] theorem Expr.toALCS_neg (e : Expr S) :
    (e.neg.toALCS : ALCS.Concept (C ⊕ S) R) = .neg e.toALCS := rfl

@[simp, grind =] theorem Expr.toALCS_and (e₁ e₂ : Expr S) :
    ((e₁.and e₂).toALCS : ALCS.Concept (C ⊕ S) R) = .and e₁.toALCS e₂.toALCS := rfl

@[simp, grind =] theorem Expr.toALCS_bot :
    (Expr.bot.toALCS : ALCS.Concept (C ⊕ S) R) = ALCS.Concept.bot := rfl

@[simp, grind =] theorem Expr.toALCS_or (e₁ e₂ : Expr S) :
    ((e₁.or e₂).toALCS : ALCS.Concept (C ⊕ S) R) =
      (e₁.toALCS : ALCS.Concept (C ⊕ S) R).or e₂.toALCS := rfl

@[simp, grind =] theorem Expr.toALCS_imp (e₁ e₂ : Expr S) :
    ((e₁.imp e₂).toALCS : ALCS.Concept (C ⊕ S) R) =
      (e₁.toALCS : ALCS.Concept (C ⊕ S) R).imp e₂.toALCS := rfl

@[simp, grind =] theorem Expr.toALCS_iff (e₁ e₂ : Expr S) :
    ((e₁.iff e₂).toALCS : ALCS.Concept (C ⊕ S) R) =
      (e₁.toALCS : ALCS.Concept (C ⊕ S) R).iff e₂.toALCS := rfl

/-- Signature set of `e.toALCS` equals `Sum.inl ∘ Sum.inr '' e.sigSet`. -/
@[simp, grind =] theorem Expr.sigSet_toALCS (e : Expr S) :
    (e.toALCS : ALCS.Concept (C ⊕ S) R).sigSet = (Sum.inl ∘ Sum.inr) '' e.sigSet := by
  induction e with
  | star | atom _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]

/-- Syntactic translation $C^\dagger$ of a standpoint concept `c : Concept C R S` into an
$\mathsf{S5}_{\mathcal{ALC}^u}$-concept over `(C ⊕ S, R)`, sending $\Box_e F$ to
$\Box(\neg e^\dagger \sqcup F^\dagger)$. -/
def Concept.toALCS : Concept C R S → ALCS.Concept (C ⊕ S) R
  | .atom a => .atom (Sum.inl a)
  | .top => .top
  | .and c d => .and c.toALCS d.toALCS
  | .neg c => .neg c.toALCS
  | .existsRole r c => .existsRole r c.toALCS
  | .existsUniv c => .existsUniv c.toALCS
  | .box e c => ALCS.Concept.box ((e.toALCS : ALCS.Concept (C ⊕ S) R).neg.or c.toALCS)

lemma Concept.toALCS_def (c : Concept C R S) :
    c.toALCS = match c with
      | .atom a => .atom (Sum.inl a)
      | .top => .top
      | .and x y => .and x.toALCS y.toALCS
      | .neg x => .neg x.toALCS
      | .existsRole r x => .existsRole r x.toALCS
      | .existsUniv x => .existsUniv x.toALCS
      | .box e x => ALCS.Concept.box ((e.toALCS : ALCS.Concept (C ⊕ S) R).neg.or x.toALCS) := by
  cases c <;> rfl

@[simp, grind =] theorem Concept.toALCS_atom (a : C) :
    (Concept.atom a : Concept C R S).toALCS = .atom (Sum.inl a) := rfl

@[simp, grind =] theorem Concept.toALCS_top :
    (Concept.top : Concept C R S).toALCS = .top := rfl

@[simp, grind =] theorem Concept.toALCS_and (c d : Concept C R S) :
    (c.and d).toALCS = .and c.toALCS d.toALCS := rfl

@[simp, grind =] theorem Concept.toALCS_neg (c : Concept C R S) :
    c.neg.toALCS = .neg c.toALCS := rfl

@[simp, grind =] theorem Concept.toALCS_existsRole (r : R) (c : Concept C R S) :
    (Concept.existsRole r c).toALCS = .existsRole r c.toALCS := rfl

@[simp, grind =] theorem Concept.toALCS_existsUniv (c : Concept C R S) :
    c.existsUniv.toALCS = .existsUniv c.toALCS := rfl

@[simp, grind =] theorem Concept.toALCS_box (e : Expr S) (c : Concept C R S) :
    (Concept.box e c).toALCS =
      ALCS.Concept.box ((e.toALCS : ALCS.Concept (C ⊕ S) R).neg.or c.toALCS) := rfl

/-- Signature set of `c.toALCS` under the canonical reindexing of `(C ⊕ S) ⊕ R`. -/
@[simp, grind =] theorem Concept.sigSet_toALCS (c : Concept C R S) :
    (c.toALCS : ALCS.Concept (C ⊕ S) R).sigSet =
      Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) '' c.sigSet := by
  induction c with
  | atom a => simp
  | top => simp
  | and c d ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg c ih => simp [ih]
  | existsRole r c ih => simp [ih]
  | existsUniv c ih => simp [ih]
  | box e c ih =>
    simp only [toALCS_box, ALCS.Concept.sigSet_box, ALCS.Concept.sigSet_or,
      ALCS.Concept.sigSet_neg, Expr.sigSet_toALCS, ih, sigSet_box, Set.image_union,
      Set.image_image]
    rfl

/-- Syntactic translation $\alpha^\dagger \coloneqq (\top \sqsubseteq
\Box \forall U. (\neg (e^\dagger \sqcap C^\dagger) \sqcup D^\dagger))$ of a standpoint inclusion
$\alpha = \Box_e(C \sqsubseteq D)$ into an $\mathsf{S5}_{\mathcal{ALC}^u}$ concept inclusion. -/
def Inclusion.toALCS (α : Inclusion C R S) : ALCS.ConceptInclusion (C ⊕ S) R :=
  ⟨.top, ALCS.Concept.box (ALCS.Concept.forallUniv
    ((ALCS.Concept.and α.standpoint.toALCS α.lhs.toALCS).neg.or α.rhs.toALCS))⟩

lemma Inclusion.toALCS_def (α : Inclusion C R S) :
    α.toALCS = ⟨.top, ALCS.Concept.box (ALCS.Concept.forallUniv
      ((ALCS.Concept.and α.standpoint.toALCS α.lhs.toALCS).neg.or α.rhs.toALCS))⟩ := rfl

/-- Signature set of `α.toALCS` equals the reindexed signature set of `α`. -/
@[simp, grind =] theorem Inclusion.sigSet_toALCS (α : Inclusion C R S) :
    (α.toALCS : ALCS.ConceptInclusion (C ⊕ S) R).sigSet =
      Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) '' α.sigSet := by
  simp only [toALCS_def, ALCS.ConceptInclusion.sigSet_mk, ALCS.Concept.sigSet_top,
    Set.empty_union, ALCS.Concept.sigSet_box, ALCS.Concept.sigSet_forallUniv,
    ALCS.Concept.sigSet_or, ALCS.Concept.sigSet_neg, ALCS.Concept.sigSet_and,
    Expr.sigSet_toALCS, Concept.sigSet_toALCS, sigSet_def, Set.image_union, Set.image_image]
  rfl

/-- Proposition-like axiom
$\top \sqsubseteq \Box \forall U. (\exists U. s \leftrightarrow \forall U. s)$
for a primitive standpoint name `s : S`. -/
def propAxiom (s : S) : ALCS.ConceptInclusion (C ⊕ S) R :=
  ⟨.top, ALCS.Concept.box (ALCS.Concept.forallUniv
    ((ALCS.Concept.existsUniv (.atom (Sum.inr s))).iff
      (ALCS.Concept.forallUniv (.atom (Sum.inr s)))))⟩

lemma propAxiom_def (s : S) :
    (propAxiom s : ALCS.ConceptInclusion (C ⊕ S) R) =
      ⟨.top, ALCS.Concept.box (ALCS.Concept.forallUniv
        ((ALCS.Concept.existsUniv (.atom (Sum.inr s))).iff
          (ALCS.Concept.forallUniv (.atom (Sum.inr s)))))⟩ := rfl

/-- Signature set of `propAxiom s` is `{Sum.inl (Sum.inr s)}`. -/
@[simp, grind =] theorem sigSet_propAxiom (s : S) :
    (propAxiom s : ALCS.ConceptInclusion (C ⊕ S) R).sigSet = {Sum.inl (Sum.inr s)} := by
  simp [propAxiom_def]

/-- Finite ontology of proposition-like axioms for a finite set of standpoint names `T`. -/
def propAxioms [DecidableEq C] [DecidableEq R] [DecidableEq S] (T : Finset S) :
    ALCS.Ontology (C ⊕ S) R :=
  T.image propAxiom

lemma propAxioms_def [DecidableEq C] [DecidableEq R] [DecidableEq S] (T : Finset S) :
    (propAxioms T : ALCS.Ontology (C ⊕ S) R) = T.image propAxiom := rfl

@[simp, grind =] theorem mem_propAxioms_iff [DecidableEq C] [DecidableEq R] [DecidableEq S]
    {T : Finset S} {ci : ALCS.ConceptInclusion (C ⊕ S) R} :
    ci ∈ (propAxioms T : ALCS.Ontology (C ⊕ S) R) ↔ ∃ s ∈ T, propAxiom s = ci := by
  simp [propAxioms_def]

/-- Signature set of `propAxioms T` is `(Sum.inl ∘ Sum.inr) '' (T : Set S)`. -/
@[simp, grind =] theorem sigSet_propAxioms [DecidableEq C] [DecidableEq R] [DecidableEq S]
    (T : Finset S) :
    (propAxioms T : ALCS.Ontology (C ⊕ S) R).sigSet = (Sum.inl ∘ Sum.inr) '' (T : Set S) := by
  ext x
  simp only [ALCS.Ontology.mem_sigSet_iff, mem_propAxioms_iff, Set.mem_image, Finset.mem_coe,
    Function.comp_apply]
  constructor
  · rintro ⟨ci, ⟨s, hs, rfl⟩, hx⟩
    rw [sigSet_propAxiom, Set.mem_singleton_iff] at hx
    exact ⟨s, hs, hx.symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨propAxiom s, ⟨s, hs, rfl⟩, by simp⟩

end TranslationToALCS

section Witnesses

/-- Nontriviality witness for the syntactic translation into `ALCS` over `ℕ`. -/
theorem exists_toALCS_nontrivial :
    ∃ (α : Inclusion ℕ ℕ ℕ) (T : Finset ℕ),
      (propAxioms T : ALCS.Ontology (ℕ ⊕ ℕ) ℕ) ≠ ∅ ∧
        (Sum.inl (Sum.inr 0) : (ℕ ⊕ ℕ) ⊕ ℕ) ∈ α.toALCS.sigSet ∧
        (Sum.inl (Sum.inr 0) : (ℕ ⊕ ℕ) ⊕ ℕ) ∈
          (propAxioms T : ALCS.Ontology (ℕ ⊕ ℕ) ℕ).sigSet := by
  refine ⟨⟨.atom 0, .atom 0, .top⟩, {0}, ?_, ?_, ?_⟩
  · intro h
    have hmem : (propAxiom 0 : ALCS.ConceptInclusion (ℕ ⊕ ℕ) ℕ) ∈
        (propAxioms ({0} : Finset ℕ) : ALCS.Ontology (ℕ ⊕ ℕ) ℕ) := by simp
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · simp [Inclusion.sigSet_toALCS]
  · simp

end Witnesses

end Standpoint
