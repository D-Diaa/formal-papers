module

public import PaperLib.Computability.TermRewriting.ACMonomial
public import PaperLib.Computability.TermRewriting.GroundCongruence
public import Mathlib.GroupTheory.Congruence.Defs

/-!
# Mixed Associative-Commutative Signatures, Congruence Closure, and Monomial Bridge

Algebraic and model-theoretic foundations for first-order ground signatures combining
associative-commutative (AC) binary operators `F_AC`, uninterpreted function symbols `F_U` with
arity map `ar : F_U → ℕ`, and constants `C` inside `namespace FirstOrder.Language`.

## Main declarations

* **Mixed AC signature and terms**: `FirstOrder.Language.acUninterpArity`,
  `FirstOrder.Language.acUninterpLang`, `FirstOrder.Language.ACUninterpTerm`,
  `FirstOrder.Language.acConst`, `FirstOrder.Language.acUninterp`, `FirstOrder.Language.acBin`,
  `FirstOrder.Language.ACUninterpTerm.rec`, `FirstOrder.Language.ACUninterpTerm.casesOn`,
  `FirstOrder.Language.acExtendConstLHom`.
* **AC axioms and congruence closure**: `FirstOrder.Language.acCommEq`,
  `FirstOrder.Language.acAssocEq`, `FirstOrder.Language.acFinEquations`,
  `FirstOrder.Language.SatisfiesACAt`, `FirstOrder.Language.satisfies_acFinEquations_iff`,
  `FirstOrder.Language.acCongruenceClosure`, `FirstOrder.Language.acConstDefPairs`,
  `FirstOrder.Language.acCongruenceClosure_conservative_extension`.
* **Pure AC monomial terms and multiset equivalence**: `FirstOrder.Language.acListTerm`,
  `FirstOrder.Language.acListTerm_append`, `FirstOrder.Language.acListTerm_perm`,
  `FirstOrder.Language.acCongruenceClosure_empty_acListTerm_iff`,
  `FirstOrder.Language.acMultisetTerm`,
  `FirstOrder.Language.acCongruenceClosure_acMultisetTerm_eq_acListTerm`,
  `FirstOrder.Language.acCongruenceClosure_empty_acMultisetTerm_iff`,
  `FirstOrder.Language.acRuleTermPairs`, `FirstOrder.Language.acCon_iff_acCongruenceClosure`.
* **Flat embeddings and purified equational presentations**:
  `FirstOrder.Language.FlatApp.toACTerm`, `FirstOrder.Language.FlatEq.toACPair`,
  `FirstOrder.Language.PurifiedEquations`, `FirstOrder.Language.PurifiedEquations.toPairs`,
  `FirstOrder.Language.PurifiedEquations.IsFinite`,
  `FirstOrder.Language.PurifiedEquations.IsFinite.toPairs_finite`.

## Formalization notes

None.
-/

public section

universe u v w w'

namespace FirstOrder.Language

section MixedSignature

/-- Combined arity map assigning arity `2` to AC symbols `F_AC`, `ar h` to uninterpreted
symbols `h : F_U`, and `0` to constants `C`. -/
abbrev acUninterpArity (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    (F_AC ⊕ F_U) ⊕ C → ℕ :=
  Sum.elim (Sum.elim (fun _ ↦ 2) ar) (fun _ ↦ 0)
/-- Arity of an AC binary symbol in `acUninterpArity`. -/
@[simp] theorem acUninterpArity_bin (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (f : F_AC) : acUninterpArity F_AC F_U ar C (Sum.inl (Sum.inl f)) = 2 := rfl
/-- Arity of an uninterpreted function symbol in `acUninterpArity`. -/
@[simp] theorem acUninterpArity_uninterp (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (h : F_U) : acUninterpArity F_AC F_U ar C (Sum.inl (Sum.inr h)) = ar h := rfl
/-- Arity of a constant symbol in `acUninterpArity`. -/
@[simp] theorem acUninterpArity_const (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (c : C) : acUninterpArity F_AC F_U ar C (Sum.inr c) = 0 := rfl

/-- First-order algebraic language with AC binary operators `F_AC`, uninterpreted symbols `F_U`
of arity `ar`, and constants `C`. -/
abbrev acUninterpLang (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    FirstOrder.Language :=
  ofArity ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C)

/-- Ground terms over the mixed AC, uninterpreted, and constant signature. -/
abbrev ACUninterpTerm (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    Type (max u v w) :=
  GroundTerm ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C)

section

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Constant ground term `c` in `ACUninterpTerm F_AC F_U ar C`. -/
def acConst (c : C) : ACUninterpTerm F_AC F_U ar C :=
  Term.func (L := acUninterpLang F_AC F_U ar C) (l := 0) ⟨Sum.inr c, rfl⟩ finZeroElim
/-- Definitional expansion of `acConst`. -/
theorem acConst_def (c : C) :
    acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) c =
      Term.func (L := acUninterpLang F_AC F_U ar C) (l := 0)
        ⟨Sum.inr c, rfl⟩ finZeroElim := by rfl

/-- Uninterpreted function application `h(args)` in `ACUninterpTerm F_AC F_U ar C`. -/
def acUninterp (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    ACUninterpTerm F_AC F_U ar C :=
  Term.func (L := acUninterpLang F_AC F_U ar C) (l := ar h) ⟨Sum.inl (Sum.inr h), rfl⟩ args
/-- Definitional expansion of `acUninterp`. -/
theorem acUninterp_def (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    acUninterp h args =
      Term.func (L := acUninterpLang F_AC F_U ar C) (l := ar h)
        ⟨Sum.inl (Sum.inr h), rfl⟩ args := by rfl

/-- AC binary operator application `f(s, t)` in `ACUninterpTerm F_AC F_U ar C`. -/
def acBin (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) : ACUninterpTerm F_AC F_U ar C :=
  Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2) ⟨Sum.inl (Sum.inl f), rfl⟩ ![s, t]
/-- Definitional expansion of `acBin`. -/
theorem acBin_def (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    acBin f s t =
      Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
        ⟨Sum.inl (Sum.inl f), rfl⟩ ![s, t] := by rfl

/-- `acConst` is injective on `C`. -/
theorem acConst_injective :
    Function.Injective (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) := by
  intro c₁ c₂ h; rw [acConst_def, acConst_def] at h; simp only [Term.func.injEq] at h
  exact Sum.inr.inj (congrArg Subtype.val (eq_of_heq h.2.1))
/-- Two constant terms are equal iff their constants are equal. -/
@[simp] theorem acConst_inj (c₁ c₂ : C) :
    (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) c₁ : ACUninterpTerm F_AC F_U ar C) =
      acConst c₂ ↔ c₁ = c₂ := acConst_injective.eq_iff
/-- Two uninterpreted function applications are equal iff their head symbols and argument tuples
coincide. -/
@[simp] theorem acUninterp_inj {h₁ h₂ : F_U}
    (args₁ : Fin (ar h₁) → ACUninterpTerm F_AC F_U ar C)
    (args₂ : Fin (ar h₂) → ACUninterpTerm F_AC F_U ar C) :
    acUninterp h₁ args₁ = acUninterp h₂ args₂ ↔ h₁ = h₂ ∧ HEq args₁ args₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [acUninterp_def, acUninterp_def] at h; simp only [Term.func.injEq] at h
    rcases h with ⟨har, hsym, hargs⟩
    have hsig : (⟨ar h₁, ⟨Sum.inl (Sum.inr h₁), rfl⟩⟩ :
        Σ n, (acUninterpLang F_AC F_U ar C).Functions n) =
        ⟨ar h₂, ⟨Sum.inl (Sum.inr h₂), rfl⟩⟩ := Sigma.ext har hsym
    exact ⟨Sum.inr.inj (Sum.inl.inj (congrArg (fun x ↦ x.2.1) hsig)), hargs⟩
  · rintro ⟨rfl, hargs⟩; rw [eq_of_heq hargs]
/-- `acUninterp h` is injective on argument tuples for a fixed symbol `h`. -/
theorem acUninterp_injective (h : F_U) :
    Function.Injective (acUninterp (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) h) :=
  fun args₁ args₂ heq ↦ eq_of_heq (acUninterp_inj args₁ args₂ |>.mp heq).2
/-- Two AC binary applications are equal iff their operators and both arguments are equal. -/
@[simp] theorem acBin_inj (f₁ f₂ : F_AC) (s₁ t₁ s₂ t₂ : ACUninterpTerm F_AC F_U ar C) :
    acBin f₁ s₁ t₁ = acBin f₂ s₂ t₂ ↔ f₁ = f₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [acBin_def, acBin_def] at h; simp only [Term.func.injEq] at h
    rcases h with ⟨_, hsym, hargs⟩
    have hf : f₁ = f₂ := Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val (eq_of_heq hsym)))
    have hvec : (![s₁, t₁] : Fin 2 → ACUninterpTerm F_AC F_U ar C) = ![s₂, t₂] := eq_of_heq hargs
    exact ⟨hf, congrFun hvec 0, congrFun hvec 1⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl
/-- Constant terms and AC binary applications are distinct. -/
theorem acConst_ne_acBin (c : C) (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    acConst c ≠ acBin f s t := by
  intro h; rw [acConst_def, acBin_def] at h; simp only [Term.func.injEq] at h
  exact absurd h.1 (by decide)
/-- AC binary applications and constant terms are distinct. -/
theorem acBin_ne_acConst (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) (c : C) :
    acBin f s t ≠ acConst c := (acConst_ne_acBin c f s t).symm
/-- Constant terms and uninterpreted function applications are distinct. -/
theorem acConst_ne_acUninterp (c : C) (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    acConst c ≠ acUninterp h args := by
  intro heq; rw [acConst_def, acUninterp_def] at heq; simp only [Term.func.injEq] at heq
  rcases heq with ⟨har, hsym, _⟩
  have hsig : (⟨0, ⟨Sum.inr c, rfl⟩⟩ :
      Σ n, (acUninterpLang F_AC F_U ar C).Functions n) =
      ⟨ar h, ⟨Sum.inl (Sum.inr h), rfl⟩⟩ := Sigma.ext har hsym
  cases congrArg (fun x ↦ x.2.1) hsig
/-- Uninterpreted function applications and constant terms are distinct. -/
theorem acUninterp_ne_acConst (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) (c : C) :
    acUninterp h args ≠ acConst c := (acConst_ne_acUninterp c h args).symm
/-- AC binary applications and uninterpreted function applications are distinct. -/
theorem acBin_ne_acUninterp (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    acBin f s t ≠ acUninterp h args := by
  intro heq; rw [acBin_def, acUninterp_def] at heq; simp only [Term.func.injEq] at heq
  rcases heq with ⟨har, hsym, _⟩
  have hsig : (⟨2, ⟨Sum.inl (Sum.inl f), rfl⟩⟩ :
      Σ n, (acUninterpLang F_AC F_U ar C).Functions n) =
      ⟨ar h, ⟨Sum.inl (Sum.inr h), rfl⟩⟩ := Sigma.ext har hsym
  cases congrArg (fun x ↦ x.2.1) hsig
/-- Uninterpreted function applications and AC binary applications are distinct. -/
theorem acUninterp_ne_acBin (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) (f : F_AC)
    (s t : ACUninterpTerm F_AC F_U ar C) :
    acUninterp h args ≠ acBin f s t := (acBin_ne_acUninterp f s t h args).symm

/-- Structural depth of a constant term is `0`. -/
@[simp] theorem depth_acConst (c : C) :
    (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) c).depth = 0 := by
  simp [acConst_def, Term.depth_func]

/-- Structural size of a constant term is `1`. -/
@[simp] theorem size_acConst (c : C) :
    (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) c).size = 1 := by
  rw [acConst_def, Term.size_func]; simp

/-- Structural depth of an uninterpreted function application. -/
@[simp] theorem depth_acUninterp (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (acUninterp h args).depth =
      (Finset.univ : Finset (Fin (ar h))).sup fun i ↦ (args i).depth + 1 := by
  rw [acUninterp_def, Term.depth_func]

/-- Structural size of an uninterpreted function application. -/
@[simp] theorem size_acUninterp (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (acUninterp h args).size = 1 + ∑ i : Fin (ar h), (args i).size := by
  rw [acUninterp_def, Term.size_func]

/-- Structural depth of an AC binary application is `max s.depth t.depth + 1`. -/
@[simp] theorem depth_acBin (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    (acBin f s t).depth = max s.depth t.depth + 1 := by
  rw [acBin_def, Term.depth_func, Fin.univ_succ, Finset.sup_cons, Finset.sup_map,
    Fin.univ_succ, Finset.sup_cons, Finset.sup_map, Finset.univ_eq_empty, Finset.sup_empty]
  simp [Nat.add_max_add_right]

/-- Structural size of an AC binary application is `1 + s.size + t.size`. -/
@[simp] theorem size_acBin (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    (acBin f s t).size = 1 + s.size + t.size := by
  rw [acBin_def, Term.size_func, Fin.univ_succ, Finset.sum_cons, Finset.sum_map,
    Fin.univ_succ, Finset.sum_cons, Finset.sum_map, Finset.univ_eq_empty, Finset.sum_empty]
  simp [add_assoc]

/-- Structural recursor on `ACUninterpTerm F_AC F_U ar C` decomposing terms into `acConst`,
`acUninterp`, and `acBin`. -/
@[expose, elab_as_elim]
def ACUninterpTerm.rec {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t)) :
    ∀ t : ACUninterpTerm F_AC F_U ar C, motive t
  | Term.var x => Empty.elim x
  | @Term.func _ _ l f ts => by
    rcases f with ⟨(f | h) | c, hf⟩
    · have hl : l = 2 := hf.symm
      let ts' : Fin 2 → ACUninterpTerm F_AC F_U ar C := fun i ↦ ts (Fin.cast hl.symm i)
      have hEq : Term.func (L := acUninterpLang F_AC F_U ar C) (l := l)
          ⟨.inl (.inl f), hf⟩ ts = acBin f (ts' 0) (ts' 1) := by
        subst hl; rw [acBin_def]; congr 1; ext i; fin_cases i <;> rfl
      exact hEq ▸ bin f (ts' 0) (ts' 1)
        (ACUninterpTerm.rec const uninterp bin (ts (Fin.cast hl.symm 0)))
        (ACUninterpTerm.rec const uninterp bin (ts (Fin.cast hl.symm 1)))
    · have hl : l = ar h := hf.symm
      let ts' : Fin (ar h) → ACUninterpTerm F_AC F_U ar C := fun i ↦ ts (Fin.cast hl.symm i)
      have hEq : Term.func (L := acUninterpLang F_AC F_U ar C) (l := l)
          ⟨.inl (.inr h), hf⟩ ts = acUninterp h ts' := by
        subst hl; exact (acUninterp_def h ts).symm
      exact hEq ▸ uninterp h ts' fun i ↦
        ACUninterpTerm.rec const uninterp bin (ts (Fin.cast hl.symm i))
    · have hEq : Term.func (L := acUninterpLang F_AC F_U ar C) (l := l)
          ⟨.inr c, hf⟩ ts = acConst c := by
        have hl : l = 0 := hf.symm; subst hl
        rw [acConst_def]; congr 1; exact Subsingleton.elim _ _
      exact hEq ▸ const c

private lemma ACUninterpTerm.rec_heq_of_eq {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t))
    {t₁ t₂ : ACUninterpTerm F_AC F_U ar C} (h : t₁ = t₂) :
    HEq (@ACUninterpTerm.rec F_AC F_U ar C motive const uninterp bin t₁)
      (@ACUninterpTerm.rec F_AC F_U ar C motive const uninterp bin t₂) := by
  subst h; rfl

/-- Computation rule for `ACUninterpTerm.rec` on `acConst`. -/
@[simp] theorem ACUninterpTerm.rec_acConst {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t)) (c : C) :
    ACUninterpTerm.rec const uninterp bin (acConst c) = const c := by
  refine eq_of_heq ((ACUninterpTerm.rec_heq_of_eq const uninterp bin (acConst_def c)).trans ?_)
  rw [ACUninterpTerm.rec]; dsimp only; rfl

/-- Computation rule for `ACUninterpTerm.rec` on `acUninterp`. -/
@[simp] theorem ACUninterpTerm.rec_acUninterp {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t))
    (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    ACUninterpTerm.rec const uninterp bin (acUninterp h args) =
      uninterp h args fun i ↦ ACUninterpTerm.rec const uninterp bin (args i) := by
  refine eq_of_heq
    ((ACUninterpTerm.rec_heq_of_eq const uninterp bin (acUninterp_def h args)).trans ?_)
  rw [ACUninterpTerm.rec]; dsimp only; rfl

/-- Computation rule for `ACUninterpTerm.rec` on `acBin`. -/
@[simp] theorem ACUninterpTerm.rec_acBin {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t))
    (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    ACUninterpTerm.rec const uninterp bin (acBin f s t) =
      bin f s t (ACUninterpTerm.rec const uninterp bin s)
        (ACUninterpTerm.rec const uninterp bin t) := by
  refine eq_of_heq ((ACUninterpTerm.rec_heq_of_eq const uninterp bin (acBin_def f s t)).trans ?_)
  rw [ACUninterpTerm.rec]; dsimp only; rfl

/-- Structural induction principle on `ACUninterpTerm F_AC F_U ar C`. -/
@[elab_as_elim]
theorem ACUninterpTerm.induction {motive : ACUninterpTerm F_AC F_U ar C → Prop}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      (∀ i, motive (args i)) → motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C),
      motive s → motive t → motive (acBin f s t))
    (t : ACUninterpTerm F_AC F_U ar C) : motive t :=
  ACUninterpTerm.rec const uninterp bin t

/-- Structural case-analysis helper on `ACUninterpTerm F_AC F_U ar C`. -/
@[expose, elab_as_elim]
def ACUninterpTerm.casesOn {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (t : ACUninterpTerm F_AC F_U ar C)
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C), motive (acBin f s t)) :
    motive t :=
  ACUninterpTerm.rec const (fun h args _ ↦ uninterp h args) (fun f s t _ _ ↦ bin f s t) t

/-- Definitional expansion of `ACUninterpTerm.casesOn`. -/
theorem ACUninterpTerm.casesOn_def {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (t : ACUninterpTerm F_AC F_U ar C)
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C), motive (acBin f s t)) :
    (ACUninterpTerm.casesOn t const uninterp bin : motive t) =
      ACUninterpTerm.rec const (fun h args _ ↦ uninterp h args) (fun f s t _ _ ↦ bin f s t) t :=
  rfl

/-- Computation rule for `ACUninterpTerm.casesOn` on `acConst c`. -/
@[simp] theorem ACUninterpTerm.casesOn_acConst {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C), motive (acBin f s t))
    (c : C) :
    (ACUninterpTerm.casesOn (acConst c) const uninterp bin : motive (acConst c)) = const c := by
  rw [ACUninterpTerm.casesOn_def, ACUninterpTerm.rec_acConst]

/-- Computation rule for `ACUninterpTerm.casesOn` on `acUninterp h args`. -/
@[simp] theorem ACUninterpTerm.casesOn_acUninterp {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C), motive (acBin f s t))
    (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (ACUninterpTerm.casesOn (acUninterp h args) const uninterp bin :
        motive (acUninterp h args)) =
      uninterp h args := by
  rw [ACUninterpTerm.casesOn_def, ACUninterpTerm.rec_acUninterp]

/-- Computation rule for `ACUninterpTerm.casesOn` on `acBin f s t`. -/
@[simp] theorem ACUninterpTerm.casesOn_acBin {motive : ACUninterpTerm F_AC F_U ar C → Sort*}
    (const : ∀ c : C, motive (acConst c))
    (uninterp : ∀ (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C),
      motive (acUninterp h args))
    (bin : ∀ (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C), motive (acBin f s t))
    (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    (ACUninterpTerm.casesOn (acBin f s t) const uninterp bin : motive (acBin f s t)) =
      bin f s t := by
  rw [ACUninterpTerm.casesOn_def, ACUninterpTerm.rec_acBin]

end

/-- Canonical language homomorphism adjoining auxiliary constants `Aux` to `acUninterpLang`. -/
def acExtendConstLHom (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (Aux : Type w') :
    acUninterpLang F_AC F_U ar C →ᴸ acUninterpLang F_AC F_U ar (C ⊕ Aux) where
  onFunction {_} f :=
    ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨(f' | h) | c, hf⟩ <;> exact hf⟩
  onRelation {_} r := Empty.elim r

/-- Definitional expansion of `acExtendConstLHom`. -/
theorem acExtendConstLHom_def (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (Aux : Type w') :
    acExtendConstLHom F_AC F_U ar C Aux =
      ⟨fun {_} f ↦ ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨(f' | h) | c, hf⟩ <;> exact hf⟩,
        fun {_} r ↦ Empty.elim r⟩ := by rfl

/-- Action of `acExtendConstLHom` on function symbols. -/
@[simp] theorem acExtendConstLHom_onFunction (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ)
    (C : Type w) (Aux : Type w') {n : ℕ} (f : (acUninterpLang F_AC F_U ar C).Functions n) :
    (acExtendConstLHom F_AC F_U ar C Aux).onFunction f =
      ⟨Sum.map id Sum.inl f.1, by rcases f with ⟨(f' | h) | c, hf⟩ <;> exact hf⟩ := by rfl

/-- `acExtendConstLHom` is an injective language homomorphism. -/
theorem acExtendConstLHom_injective (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (Aux : Type w') : (acExtendConstLHom F_AC F_U ar C Aux).Injective where
  onFunction {_} f₁ f₂ h := by
    have h1 : Sum.map id (Sum.inl (α := C) (β := Aux)) f₁.1 = Sum.map id Sum.inl f₂.1 :=
      congrArg Subtype.val h
    rcases f₁ with ⟨(f₁ | h₁) | c₁, hf₁⟩ <;> rcases f₂ with ⟨(f₂ | h₂) | c₂, hf₂⟩ <;>
      cases h1 <;> rfl
  onRelation {_} r := Empty.elim r

/-- Action of `acExtendConstLHom` on constant terms `acConst c`. -/
@[simp] theorem acExtendConstLHom_onTerm_acConst {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ}
    {C : Type w} {Aux : Type w'} (c : C) :
    (acExtendConstLHom F_AC F_U ar C Aux).onTerm (acConst c) = acConst (Sum.inl c) := by
  rw [acConst_def, acConst_def, LHom.onTerm]; congr 1; exact Subsingleton.elim _ _

/-- Action of `acExtendConstLHom` on uninterpreted applications `acUninterp h args`. -/
@[simp] theorem acExtendConstLHom_onTerm_acUninterp {F_AC : Type u} {F_U : Type v}
    {ar : F_U → ℕ} {C : Type w} {Aux : Type w'} (h : F_U)
    (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (acExtendConstLHom F_AC F_U ar C Aux).onTerm (acUninterp h args) =
      acUninterp h fun i ↦ (acExtendConstLHom F_AC F_U ar C Aux).onTerm (args i) := by rfl

/-- Action of `acExtendConstLHom` on AC binary applications `acBin f s t`. -/
@[simp] theorem acExtendConstLHom_onTerm_acBin {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ}
    {C : Type w} {Aux : Type w'} (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    (acExtendConstLHom F_AC F_U ar C Aux).onTerm (acBin f s t) =
      acBin f ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s)
        ((acExtendConstLHom F_AC F_U ar C Aux).onTerm t) := by
  rw [acBin_def, acBin_def, LHom.onTerm]; congr 1; ext i; fin_cases i <;> rfl

end MixedSignature

section ACCongruenceClosure

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Commutativity equation `f(x₀, x₁) ≈ f(x₁, x₀)` for an AC binary operator `f : F_AC`. -/
def acCommEq (f : F_AC) : (acUninterpLang F_AC F_U ar C).FinEquation :=
  ⟨2,
    Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
      ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 0, Term.var 1],
    Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
      ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 1, Term.var 0]⟩
/-- Definitional expansion of `acCommEq`. -/
theorem acCommEq_def (f : F_AC) :
    acCommEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f =
      ⟨2,
        Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
          ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 0, Term.var 1],
        Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
          ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 1, Term.var 0]⟩ := by rfl

/-- Associativity equation `f(f(x₀, x₁), x₂) ≈ f(x₀, f(x₁, x₂))` for `f : F_AC`. -/
def acAssocEq (f : F_AC) : (acUninterpLang F_AC F_U ar C).FinEquation :=
  ⟨3,
    Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2) ⟨Sum.inl (Sum.inl f), rfl⟩
      ![Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
          ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 0, Term.var 1], Term.var 2],
    Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2) ⟨Sum.inl (Sum.inl f), rfl⟩
      ![Term.var 0, Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
          ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 1, Term.var 2] ]⟩
/-- Definitional expansion of `acAssocEq`. -/
theorem acAssocEq_def (f : F_AC) :
    acAssocEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f =
      ⟨3,
        Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2) ⟨Sum.inl (Sum.inl f), rfl⟩
          ![Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
              ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 0, Term.var 1], Term.var 2],
        Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2) ⟨Sum.inl (Sum.inl f), rfl⟩
          ![Term.var 0, Term.func (L := acUninterpLang F_AC F_U ar C) (l := 2)
              ⟨Sum.inl (Sum.inl f), rfl⟩ ![Term.var 1, Term.var 2] ]⟩ := by rfl

/-- Set of all commutativity and associativity equations for `F_AC` over `acUninterpLang`. -/
def acFinEquations (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    Set (acUninterpLang F_AC F_U ar C).FinEquation :=
  Set.range (acCommEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) ∪
    Set.range (acAssocEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C))
/-- Definitional expansion of `acFinEquations`. -/
theorem acFinEquations_def (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    acFinEquations F_AC F_U ar C =
      Set.range (acCommEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) ∪
        Set.range (acAssocEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)) := by rfl
/-- Membership characterization for `acFinEquations`. -/
@[simp, grind =] theorem mem_acFinEquations_iff
    {e : (acUninterpLang F_AC F_U ar C).FinEquation} :
    e ∈ acFinEquations F_AC F_U ar C ↔
      (∃ f : F_AC, acCommEq f = e) ∨ ∃ f : F_AC, acAssocEq f = e := by rfl
/-- Every commutativity equation `acCommEq f` belongs to `acFinEquations`. -/
theorem acCommEq_mem_acFinEquations (f : F_AC) :
    acCommEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f ∈
      acFinEquations F_AC F_U ar C := Or.inl ⟨f, rfl⟩
/-- Every associativity equation `acAssocEq f` belongs to `acFinEquations`. -/
theorem acAssocEq_mem_acFinEquations (f : F_AC) :
    acAssocEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f ∈
      acFinEquations F_AC F_U ar C := Or.inr ⟨f, rfl⟩

/-- Semantic interpretation of a constant `c : C` in an `acUninterpLang`-structure. -/
def acConstVal {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (c : C) : M :=
  Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := 0) ⟨Sum.inr c, rfl⟩ finZeroElim
/-- Definitional expansion of `acConstVal`. -/
theorem acConstVal_def {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (c : C) :
    acConstVal (F_AC := F_AC) (F_U := F_U) (ar := ar) (M := M) c =
      Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := 0)
        ⟨Sum.inr c, rfl⟩ finZeroElim := by rfl

/-- Semantic interpretation of an uninterpreted symbol `h : F_U` in `M`. -/
def acUninterpMap {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (h : F_U)
    (x : Fin (ar h) → M) : M :=
  Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := ar h) ⟨Sum.inl (Sum.inr h), rfl⟩ x
/-- Definitional expansion of `acUninterpMap`. -/
theorem acUninterpMap_def {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (h : F_U)
    (x : Fin (ar h) → M) :
    acUninterpMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) h x =
      Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := ar h)
        ⟨Sum.inl (Sum.inr h), rfl⟩ x := by rfl

/-- Semantic interpretation of an AC binary operator `f : F_AC` in `M`. -/
def acBinMap {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC) (x y : M) : M :=
  Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := 2) ⟨Sum.inl (Sum.inl f), rfl⟩ ![x, y]
/-- Definitional expansion of `acBinMap`. -/
theorem acBinMap_def {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC)
    (x y : M) :
    acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
      Structure.funMap (L := acUninterpLang F_AC F_U ar C) (n := 2)
        ⟨Sum.inl (Sum.inl f), rfl⟩ ![x, y] := by rfl

/-- Realization of `acConst c` in `M`. -/
@[simp] theorem realize_acConst {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M]
    (v : Empty → M) (c : C) :
    (acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) c).realize v =
      acConstVal (F_AC := F_AC) (F_U := F_U) (ar := ar) c := by
  rw [acConst_def, Term.realize_func, acConstVal_def]; congr 1; exact Subsingleton.elim _ _

/-- Realization of `acUninterp h args` in `M`. -/
@[simp] theorem realize_acUninterp {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M]
    (v : Empty → M) (h : F_U) (args : Fin (ar h) → ACUninterpTerm F_AC F_U ar C) :
    (acUninterp h args).realize v =
      acUninterpMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) h
        fun i ↦ (args i).realize v := by
  rw [acUninterp_def, Term.realize_func, acUninterpMap_def]

/-- Realization of `acBin f s t` in `M`. -/
@[simp] theorem realize_acBin {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M]
    (v : Empty → M) (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    (acBin f s t).realize v =
      acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
        (s.realize v) (t.realize v) := by
  rw [acBin_def, Term.realize_func, acBinMap_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Construct an `(acUninterpLang F_AC F_U ar C).Structure M` from interpretations of AC binary
operators, uninterpreted symbols, and constants. -/
@[expose, reducible]
def mkACUninterpStructure {M : Type*} (binOp : F_AC → M → M → M)
    (uninterpOp : ∀ h : F_U, (Fin (ar h) → M) → M) (constOp : C → M) :
    (acUninterpLang F_AC F_U ar C).Structure M where
  funMap {n} s x := match s with
    | ⟨.inl (.inl f), h⟩ =>
      have hn : 2 = n := h
      binOp f (x (Fin.cast hn 0)) (x (Fin.cast hn 1))
    | ⟨.inl (.inr u), h⟩ =>
      have hn : ar u = n := h
      uninterpOp u (fun i ↦ x (Fin.cast hn i))
    | ⟨.inr c, _⟩ => constOp c
  RelMap {_} r := Empty.elim r

/-- Evaluation of `acBinMap` in `mkACUninterpStructure`. -/
@[simp] theorem acBinMap_mkACUninterpStructure {M : Type*} (binOp : F_AC → M → M → M)
    (uninterpOp : ∀ h : F_U, (Fin (ar h) → M) → M) (constOp : C → M) (f : F_AC) (x y : M) :
    @acBinMap F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp) f x y =
      binOp f x y := by
  rw [@acBinMap_def F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp)]
  rfl

/-- Evaluation of `acUninterpMap` in `mkACUninterpStructure`. -/
@[simp] theorem acUninterpMap_mkACUninterpStructure {M : Type*} (binOp : F_AC → M → M → M)
    (uninterpOp : ∀ h : F_U, (Fin (ar h) → M) → M) (constOp : C → M) (h : F_U)
    (x : Fin (ar h) → M) :
    @acUninterpMap F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp) h x =
      uninterpOp h x := by
  rw [@acUninterpMap_def F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp)]; rfl

/-- Evaluation of `acConstVal` in `mkACUninterpStructure`. -/
@[simp] theorem acConstVal_mkACUninterpStructure {M : Type*} (binOp : F_AC → M → M → M)
    (uninterpOp : ∀ h : F_U, (Fin (ar h) → M) → M) (constOp : C → M) (c : C) :
    @acConstVal F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp) c =
      constOp c := by
  rw [@acConstVal_def F_AC F_U ar C M (mkACUninterpStructure binOp uninterpOp constOp)]; rfl

/-- Predicate asserting that `f : F_AC` acts associatively and commutatively on `M`. -/
def SatisfiesACAt (M : Type*) [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC) : Prop :=
  ∀ x y z : M,
    acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x ∧
      acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
          (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
          (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z)

/-- Definitional expansion of `SatisfiesACAt`. -/
theorem satisfiesACAt_def (M : Type*) [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC) :
    SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f =
      (∀ x y z : M,
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
            acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x ∧
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
            acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z)) := by rfl

/-- Characterization of `SatisfiesACAt M f`. -/
@[simp, grind =] theorem satisfiesACAt_iff {M : Type*}
    [(acUninterpLang F_AC F_U ar C).Structure M] {f : F_AC} :
    SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f ↔
      ∀ x y z : M,
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
            acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x ∧
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
            acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z) := by rfl

/-- Commutativity extracted from `SatisfiesACAt M f`. -/
theorem SatisfiesACAt.comm {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] {f : F_AC}
    (hf : SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f) (x y : M) :
    acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
      acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x :=
  (satisfiesACAt_iff.mp hf x y x).1

/-- Associativity extracted from `SatisfiesACAt M f`. -/
theorem SatisfiesACAt.assoc {M : Type*} [(acUninterpLang F_AC F_U ar C).Structure M] {f : F_AC}
    (hf : SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f) (x y z : M) :
    acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
        (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
      acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
        (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z) :=
  (satisfiesACAt_iff.mp hf x y z).2

private abbrev acBinSym (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) (f : F_AC) :
    (acUninterpLang F_AC F_U ar C).Functions 2 := ⟨Sum.inl (Sum.inl f), rfl⟩

private lemma satisfiesEquation_acCommEq_iff (M : Type*)
    [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC) :
    SatisfiesEquation M (acCommEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f).2.1
        (acCommEq f).2.2 ↔
      ∀ x y : M, acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x := by
  have h : ∀ e : (acUninterpLang F_AC F_U ar C).FinEquation,
      e = ⟨2, Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1],
        Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 0]⟩ →
      (SatisfiesEquation M e.2.1 e.2.2 ↔
        ∀ x y : M, acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y =
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y x) := by
    rintro _ rfl
    have hval : ∀ v : Fin 2 → M,
        ((Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1]).realize v =
          (Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 0]).realize v) ↔
        (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f (v 0) (v 1) =
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f (v 1) (v 0)) := by
      intro v; simp only [Term.realize_func, acBinMap_def]
      have h1 : (fun i : Fin 2 ↦ Term.realize v
          ((![Term.var 0, Term.var 1] : Fin 2 → (acUninterpLang F_AC F_U ar C).Term (Fin 2)) i)) =
          ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> simp
      have h2 : (fun i : Fin 2 ↦ Term.realize v
          ((![Term.var 1, Term.var 0] : Fin 2 → (acUninterpLang F_AC F_U ar C).Term (Fin 2)) i)) =
          ![v 1, v 0] := funext fun i ↦ by fin_cases i <;> simp
      rw [h1, h2]
    exact ⟨fun h x y ↦ (hval ![x, y]).mp (h ![x, y]), fun h v ↦ (hval v).mpr (h (v 0) (v 1))⟩
  exact h (acCommEq f) (acCommEq_def f)

private lemma satisfiesEquation_acAssocEq_iff (M : Type*)
    [(acUninterpLang F_AC F_U ar C).Structure M] (f : F_AC) :
    SatisfiesEquation M (acAssocEq (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f).2.1
        (acAssocEq f).2.2 ↔
      ∀ x y z : M,
        acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
            (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
            (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z) := by
  have h : ∀ e : (acUninterpLang F_AC F_U ar C).FinEquation,
      e = ⟨3,
        Term.func (acBinSym F_AC F_U ar C f)
          ![Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1], Term.var 2],
        Term.func (acBinSym F_AC F_U ar C f)
          ![Term.var 0, Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 2] ]⟩ →
      (SatisfiesEquation M e.2.1 e.2.2 ↔
        ∀ x y z : M,
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x y) z =
            acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f x
              (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f y z)) := by
    rintro _ rfl
    have hval : ∀ v : Fin 3 → M,
        ((Term.func (acBinSym F_AC F_U ar C f)
          ![Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1],
            Term.var 2]).realize v =
          (Term.func (acBinSym F_AC F_U ar C f)
          ![Term.var 0, Term.func (acBinSym F_AC F_U ar C f)
            ![Term.var 1, Term.var 2] ]).realize v) ↔
        (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f
            (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f (v 0) (v 1)) (v 2) =
          acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f (v 0)
            (acBinMap (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) f (v 1) (v 2))) := by
      intro v; simp only [Term.realize_func, acBinMap_def]
      have h1 : (fun i : Fin 2 ↦ Term.realize v
          (![Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1], Term.var 2] i)) =
          ![Structure.funMap (acBinSym F_AC F_U ar C f) ![v 0, v 1], v 2] := by
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Term.realize_func]
          congr 1; funext j; fin_cases j <;> simp
        · simp
      have h2 : (fun i : Fin 2 ↦ Term.realize v
          (![Term.var 0, Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 2] ] i)) =
          ![v 0, Structure.funMap (acBinSym F_AC F_U ar C f) ![v 1, v 2] ] := by
        funext i; fin_cases i
        · simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Term.realize_func]
          congr 1; funext j; fin_cases j <;> simp
      rw [h1, h2]
    exact ⟨fun h x y z ↦ (hval ![x, y, z]).mp (h ![x, y, z]),
      fun h v ↦ (hval v).mpr (h (v 0) (v 1) (v 2))⟩
  exact h (acAssocEq f) (acAssocEq_def f)

/-- `M` satisfies `acFinEquations` iff every `f : F_AC` satisfies `SatisfiesACAt M f`. -/
theorem satisfies_acFinEquations_iff (M : Type*)
    [(acUninterpLang F_AC F_U ar C).Structure M] :
    (∀ e ∈ acFinEquations F_AC F_U ar C, SatisfiesEquation M e.2.1 e.2.2) ↔
      ∀ f : F_AC, SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f := by
  refine ⟨fun h f ↦ satisfiesACAt_iff.mpr fun x y z ↦ ?_, fun h e he ↦ ?_⟩
  · exact ⟨(satisfiesEquation_acCommEq_iff M f).mp (h _ (acCommEq_mem_acFinEquations f)) x y,
      (satisfiesEquation_acAssocEq_iff M f).mp (h _ (acAssocEq_mem_acFinEquations f)) x y z⟩
  · rcases he with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact (satisfiesEquation_acCommEq_iff M f).mpr fun x y ↦ (h f).comm x y
    · exact (satisfiesEquation_acAssocEq_iff M f).mpr fun x y z ↦ (h f).assoc x y z

/-- Ground congruence closure modulo AC axioms `acFinEquations` and ground equations `S`. -/
@[expose, reducible]
def acCongruenceClosure (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    (acUninterpLang F_AC F_U ar C).Congruence (ACUninterpTerm F_AC F_U ar C) :=
  Congruence.semanticCongruenceClosure (acUninterpLang F_AC F_U ar C)
    (acFinEquations F_AC F_U ar C) S

/-- Definitional expansion of `acCongruenceClosure`. -/
theorem acCongruenceClosure_def (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    acCongruenceClosure F_AC F_U ar C S =
      Congruence.semanticCongruenceClosure (acUninterpLang F_AC F_U ar C)
        (acFinEquations F_AC F_U ar C) S := by rfl

/-- Universal property of `acCongruenceClosure F_AC F_U ar C S` in the congruence lattice. -/
@[grind =] theorem acCongruenceClosure_le_iff
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {c : (acUninterpLang F_AC F_U ar C).Congruence (ACUninterpTerm F_AC F_U ar C)} :
    acCongruenceClosure F_AC F_U ar C S ≤ c ↔
      (∀ p ∈ S, c p.1 p.2) ∧
        ∀ e ∈ acFinEquations F_AC F_U ar C,
          ∀ σ : Fin e.1 → ACUninterpTerm F_AC F_U ar C, c (e.2.1.subst σ) (e.2.2.subst σ) := by
  rw [acCongruenceClosure_def, Congruence.semanticCongruenceClosure_le_iff]

/-- Polymorphic soundness of `acCongruenceClosure` across all universes `Type w'`. -/
theorem groundRealize_eq_of_acCongruenceClosure
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {M : Type w'} [(acUninterpLang F_AC F_U ar C).Structure M]
    (hAC : ∀ f : F_AC, SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f)
    (hS : GroundModels M S) {t₁ t₂ : ACUninterpTerm F_AC F_U ar C}
    (h : acCongruenceClosure F_AC F_U ar C S t₁ t₂) :
    t₁.realize (Empty.elim : Empty → M) = t₂.realize (Empty.elim : Empty → M) :=
  groundRealize_eq_of_semanticCongruenceClosure
    ((satisfies_acFinEquations_iff M).mpr hAC) hS h

/-- Birkhoff semantic characterization of `acCongruenceClosure`. -/
theorem acCongruenceClosure_iff
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {t₁ t₂ : ACUninterpTerm F_AC F_U ar C} :
    acCongruenceClosure F_AC F_U ar C S t₁ t₂ ↔
      ∀ (M : Type (max u v w)) [(acUninterpLang F_AC F_U ar C).Structure M],
        (∀ f : F_AC, SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) M f) →
        GroundModels M S →
        t₁.realize (Empty.elim : Empty → M) = t₂.realize (Empty.elim : Empty → M) := by
  rw [acCongruenceClosure_def, semanticCongruenceClosure_iff_groundEntails, groundEntails_iff]
  exact forall₂_congr fun M _ ↦ imp_congr_left (satisfies_acFinEquations_iff M)

/-- Reflexivity of `acCongruenceClosure`. -/
theorem acCongruenceClosure_refl
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar C S t t := (acCongruenceClosure F_AC F_U ar C S).refl t
/-- Symmetry of `acCongruenceClosure`. -/
theorem acCongruenceClosure_symm
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {t₁ t₂ : ACUninterpTerm F_AC F_U ar C}
    (h : acCongruenceClosure F_AC F_U ar C S t₁ t₂) :
    acCongruenceClosure F_AC F_U ar C S t₂ t₁ := (acCongruenceClosure F_AC F_U ar C S).symm h
/-- Transitivity of `acCongruenceClosure`. -/
theorem acCongruenceClosure_trans
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {t₁ t₂ t₃ : ACUninterpTerm F_AC F_U ar C}
    (h₁ : acCongruenceClosure F_AC F_U ar C S t₁ t₂)
    (h₂ : acCongruenceClosure F_AC F_U ar C S t₂ t₃) :
    acCongruenceClosure F_AC F_U ar C S t₁ t₃ := (acCongruenceClosure F_AC F_U ar C S).trans h₁ h₂
/-- Every ground pair `(t₁, t₂) ∈ S` lies in `acCongruenceClosure F_AC F_U ar C S`. -/
theorem acCongruenceClosure_of_mem
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    {t₁ t₂ : ACUninterpTerm F_AC F_U ar C} (h : (t₁, t₂) ∈ S) :
    acCongruenceClosure F_AC F_U ar C S t₁ t₂ := Congruence.semanticCongruenceClosure_of_mem h
/-- Monotonicity of `acCongruenceClosure` under subset inclusion. -/
theorem acCongruenceClosure_mono
    {S₁ S₂ : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)} (h : S₁ ⊆ S₂) :
    acCongruenceClosure F_AC F_U ar C S₁ ≤ acCongruenceClosure F_AC F_U ar C S₂ :=
  Congruence.semanticCongruenceClosure_mono Set.Subset.rfl h
/-- Binary union distributes as join for `acCongruenceClosure`. -/
theorem acCongruenceClosure_union
    (S₁ S₂ : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    acCongruenceClosure F_AC F_U ar C (S₁ ∪ S₂) =
      acCongruenceClosure F_AC F_U ar C S₁ ⊔ acCongruenceClosure F_AC F_U ar C S₂ := by
  refine le_antisymm ?_ (sup_le (acCongruenceClosure_mono Set.subset_union_left)
    (acCongruenceClosure_mono Set.subset_union_right))
  rw [acCongruenceClosure_le_iff]
  have hle1 : acCongruenceClosure F_AC F_U ar C S₁ ≤
      acCongruenceClosure F_AC F_U ar C S₁ ⊔ acCongruenceClosure F_AC F_U ar C S₂ := le_sup_left
  have hle2 : acCongruenceClosure F_AC F_U ar C S₂ ≤
      acCongruenceClosure F_AC F_U ar C S₁ ⊔ acCongruenceClosure F_AC F_U ar C S₂ := le_sup_right
  refine ⟨fun p hp ↦ hp.elim (fun h1 ↦ hle1 (acCongruenceClosure_of_mem h1))
    (fun h2 ↦ hle2 (acCongruenceClosure_of_mem h2)),
    fun e he σ ↦ hle1 (Congruence.semanticCongruenceClosure_of_finEquation_subst he σ)⟩
/-- Commutativity law `acBin f s t ~ acBin f t s` in `acCongruenceClosure`. -/
theorem acCongruenceClosure_comm
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) (s t : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar C S (acBin f s t) (acBin f t s) := by
  have h := Congruence.semanticCongruenceClosure_of_finEquation_subst
    (L := acUninterpLang F_AC F_U ar C) (S := S) (acCommEq_mem_acFinEquations f) ![s, t]
  have hsub : ∀ e : (acUninterpLang F_AC F_U ar C).FinEquation,
      e = ⟨2, Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1],
        Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 0]⟩ →
      ∀ (h2 : e.1 = 2),
        e.2.1.subst (fun i ↦ ![s, t] (Fin.cast h2 i)) = acBin f s t ∧
        e.2.2.subst (fun i ↦ ![s, t] (Fin.cast h2 i)) = acBin f t s := by
    rintro _ rfl h2; refine ⟨?_, ?_⟩ <;>
      · rw [acBin_def]; dsimp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl
  obtain ⟨hl, hr⟩ := hsub (acCommEq f) (acCommEq_def f) rfl
  exact Eq.mp (congrArg₂ (acCongruenceClosure F_AC F_U ar C S) hl hr) h
/-- Associativity law `acBin f (acBin f s t) u ~ acBin f s (acBin f t u)` in
`acCongruenceClosure`. -/
theorem acCongruenceClosure_assoc
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) (s t u : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar C S (acBin f (acBin f s t) u) (acBin f s (acBin f t u)) := by
  have h := Congruence.semanticCongruenceClosure_of_finEquation_subst
    (L := acUninterpLang F_AC F_U ar C) (S := S) (acAssocEq_mem_acFinEquations f) ![s, t, u]
  have hsub : ∀ e : (acUninterpLang F_AC F_U ar C).FinEquation,
      e = ⟨3,
        Term.func (acBinSym F_AC F_U ar C f)
          ![Term.func (acBinSym F_AC F_U ar C f) ![Term.var 0, Term.var 1], Term.var 2],
        Term.func (acBinSym F_AC F_U ar C f)
          ![Term.var 0, Term.func (acBinSym F_AC F_U ar C f) ![Term.var 1, Term.var 2] ]⟩ →
      ∀ (h3 : e.1 = 3),
        e.2.1.subst (fun i ↦ ![s, t, u] (Fin.cast h3 i)) = acBin f (acBin f s t) u ∧
        e.2.2.subst (fun i ↦ ![s, t, u] (Fin.cast h3 i)) = acBin f s (acBin f t u) := by
    rintro _ rfl h3; refine ⟨?_, ?_⟩ <;>
      · rw [acBin_def, acBin_def]; dsimp only [Term.subst]; congr 1; funext i; fin_cases i <;>
          first
          | rfl
          | (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              Term.subst]; congr 1; funext j; fin_cases j <;> rfl)
  obtain ⟨hl, hr⟩ := hsub (acAssocEq f) (acAssocEq_def f) rfl
  exact Eq.mp (congrArg₂ (acCongruenceClosure F_AC F_U ar C S) hl hr) h

/-- Congruence rule for AC binary applications `acBin`. -/
theorem acCongruenceClosure_bin_congr
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    (f : F_AC) {s₁ s₂ t₁ t₂ : ACUninterpTerm F_AC F_U ar C}
    (hs : acCongruenceClosure F_AC F_U ar C S s₁ s₂)
    (ht : acCongruenceClosure F_AC F_U ar C S t₁ t₂) :
    acCongruenceClosure F_AC F_U ar C S (acBin f s₁ t₁) (acBin f s₂ t₂) := by
  rw [acBin_def, acBin_def]
  refine Congruence.semanticCongruenceClosure_fun_equiv
    (L := acUninterpLang F_AC F_U ar C) (n := 2) (acBinSym F_AC F_U ar C f) fun i ↦ ?_
  fin_cases i <;> [exact hs; exact ht]

/-- Congruence rule for uninterpreted function applications `acUninterp`. -/
theorem acCongruenceClosure_uninterp_congr
    {S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)}
    (h : F_U) {args₁ args₂ : Fin (ar h) → ACUninterpTerm F_AC F_U ar C}
    (hargs : ∀ i, acCongruenceClosure F_AC F_U ar C S (args₁ i) (args₂ i)) :
    acCongruenceClosure F_AC F_U ar C S (acUninterp h args₁) (acUninterp h args₂) := by
  rw [acUninterp_def, acUninterp_def]
  exact Congruence.semanticCongruenceClosure_fun_equiv
    (L := acUninterpLang F_AC F_U ar C) (n := ar h) ⟨Sum.inl (Sum.inr h), rfl⟩ hargs

/-- Uninterpreted ground congruence closure is contained in `acCongruenceClosure`. -/
theorem groundCongruenceClosure_le_acCongruenceClosure (F_AC : Type u) (F_U : Type v)
    (ar : F_U → ℕ) (C : Type w)
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C)) :
    Congruence.groundCongruenceClosure (acUninterpLang F_AC F_U ar C) S ≤
      acCongruenceClosure F_AC F_U ar C S :=
  Congruence.groundCongruenceClosure_le_semanticCongruenceClosure
    (acUninterpLang F_AC F_U ar C) (acFinEquations F_AC F_U ar C) S

/-- Ground definitional pairs `(acConst (Sum.inr u), φ.onTerm (defs u))` for auxiliary constants
`u : Aux`. -/
def acConstDefPairs {Aux : Type w'} (defs : Aux → ACUninterpTerm F_AC F_U ar C) :
    Set (ACUninterpTerm F_AC F_U ar (C ⊕ Aux) × ACUninterpTerm F_AC F_U ar (C ⊕ Aux)) :=
  Set.range fun u ↦ (acConst (Sum.inr u), (acExtendConstLHom F_AC F_U ar C Aux).onTerm (defs u))

/-- Definitional expansion of `acConstDefPairs`. -/
theorem acConstDefPairs_def {Aux : Type w'} (defs : Aux → ACUninterpTerm F_AC F_U ar C) :
    acConstDefPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) defs =
      Set.range fun u ↦
        (acConst (Sum.inr u),
          (acExtendConstLHom F_AC F_U ar C Aux).onTerm (defs u)) := by rfl

/-- Membership characterization for `acConstDefPairs`. -/
@[simp, grind =] theorem mem_acConstDefPairs_iff {Aux : Type w'}
    (defs : Aux → ACUninterpTerm F_AC F_U ar C)
    {p : ACUninterpTerm F_AC F_U ar (C ⊕ Aux) × ACUninterpTerm F_AC F_U ar (C ⊕ Aux)} :
    p ∈ acConstDefPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) defs ↔
      ∃ u : Aux,
        p = (acConst (Sum.inr u), (acExtendConstLHom F_AC F_U ar C Aux).onTerm (defs u)) := by
  simp [acConstDefPairs_def, eq_comm]

private def acExtendConstLEquiv (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w)
    (Aux : Type w') :
    ofArity (((F_AC ⊕ F_U) ⊕ C) ⊕ Aux)
        (Sum.elim (acUninterpArity F_AC F_U ar C) (fun _ ↦ 0)) ≃ᴸ
      acUninterpLang F_AC F_U ar (C ⊕ Aux) where
  toLHom :=
    { onFunction := fun {_} f ↦
        ⟨Equiv.sumAssoc (F_AC ⊕ F_U) C Aux f.1, by
          rcases f with ⟨((f' | h) | c) | u, hf⟩ <;> exact hf⟩
      onRelation := fun {_} r ↦ Empty.elim r }
  invLHom :=
    { onFunction := fun {_} f ↦
        ⟨(Equiv.sumAssoc (F_AC ⊕ F_U) C Aux).symm f.1, by
          rcases f with ⟨(f' | h) | (c | u), hf⟩ <;> exact hf⟩
      onRelation := fun {_} r ↦ Empty.elim r }
  left_inv := by ext n f <;> [rcases f with ⟨((f' | h) | c) | u, hf⟩ <;> rfl; exact Empty.elim f]
  right_inv := by ext n f <;> [rcases f with ⟨(f' | h) | (c | u), hf⟩ <;> rfl; exact Empty.elim f]

private lemma acExtendConstLEquiv_onTerm_inl {Aux : Type w'} {α : Type*}
    (t : (ofArity ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C)).Term α) :
    (acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.onTerm
        ((ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).onTerm t) =
      (acExtendConstLHom F_AC F_U ar C Aux).onTerm t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change Term.func _ _ = Term.func _ _; congr 1
    · rw [ofArityInlLHom_onFunction, acExtendConstLHom_onFunction]
      rcases f with ⟨(f' | h) | c, hf⟩ <;> rfl
    · exact funext ih

private lemma acExtendConstLEquiv_inv_to_onTerm {Aux : Type w'} {α : Type*}
    (t : (ofArity (((F_AC ⊕ F_U) ⊕ C) ⊕ Aux)
      (Sum.elim (acUninterpArity F_AC F_U ar C) (fun _ ↦ 0))).Term α) :
    (acExtendConstLEquiv F_AC F_U ar C Aux).invLHom.onTerm
        ((acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.onTerm t) = t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change Term.func _ _ = Term.func _ _; congr 1
    · rcases f with ⟨((f' | h) | c) | u, hf⟩ <;> rfl
    · exact funext ih

private lemma acExtendConstLEquiv_onTerm_constTerm {Aux : Type w'} (u : Aux) :
    (acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.onTerm
        (constTerm (F := (F_AC ⊕ F_U) ⊕ C) (ar := acUninterpArity F_AC F_U ar C) u) =
      acConst (F_AC := F_AC) (F_U := F_U) (ar := ar) (Sum.inr u) := by
  rw [constTerm_def, acConst_def]; change Term.func _ _ = Term.func _ _
  congr 1; exact funext fun i ↦ Fin.elim0 i

private lemma acExtendConstLHom_mapFinEquation_comm (Aux : Type w') (f : F_AC) :
    (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation (acCommEq f) = acCommEq f := by
  rw [acCommEq_def, acCommEq_def, LHom.mapFinEquation_def]
  refine congrArg (Sigma.mk 2) (Prod.ext ?_ ?_) <;>
    · change Term.func _ _ = Term.func _ _; congr 1; funext i; fin_cases i <;> rfl

private lemma acExtendConstLHom_mapFinEquation_assoc (Aux : Type w') (f : F_AC) :
    (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation (acAssocEq f) = acAssocEq f := by
  rw [acAssocEq_def, acAssocEq_def, LHom.mapFinEquation_def]
  refine congrArg (Sigma.mk 3) (Prod.ext ?_ ?_) <;>
    · change Term.func _ _ = Term.func _ _; congr 1; funext i; fin_cases i <;>
        first | rfl | (change Term.func _ _ = Term.func _ _; congr 1; funext j; fin_cases j <;> rfl)

private lemma acExtendConstLEquiv_mapFinEquation_acFinEquations (Aux : Type w') :
    (acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.mapFinEquation ''
        ((ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).mapFinEquation ''
          acFinEquations F_AC F_U ar C) =
      acFinEquations F_AC F_U ar (C ⊕ Aux) := by
  rw [← Set.image_comp]
  have hcomp :
      ((acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.mapFinEquation ∘
          (ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).mapFinEquation) =
        (acExtendConstLHom F_AC F_U ar C Aux).mapFinEquation := by
    funext eq
    simp only [Function.comp_apply, LHom.mapFinEquation_def, acExtendConstLEquiv_onTerm_inl]
  rw [hcomp]; ext e; simp only [Set.mem_image, mem_acFinEquations_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e₀, ⟨f, rfl⟩ | ⟨f, rfl⟩, rfl⟩
    · exact Or.inl ⟨f, (acExtendConstLHom_mapFinEquation_comm (F_U := F_U) (ar := ar) (C := C)
        Aux f).symm⟩
    · exact Or.inr ⟨f, (acExtendConstLHom_mapFinEquation_assoc (F_U := F_U) (ar := ar) (C := C)
        Aux f).symm⟩
  · rintro (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨acCommEq f, Or.inl ⟨f, rfl⟩,
        acExtendConstLHom_mapFinEquation_comm (F_U := F_U) (ar := ar) (C := C) Aux f⟩
    · exact ⟨acAssocEq f, Or.inr ⟨f, rfl⟩,
        acExtendConstLHom_mapFinEquation_assoc (F_U := F_U) (ar := ar) (C := C) Aux f⟩

private lemma acExtendConstLEquiv_mapPair_pairs {Aux : Type w'}
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (defs : Aux → ACUninterpTerm F_AC F_U ar C) :
    (acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.mapPair ''
        ((ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).mapPair '' S ∪
          constDefPairs defs) =
      (acExtendConstLHom F_AC F_U ar C Aux).mapPair '' S ∪ acConstDefPairs defs := by
  rw [Set.image_union, ← Set.image_comp]
  have h1 :
      ((acExtendConstLEquiv F_AC F_U ar C Aux).toLHom.mapPair ∘
          (ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).mapPair) =
        (acExtendConstLHom F_AC F_U ar C Aux).mapPair := by
    funext p; simp only [Function.comp_apply, LHom.mapPair_def, acExtendConstLEquiv_onTerm_inl]
  rw [h1]; congr 1; ext p; simp only [Set.mem_image, mem_constDefPairs_iff, mem_acConstDefPairs_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨u, rfl⟩, rfl⟩; refine ⟨u, ?_⟩
    rw [LHom.mapPair_def]; dsimp only
    rw [acExtendConstLEquiv_onTerm_constTerm, acExtendConstLEquiv_onTerm_inl]
  · rintro ⟨u, rfl⟩
    refine ⟨(constTerm u,
        (ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux).onTerm (defs u)),
      ⟨u, rfl⟩, ?_⟩
    rw [LHom.mapPair_def]; dsimp only
    rw [acExtendConstLEquiv_onTerm_constTerm, acExtendConstLEquiv_onTerm_inl]

/-- **Conservative Constant Extension for AC Congruence Closure**: adjoining auxiliary constants
`Aux` with defining equations `u = defs u` preserves and reflects `acCongruenceClosure` on original
terms. -/
theorem acCongruenceClosure_conservative_extension
    {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w} {Aux : Type w'}
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (defs : Aux → ACUninterpTerm F_AC F_U ar C)
    (s₁ s₂ : ACUninterpTerm F_AC F_U ar C) :
    acCongruenceClosure F_AC F_U ar (C ⊕ Aux)
        ((acExtendConstLHom F_AC F_U ar C Aux).mapPair '' S ∪ acConstDefPairs defs)
        ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₁)
        ((acExtendConstLHom F_AC F_U ar C Aux).onTerm s₂) ↔
      acCongruenceClosure F_AC F_U ar C S s₁ s₂ := by
  let e := acExtendConstLEquiv F_AC F_U ar C Aux
  let ι := ofArityInlLHom ((F_AC ⊕ F_U) ⊕ C) (acUninterpArity F_AC F_U ar C) Aux
  have hs₁ : (acExtendConstLHom F_AC F_U ar C Aux).onTerm s₁ = e.onTerm (ι.onTerm s₁) :=
    (acExtendConstLEquiv_onTerm_inl s₁).symm
  have hs₂ : (acExtendConstLHom F_AC F_U ar C Aux).onTerm s₂ = e.onTerm (ι.onTerm s₂) :=
    (acExtendConstLEquiv_onTerm_inl s₂).symm
  rw [acCongruenceClosure_def, acCongruenceClosure_def, hs₁, hs₂,
    ← acExtendConstLEquiv_mapFinEquation_acFinEquations Aux,
    ← acExtendConstLEquiv_mapPair_pairs S defs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback := Congruence.semanticCongruenceClosure_map e.invLHom
      (e.toLHom.mapFinEquation '' (ι.mapFinEquation '' acFinEquations F_AC F_U ar C))
      (e.toLHom.mapPair '' (ι.mapPair '' S ∪ constDefPairs defs)) ∅ h
    rw [Set.union_empty, ← Set.image_comp,
      ← Set.image_comp e.invLHom.mapPair e.toLHom.mapPair] at hback
    have hfin : (e.invLHom.mapFinEquation ∘ e.toLHom.mapFinEquation) = id := by
      funext eq; simp only [Function.comp_apply, LHom.mapFinEquation_def]
      dsimp only [e]; rw [acExtendConstLEquiv_inv_to_onTerm, acExtendConstLEquiv_inv_to_onTerm]; rfl
    have hpair : (e.invLHom.mapPair ∘ e.toLHom.mapPair) = id := by
      funext p; simp only [Function.comp_apply, LHom.mapPair_def]
      dsimp only [e]; rw [acExtendConstLEquiv_inv_to_onTerm, acExtendConstLEquiv_inv_to_onTerm]; rfl
    dsimp only [e] at hback ⊢
    rw [hfin, hpair, Set.image_id, Set.image_id] at hback
    change (Congruence.semanticCongruenceClosure _
        (ι.mapFinEquation '' acFinEquations F_AC F_U ar C) (ι.mapPair '' S ∪ constDefPairs defs))
      (e.invLHom.onTerm (e.toLHom.onTerm (ι.onTerm s₁)))
      (e.invLHom.onTerm (e.toLHom.onTerm (ι.onTerm s₂))) at hback
    rw [acExtendConstLEquiv_inv_to_onTerm, acExtendConstLEquiv_inv_to_onTerm] at hback
    exact (semanticCongruenceClosure_conservative_extension
      (acFinEquations F_AC F_U ar C) S defs s₁ s₂).mp hback
  · have hfwd := (semanticCongruenceClosure_conservative_extension
      (acFinEquations F_AC F_U ar C) S defs s₁ s₂).mpr h
    have hmap := Congruence.semanticCongruenceClosure_map e.toLHom
      (ι.mapFinEquation '' acFinEquations F_AC F_U ar C)
      (ι.mapPair '' S ∪ constDefPairs defs) ∅ hfwd
    rwa [Set.union_empty] at hmap

end ACCongruenceClosure

section ACMonomialTerms

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Right-associated pure `f`-monomial term `acListTerm f c l` representing `c :: l`. -/
def acListTerm (f : F_AC) : C → List C → ACUninterpTerm F_AC F_U ar C
  | c, [] => acConst c
  | c, d :: ds => acBin f (acConst c) (acListTerm f d ds)
/-- Definitional expansion of `acListTerm`. -/
theorem acListTerm_def (f : F_AC) (c : C) (l : List C) :
    acListTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f c l =
      match l with
      | [] => acConst c
      | d :: ds => acBin f (acConst c) (acListTerm f d ds) := by
  cases l <;> rfl
/-- Base case `acListTerm f c [] = acConst c`. -/
@[simp] theorem acListTerm_nil (f : F_AC) (c : C) :
    acListTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f c [] = acConst c := by rfl
/-- Recursive step `acListTerm f c (d :: ds) = acBin f (acConst c) (acListTerm f d ds)`. -/
@[simp] theorem acListTerm_cons (f : F_AC) (c d : C) (ds : List C) :
    acListTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f c (d :: ds) =
      acBin f (acConst c) (acListTerm f d ds) := by rfl
/-- Concatenation of pure `f`-monomial list terms under `acCongruenceClosure`. -/
theorem acListTerm_append
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) (c₁ c₂ : C) (l₁ l₂ : List C) :
    acCongruenceClosure F_AC F_U ar C S
      (acBin f (acListTerm f c₁ l₁) (acListTerm f c₂ l₂))
      (acListTerm f c₁ (l₁ ++ c₂ :: l₂)) := by
  induction l₁ generalizing c₁ with
  | nil => exact acCongruenceClosure_refl S _
  | cons d ds ih =>
    simp only [acListTerm_cons, List.cons_append]
    exact acCongruenceClosure_trans
      (acCongruenceClosure_assoc S f (acConst c₁) (acListTerm f d ds) (acListTerm f c₂ l₂))
      (acCongruenceClosure_bin_congr f (acCongruenceClosure_refl S _) (ih d))

private lemma acListTerm_perm_aux
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) {L₁ L₂ : List C} (hp : L₁.Perm L₂) :
    ∀ (c₁ : C) (l₁ : List C) (c₂ : C) (l₂ : List C), L₁ = c₁ :: l₁ → L₂ = c₂ :: l₂ →
      acCongruenceClosure F_AC F_U ar C S (acListTerm f c₁ l₁) (acListTerm f c₂ l₂) := by
  induction hp with
  | nil => intro _ _ _ _ h1 _; cases h1
  | @cons x xs ys hxy ih =>
    rintro c₁ (_ | ⟨d₁, ds₁⟩) c₂ (_ | ⟨d₂, ds₂⟩) ⟨rfl⟩ ⟨rfl⟩
    · exact acCongruenceClosure_refl S _
    · cases hxy.symm.eq_nil
    · cases hxy.eq_nil
    · exact acCongruenceClosure_bin_congr f (acCongruenceClosure_refl S _)
        (ih d₁ ds₁ d₂ ds₂ rfl rfl)
  | @swap x y zs =>
    rintro c₁ l₁ c₂ l₂ ⟨rfl⟩ ⟨rfl⟩
    rcases zs with _ | ⟨w, ws⟩
    · exact acCongruenceClosure_comm S f _ _
    · exact acCongruenceClosure_trans
        (acCongruenceClosure_symm
          (acCongruenceClosure_assoc S f (acConst y) (acConst x) (acListTerm f w ws)))
        (acCongruenceClosure_trans
          (acCongruenceClosure_bin_congr f (acCongruenceClosure_comm S f _ _)
            (acCongruenceClosure_refl S _))
          (acCongruenceClosure_assoc S f (acConst x) (acConst y) (acListTerm f w ws)))
  | @trans L₁ L₂ L₃ h₁₂ h₂₃ ih₁ ih₂ =>
    rintro c₁ l₁ c₂ l₂ ⟨rfl⟩ h3
    rcases L₂ with _ | ⟨c', l'⟩
    · cases h₁₂.eq_nil
    · exact acCongruenceClosure_trans (ih₁ c₁ l₁ c' l' rfl rfl) (ih₂ c' l' c₂ l₂ rfl h3)

/-- Permutation invariance of `acListTerm` under `acCongruenceClosure`. -/
theorem acListTerm_perm
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) {c₁ c₂ : C} {l₁ l₂ : List C} (hp : (c₁ :: l₁).Perm (c₂ :: l₂)) :
    acCongruenceClosure F_AC F_U ar C S (acListTerm f c₁ l₁) (acListTerm f c₂ l₂) :=
  acListTerm_perm_aux S f hp c₁ l₁ c₂ l₂ rfl rfl

@[reducible]
private def multisetACStructure (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    (acUninterpLang F_AC F_U ar C).Structure (Multiset C) :=
  mkACUninterpStructure (fun _ m₁ m₂ ↦ m₁ + m₂) (fun _ _ ↦ 0) (fun c ↦ {c})

private lemma realize_acListTerm_multiset (f : F_AC) (c : C) (l : List C) :
    @Term.realize (acUninterpLang F_AC F_U ar C) (Multiset C)
        (multisetACStructure F_AC F_U ar C) Empty Empty.elim (acListTerm f c l) =
      (c ::ₘ (l : Multiset C)) := by
  let _ : (acUninterpLang F_AC F_U ar C).Structure (Multiset C) := multisetACStructure F_AC F_U ar C
  induction l generalizing c with
  | nil => rw [acListTerm_nil, realize_acConst, acConstVal_mkACUninterpStructure]; rfl
  | cons d ds ih =>
    rw [acListTerm_cons, realize_acBin, acBinMap_mkACUninterpStructure, realize_acConst,
      acConstVal_mkACUninterpStructure, ih d]
    rfl

/-- Two pure `f`-monomial list terms are equivalent under `acCongruenceClosure` over `∅` iff
they represent the same multiset. -/
theorem acCongruenceClosure_empty_acListTerm_iff (f : F_AC) (c₁ c₂ : C) (l₁ l₂ : List C) :
    acCongruenceClosure F_AC F_U ar C ∅ (acListTerm f c₁ l₁) (acListTerm f c₂ l₂) ↔
      (c₁ ::ₘ (l₁ : Multiset C)) = (c₂ ::ₘ (l₂ : Multiset C)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ : (acUninterpLang F_AC F_U ar C).Structure (Multiset C) :=
    multisetACStructure F_AC F_U ar C
    have hAC : ∀ f' : F_AC,
        SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C) (Multiset C) f' := by
      intro f'; rw [satisfiesACAt_iff]; intro x y z
      simp only [acBinMap_mkACUninterpStructure]; exact ⟨add_comm x y, add_assoc x y z⟩
    have heq := groundRealize_eq_of_acCongruenceClosure hAC (groundModels_empty _) h
    rwa [realize_acListTerm_multiset, realize_acListTerm_multiset] at heq
  · have hcoe : ((c₁ :: l₁ : List C) : Multiset C) = ((c₂ :: l₂ : List C) : Multiset C) := by
      simpa only [Multiset.cons_coe] using h
    exact acListTerm_perm ∅ f (Multiset.coe_eq_coe.mp hcoe)

/-- Every nonempty multiset `m : Multiset C` decomposes as `c ::ₘ ↑l` for some `c : C` and
`l : List C`. -/
theorem exists_cons_coe_eq_of_ne_zero {m : Multiset C} (hm : m ≠ 0) :
    ∃ (c : C) (l : List C), (c ::ₘ (l : Multiset C)) = m := by
  rcases m with ⟨l⟩
  cases l with
  | nil => exact absurd rfl hm
  | cons c ds => exact ⟨c, ds, rfl⟩

/-- Canonical pure `f`-monomial term representing a nonempty multiset `m : Multiset C`. -/
noncomputable def acMultisetTerm (f : F_AC) (m : Multiset C) (hm : m ≠ 0) :
    ACUninterpTerm F_AC F_U ar C :=
  let h := exists_cons_coe_eq_of_ne_zero hm
  acListTerm f h.choose h.choose_spec.choose

/-- Definitional expansion of `acMultisetTerm`. -/
theorem acMultisetTerm_def (f : F_AC) (m : Multiset C) (hm : m ≠ 0) :
    acMultisetTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f m hm =
      acListTerm f (exists_cons_coe_eq_of_ne_zero hm).choose
        (exists_cons_coe_eq_of_ne_zero hm).choose_spec.choose := by rfl

/-- `acMultisetTerm f m hm` is AC-congruent to `acListTerm f c l` whenever `(c ::ₘ ↑l) = m`. -/
theorem acCongruenceClosure_acMultisetTerm_eq_acListTerm
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) {m : Multiset C} (hm : m ≠ 0) {c : C} {l : List C}
    (hcl : (c ::ₘ (l : Multiset C)) = m) :
    acCongruenceClosure F_AC F_U ar C S (acMultisetTerm f m hm) (acListTerm f c l) := by
  rw [acMultisetTerm_def]
  have heq :
      (((exists_cons_coe_eq_of_ne_zero hm).choose ::
          (exists_cons_coe_eq_of_ne_zero hm).choose_spec.choose : List C) : Multiset C) =
        ((c :: l : List C) : Multiset C) := by
    simp only [Multiset.cons_coe]
    exact (exists_cons_coe_eq_of_ne_zero hm).choose_spec.choose_spec.trans hcl.symm
  exact acListTerm_perm S f (Multiset.coe_eq_coe.mp heq)

/-- Binary AC application of two nonempty multiset terms represents the sum multiset. -/
theorem acCongruenceClosure_acMultisetTerm_add
    (S : Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C))
    (f : F_AC) {m₁ m₂ : Multiset C} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hm₁₂ : m₁ + m₂ ≠ 0) :
    acCongruenceClosure F_AC F_U ar C S
      (acBin f (acMultisetTerm f m₁ hm₁) (acMultisetTerm f m₂ hm₂))
      (acMultisetTerm f (m₁ + m₂) hm₁₂) := by
  obtain ⟨c₁, l₁, h₁⟩ := exists_cons_coe_eq_of_ne_zero hm₁
  obtain ⟨c₂, l₂, h₂⟩ := exists_cons_coe_eq_of_ne_zero hm₂
  have hsum : (c₁ ::ₘ ((l₁ ++ c₂ :: l₂ : List C) : Multiset C)) = m₁ + m₂ := by
    rw [← h₁, ← h₂, Multiset.cons_add]; simp only [← Multiset.cons_coe, ← Multiset.coe_add]
  exact acCongruenceClosure_trans
    (acCongruenceClosure_bin_congr f
      (acCongruenceClosure_acMultisetTerm_eq_acListTerm S f hm₁ h₁)
      (acCongruenceClosure_acMultisetTerm_eq_acListTerm S f hm₂ h₂))
    (acCongruenceClosure_trans (acListTerm_append S f c₁ c₂ l₁ l₂)
      (acCongruenceClosure_symm (acCongruenceClosure_acMultisetTerm_eq_acListTerm S f hm₁₂ hsum)))

/-- Two multiset terms are equivalent under `acCongruenceClosure` over `∅` iff their multisets
are equal. -/
theorem acCongruenceClosure_empty_acMultisetTerm_iff (f : F_AC) {m₁ m₂ : Multiset C}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    acCongruenceClosure F_AC F_U ar C ∅
      (acMultisetTerm f m₁ hm₁) (acMultisetTerm f m₂ hm₂) ↔ m₁ = m₂ := by
  rw [acMultisetTerm_def, acMultisetTerm_def, acCongruenceClosure_empty_acListTerm_iff,
    (exists_cons_coe_eq_of_ne_zero hm₁).choose_spec.choose_spec,
    (exists_cons_coe_eq_of_ne_zero hm₂).choose_spec.choose_spec]

/-- Ground term pairs encoding nonempty AC monomial rules `R` under `f : F_AC`. -/
noncomputable def acRuleTermPairs (f : F_AC) (R : Set (TermRewriting.ACRule C))
    (hR : ∀ r ∈ R, r.IsNonempty) :
    Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C) :=
  {p | ∃ (r : TermRewriting.ACRule C) (hr : r ∈ R),
    p = (acMultisetTerm f r.lhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).1,
      acMultisetTerm f r.rhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).2)}

/-- Definitional expansion of `acRuleTermPairs`. -/
theorem acRuleTermPairs_def (f : F_AC) (R : Set (TermRewriting.ACRule C))
    (hR : ∀ r ∈ R, r.IsNonempty) :
    acRuleTermPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) f R hR =
      {p | ∃ (r : TermRewriting.ACRule C) (hr : r ∈ R),
        p = (acMultisetTerm f r.lhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).1,
          acMultisetTerm f r.rhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).2)} := by rfl

/-- Membership characterization for `acRuleTermPairs`. -/
@[simp, grind =] theorem mem_acRuleTermPairs_iff {f : F_AC} {R : Set (TermRewriting.ACRule C)}
    {hR : ∀ r ∈ R, r.IsNonempty}
    {p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C} :
    p ∈ acRuleTermPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) f R hR ↔
      ∃ (r : TermRewriting.ACRule C) (hr : r ∈ R),
        p = (acMultisetTerm f r.lhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).1,
          acMultisetTerm f r.rhs (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).2) := by rfl

private lemma eqvGen_acRewriteStep_ne_zero_iff {R : Set (TermRewriting.ACRule C)}
    (hR : ∀ r ∈ R, r.IsNonempty) {m n : Multiset C}
    (h : Relation.EqvGen (TermRewriting.ACRewriteStep R) m n) : m ≠ 0 ↔ n ≠ 0 := by
  induction h with
  | rel _ _ hs =>
    rw [TermRewriting.acRewriteStep_iff] at hs; rcases hs with ⟨r, hr, k, rfl, rfl⟩
    have hne := TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)
    simp only [ne_eq, add_eq_zero, hne.1, hne.2, and_false, not_false_eq_true]
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma acCongruenceClosure_of_eqvGen_acRewriteStep
    (f : F_AC) {R : Set (TermRewriting.ACRule C)} (hR : ∀ r ∈ R, r.IsNonempty)
    {m₁ m₂ : Multiset C} (h : Relation.EqvGen (TermRewriting.ACRewriteStep R) m₁ m₂) :
    ∀ (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0),
      acCongruenceClosure F_AC F_U ar C (acRuleTermPairs f R hR)
        (acMultisetTerm f m₁ hm₁) (acMultisetTerm f m₂ hm₂) := by
  induction h with
  | rel x y hs =>
    intro hm₁ hm₂
    rw [TermRewriting.acRewriteStep_iff] at hs
    rcases hs with ⟨r, hr, k, rfl, rfl⟩
    have hlhs := (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).1
    have hrhs := (TermRewriting.ACRule.isNonempty_iff.mp (hR r hr)).2
    have hmem :
        (acMultisetTerm (F_AC := F_AC) (F_U := F_U) (ar := ar) f r.lhs hlhs,
          acMultisetTerm f r.rhs hrhs) ∈ acRuleTermPairs f R hR := ⟨r, hr, rfl⟩
    by_cases hk : k = 0
    · subst hk; simpa only [zero_add] using acCongruenceClosure_of_mem hmem
    · exact acCongruenceClosure_trans
        (acCongruenceClosure_symm (acCongruenceClosure_acMultisetTerm_add _ f hk hlhs hm₁))
        (acCongruenceClosure_trans
          (acCongruenceClosure_bin_congr f (acCongruenceClosure_refl _ _)
            (acCongruenceClosure_of_mem hmem))
          (acCongruenceClosure_acMultisetTerm_add _ f hk hrhs hm₂))
  | refl x => intro _ _; exact acCongruenceClosure_refl _ _
  | symm x y _ ih => intro hm₁ hm₂; exact acCongruenceClosure_symm (ih hm₂ hm₁)
  | trans x y z h₁ _ ih₁ ih₂ =>
    intro hm₁ hm₃
    exact acCongruenceClosure_trans (ih₁ hm₁ ((eqvGen_acRewriteStep_ne_zero_iff hR h₁).mp hm₁))
      (ih₂ ((eqvGen_acRewriteStep_ne_zero_iff hR h₁).mp hm₁) hm₃)

@[reducible]
private def acConQuotientStructure (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ)
    {C : Type w} (R : Set (TermRewriting.ACRule C)) :
    (acUninterpLang F_AC F_U ar C).Structure (TermRewriting.acCon R).Quotient :=
  mkACUninterpStructure (fun _ q₁ q₂ ↦ q₁ + q₂) (fun _ _ ↦ 0) (fun c ↦ (({c} : Multiset C) : _))

private lemma realize_acListTerm_acConQuotient (f : F_AC) (R : Set (TermRewriting.ACRule C))
    (c : C) (l : List C) :
    @Term.realize (acUninterpLang F_AC F_U ar C) (TermRewriting.acCon R).Quotient
        (acConQuotientStructure F_AC F_U ar R) Empty Empty.elim (acListTerm f c l) =
      ((c ::ₘ (l : Multiset C) : Multiset C) : (TermRewriting.acCon R).Quotient) := by
  let _ : (acUninterpLang F_AC F_U ar C).Structure (TermRewriting.acCon R).Quotient :=
    acConQuotientStructure F_AC F_U ar R
  induction l generalizing c with
  | nil => rw [acListTerm_nil, realize_acConst, acConstVal_mkACUninterpStructure]; rfl
  | cons d ds ih =>
    rw [acListTerm_cons, realize_acBin, acBinMap_mkACUninterpStructure, realize_acConst,
      acConstVal_mkACUninterpStructure, ih d, ← AddCon.coe_add]
    rfl

private lemma realize_acMultisetTerm_acConQuotient (F_U : Type v) (ar : F_U → ℕ)
    (f : F_AC) (R : Set (TermRewriting.ACRule C)) (m : Multiset C) (hm : m ≠ 0) :
    @Term.realize (acUninterpLang F_AC F_U ar C) (TermRewriting.acCon R).Quotient
        (acConQuotientStructure F_AC F_U ar R) Empty Empty.elim
        (acMultisetTerm (F_U := F_U) (ar := ar) f m hm) =
      (m : (TermRewriting.acCon R).Quotient) := by
  rw [acMultisetTerm_def, realize_acListTerm_acConQuotient (F_U := F_U) (ar := ar),
    (exists_cons_coe_eq_of_ne_zero hm).choose_spec.choose_spec]

/-- **AC Monomial Congruence Bridge**: for nonempty AC rules `R` and nonempty monomials `m₁, m₂`,
monomial congruence `TermRewriting.acCon R m₁ m₂` coincides with ground AC congruence closure
modulo `acRuleTermPairs f R hR`. -/
theorem acCon_iff_acCongruenceClosure (f : F_AC) {R : Set (TermRewriting.ACRule C)}
    (hR : ∀ r ∈ R, r.IsNonempty) {m₁ m₂ : Multiset C} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    TermRewriting.acCon R m₁ m₂ ↔
      acCongruenceClosure F_AC F_U ar C (acRuleTermPairs f R hR)
        (acMultisetTerm f m₁ hm₁) (acMultisetTerm f m₂ hm₂) := by
  refine ⟨fun h ↦ acCongruenceClosure_of_eqvGen_acRewriteStep f hR
    (TermRewriting.acCon_apply R m₁ m₂ |>.mp h) hm₁ hm₂, fun h ↦ ?_⟩
  let _ : (acUninterpLang F_AC F_U ar C).Structure (TermRewriting.acCon R).Quotient :=
    acConQuotientStructure F_AC F_U ar R
  have hAC : ∀ f' : F_AC, SatisfiesACAt (F_AC := F_AC) (F_U := F_U) (ar := ar) (C := C)
      (TermRewriting.acCon R).Quotient f' := by
    intro f'; rw [satisfiesACAt_iff]; intro x y z
    simp only [acBinMap_mkACUninterpStructure]; exact ⟨add_comm x y, add_assoc x y z⟩
  have hModels : GroundModels (TermRewriting.acCon R).Quotient
      (acRuleTermPairs (F_U := F_U) (ar := ar) f R hR) := by
    rw [groundModels_iff]; rintro _ ⟨r, hr, rfl⟩; dsimp only
    rw [realize_acMultisetTerm_acConQuotient F_U ar, realize_acMultisetTerm_acConQuotient F_U ar,
      AddCon.eq, TermRewriting.acCon_apply]
    exact .rel _ _ (.of_rule hr)
  have heq := groundRealize_eq_of_acCongruenceClosure hAC hModels h
  rw [realize_acMultisetTerm_acConQuotient F_U ar, realize_acMultisetTerm_acConQuotient F_U ar,
    AddCon.eq] at heq
  exact heq

end ACMonomialTerms

section PurificationAndCombined

variable {F_AC : Type u} {F_U : Type v} {ar : F_U → ℕ} {C : Type w}

/-- Realize a `FlatApp F_U ar C` as a depth-`1` ground term in `ACUninterpTerm F_AC F_U ar C`. -/
def FlatApp.toACTerm (a : FlatApp F_U ar C) : ACUninterpTerm F_AC F_U ar C :=
  acUninterp a.sym fun i ↦ acConst (a.args i)
/-- Definitional expansion of `FlatApp.toACTerm`. -/
theorem FlatApp.toACTerm_def (a : FlatApp F_U ar C) :
    a.toACTerm (F_AC := F_AC) = acUninterp a.sym fun i ↦ acConst (a.args i) := by rfl

/-- Realize a flat equation `e : FlatEq F_U ar C` as a ground term pair. -/
def FlatEq.toACPair (e : FlatEq F_U ar C) :
    ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C := (e.1.toACTerm, acConst e.2)
/-- Definitional expansion of `FlatEq.toACPair`. -/
theorem FlatEq.toACPair_def (e : FlatEq F_U ar C) :
    e.toACPair (F_AC := F_AC) = (e.1.toACTerm, acConst e.2) := by rfl
/-- First component of `FlatEq.toACPair`. -/
@[simp] theorem FlatEq.toACPair_fst (e : FlatEq F_U ar C) :
    (e.toACPair (F_AC := F_AC)).1 = e.1.toACTerm := by rfl
/-- Second component of `FlatEq.toACPair`. -/
@[simp] theorem FlatEq.toACPair_snd (e : FlatEq F_U ar C) :
    (e.toACPair (F_AC := F_AC)).2 = acConst e.2 := by rfl

/-- Purified ground equational presentation of constant, flat, and AC equations. -/
@[ext]
structure PurifiedEquations (F_AC : Type u) (F_U : Type v) (ar : F_U → ℕ) (C : Type w) :
    Type (max u v w) where
  /-- Ground equations between constants. -/
  constEqs : Set (C × C)
  /-- Flat uninterpreted function equations `h(c₁, ..., c_k) = c`. -/
  flatEqs : Set (FlatEq F_U ar C)
  /-- AC monomial equations indexed by AC operator `f : F_AC`. -/
  acEqs : F_AC → Set (TermRewriting.ACRule C)
  /-- Nonemptiness invariant on all AC monomial equations. -/
  acNonempty : ∀ f : F_AC, ∀ r ∈ acEqs f, r.IsNonempty

/-- Ground term pairs generated by `P : PurifiedEquations F_AC F_U ar C`. -/
noncomputable def PurifiedEquations.toPairs (P : PurifiedEquations F_AC F_U ar C) :
    Set (ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C) :=
  (fun p : C × C ↦ (acConst p.1, acConst p.2)) '' P.constEqs ∪
    (FlatEq.toACPair '' P.flatEqs ∪ ⋃ f : F_AC, acRuleTermPairs f (P.acEqs f) (P.acNonempty f))
/-- Definitional expansion of `PurifiedEquations.toPairs`. -/
theorem PurifiedEquations.toPairs_def (P : PurifiedEquations F_AC F_U ar C) :
    P.toPairs =
      (fun p : C × C ↦ (acConst p.1, acConst p.2)) '' P.constEqs ∪
        (FlatEq.toACPair '' P.flatEqs ∪
          ⋃ f : F_AC, acRuleTermPairs f (P.acEqs f) (P.acNonempty f)) := by rfl
/-- Membership characterization for `PurifiedEquations.toPairs`. -/
@[simp, grind =] theorem PurifiedEquations.mem_toPairs_iff
    {P : PurifiedEquations F_AC F_U ar C}
    {p : ACUninterpTerm F_AC F_U ar C × ACUninterpTerm F_AC F_U ar C} :
    p ∈ P.toPairs ↔
      (∃ q ∈ P.constEqs, (acConst q.1, acConst q.2) = p) ∨
        (∃ e ∈ P.flatEqs, e.toACPair = p) ∨
        ∃ f : F_AC, p ∈ acRuleTermPairs f (P.acEqs f) (P.acNonempty f) := by
  simp only [PurifiedEquations.toPairs_def, Set.mem_union, Set.mem_image, Set.mem_iUnion]

/-- Finiteness predicate for `PurifiedEquations`: finitely many constant equations, flat
equations, active AC operators, and AC rules per operator. -/
def PurifiedEquations.IsFinite (P : PurifiedEquations F_AC F_U ar C) : Prop :=
  P.constEqs.Finite ∧ P.flatEqs.Finite ∧
    {f : F_AC | (P.acEqs f).Nonempty}.Finite ∧ ∀ f : F_AC, (P.acEqs f).Finite
/-- Definitional expansion of `PurifiedEquations.IsFinite`. -/
theorem PurifiedEquations.isFinite_def (P : PurifiedEquations F_AC F_U ar C) :
    P.IsFinite =
      (P.constEqs.Finite ∧ P.flatEqs.Finite ∧
        {f : F_AC | (P.acEqs f).Nonempty}.Finite ∧ ∀ f : F_AC, (P.acEqs f).Finite) := by rfl
/-- Characterization of `PurifiedEquations.IsFinite`. -/
@[simp, grind =] theorem PurifiedEquations.isFinite_iff {P : PurifiedEquations F_AC F_U ar C} :
    P.IsFinite ↔
      P.constEqs.Finite ∧ P.flatEqs.Finite ∧
        {f : F_AC | (P.acEqs f).Nonempty}.Finite ∧ ∀ f : F_AC, (P.acEqs f).Finite := by rfl

/-- A finite `PurifiedEquations` system induces a finite set of ground term pairs `P.toPairs`. -/
theorem PurifiedEquations.IsFinite.toPairs_finite {P : PurifiedEquations F_AC F_U ar C}
    (hP : P.IsFinite) : P.toPairs.Finite := by
  rcases hP with ⟨hc, hf, hsupp, hac⟩
  rw [PurifiedEquations.toPairs_def]
  refine (hc.image _).union ((hf.image _).union ?_)
  have heq :
      (⋃ f : F_AC, acRuleTermPairs (F_AC := F_AC) (F_U := F_U) (ar := ar) f (P.acEqs f)
        (P.acNonempty f)) =
      ⋃ f ∈ {f : F_AC | (P.acEqs f).Nonempty},
        acRuleTermPairs f (P.acEqs f) (P.acNonempty f) := by
    ext p; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_acRuleTermPairs_iff]
    exact ⟨fun ⟨f, r, hr, hp⟩ ↦ ⟨f, ⟨r, hr⟩, r, hr, hp⟩, fun ⟨f, _, h⟩ ↦ ⟨f, h⟩⟩
  rw [heq]; refine hsupp.biUnion fun f _ ↦ ?_
  refine (@Set.finite_range _ _ (fun r : {r : TermRewriting.ACRule C // r ∈ P.acEqs f} ↦
    (acMultisetTerm f r.1.lhs (TermRewriting.ACRule.isNonempty_iff.mp (P.acNonempty f r.1 r.2)).1,
     acMultisetTerm f r.1.rhs (TermRewriting.ACRule.isNonempty_iff.mp (P.acNonempty f r.1 r.2)).2))
    (hac f).to_subtype).subset fun p hp ↦ ?_
  rw [mem_acRuleTermPairs_iff] at hp; rcases hp with ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

end PurificationAndCombined

end FirstOrder.Language

end
