module

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite Validity and Initial-Segment Arithmetic

Universe-invariant finite first-order validity (`FinitelyValid`), its Gödel-coded predicate
(`finitelyValidCodes`) over computable languages, the finite purely relational arithmetic
signature (`ArithRel`, `arithRelLang`) with standard finite initial-segment structures
(`finArithStructure`), and the first-order initial-segment arithmetic axiom sentence
(`segAxiomsSent`) with its model classification (`exists_equiv_fin_of_models_segAxiomsSent`) and
finite satisfiability (`finArithStructure_models_segAxiomsSent`).

## Main declarations

- `FinitelyValid`, `finitelyValid_def`, `finitelyValid_iff`, `FinitelyValid.realize`,
  `finitelyValid_iff_forall_universe`: finite validity of first-order sentences across all
  nonempty finite structures and its invariance under universe lifting.
- `finitelyValidCodes`, `finitelyValidCodes_def`, `finitelyValidCodes_iff`,
  `finitelyValidCodes_encodeSentence_iff`: predicate of Gödel codes of finitely valid sentences
  over a computable language.
- `finitelyValid_top`, `not_finitelyValid_bot`: basic logical boundary properties of finite
  validity.
- `ArithRel`, `arithRelLang`, `arithRelLang_def`, `instComputableLanguageArithRelLang`,
  `finArithStructure`, `finArithStructure_def`: purely relational arithmetic signature and its
  canonical finite initial-segment models on `Fin n`.
- `segAxiomsSent`, `segAxiomsSent_def`, `exists_equiv_fin_of_models_segAxiomsSent`,
  `finArithStructure_models_segAxiomsSent`: finite axiomatization of initial segments of
  natural-number arithmetic, canonical isomorphism of every finite nonempty model with
  `Fin (Nat.card M)`, and satisfaction on `Fin (B + 1)`.
- `fin_two_models_segAxiomsSent`, `exists_finitelyValid_arithRelLang`,
  `exists_not_finitelyValid_arithRelLang`: concrete finite model and separation witnesses.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Finite Validity in First-Order Logic -/

section FiniteValidity

universe u v d

/-- A first-order `L`-sentence `α` is *finitely valid* if it holds in every nonempty finite
`L`-structure in the canonical minimal universe `max u v`. -/
def FinitelyValid (L : FirstOrder.Language.{u, v}) (α : L.Sentence) : Prop :=
  ∀ (D : Type (max u v)) [Nonempty D] [Finite D] [L.Structure D], D ⊨ α

/-- Definitional unfolding of `FinitelyValid`. -/
theorem finitelyValid_def (L : FirstOrder.Language.{u, v}) (α : L.Sentence) :
    FinitelyValid L α =
      (∀ (D : Type (max u v)) [Nonempty D] [Finite D] [L.Structure D], D ⊨ α) := rfl

/-- Characterization of `FinitelyValid L α` by universal quantification over nonempty finite
`L`-structures in `Type (max u v)`. -/
@[simp, grind =]
theorem finitelyValid_iff (L : FirstOrder.Language.{u, v}) (α : L.Sentence) :
    FinitelyValid L α ↔
      ∀ (D : Type (max u v)) [Nonempty D] [Finite D] [L.Structure D], D ⊨ α := Iff.rfl

private lemma realize_of_equiv {L : FirstOrder.Language.{u, v}} {α : L.Sentence}
    {M : Type*} {N : Type*} [L.Structure M] (e : M ≃ N) :
    M ⊨ α ↔ @FirstOrder.Language.Sentence.Realize L N e.inducedStructure α :=
  @FirstOrder.Language.StrongHomClass.realize_sentence L M N _ e.inducedStructure _ _ _
    e.inducedStructureEquiv α

/-- Finite validity transfers to every nonempty finite `L`-structure in any universe `d`. -/
theorem FinitelyValid.realize {L : FirstOrder.Language.{u, v}} {α : L.Sentence}
    (h : FinitelyValid L α) (D : Type d) [Nonempty D] [Finite D] [L.Structure D] :
    D ⊨ α := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
  let e' : D ≃ ULift.{max u v, 0} (Fin n) := e.trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{max u v, 0} (Fin n)) := e'.symm.nonempty
  have hfin : Finite (ULift.{max u v, 0} (Fin n)) := Finite.of_equiv D e'
  exact (realize_of_equiv e').mpr (@h (ULift.{max u v, 0} (Fin n)) hne hfin e'.inducedStructure)

/-- Finite validity in `Type (max u v)` is equivalent to validity in all nonempty finite
`L`-structures of any fixed universe `d`. -/
theorem finitelyValid_iff_forall_universe {L : FirstOrder.Language.{u, v}} (α : L.Sentence) :
    FinitelyValid L α ↔
      ∀ (D : Type d) [Nonempty D] [Finite D] [L.Structure D], D ⊨ α := by
  refine ⟨fun h D _ _ _ ↦ h.realize D, fun h D _ _ _ ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
  let e' : D ≃ ULift.{d, 0} (Fin n) := e.trans Equiv.ulift.symm
  have hne : Nonempty (ULift.{d, 0} (Fin n)) := e'.symm.nonempty
  have hfin : Finite (ULift.{d, 0} (Fin n)) := Finite.of_equiv D e'
  exact (realize_of_equiv e').mpr (@h (ULift.{d, 0} (Fin n)) hne hfin e'.inducedStructure)

/-- The predicate of Gödel codes of finitely valid `L`-sentences. -/
def finitelyValidCodes (L : FirstOrder.Language.{0, 0})
    [FirstOrder.Language.ComputableLanguage L] : ℕ → Prop :=
  fun n ↦ ∃ α : L.Sentence, FinitelyValid L α ∧ FirstOrder.Language.encodeSentence α = n

/-- Definitional unfolding of `finitelyValidCodes`. -/
theorem finitelyValidCodes_def (L : FirstOrder.Language.{0, 0})
    [FirstOrder.Language.ComputableLanguage L] :
    finitelyValidCodes L =
      fun n ↦ ∃ α : L.Sentence, FinitelyValid L α ∧ FirstOrder.Language.encodeSentence α = n := rfl

/-- Membership characterization for `finitelyValidCodes`. -/
@[simp, grind =]
theorem finitelyValidCodes_iff (L : FirstOrder.Language.{0, 0})
    [FirstOrder.Language.ComputableLanguage L] (n : ℕ) :
    finitelyValidCodes L n ↔
      ∃ α : L.Sentence, FinitelyValid L α ∧ FirstOrder.Language.encodeSentence α = n := Iff.rfl

/-- An encoded sentence `α` lies in `finitelyValidCodes L` if and only if `α` is finitely valid.
-/
theorem finitelyValidCodes_encodeSentence_iff (L : FirstOrder.Language.{0, 0})
    [FirstOrder.Language.ComputableLanguage L] (α : L.Sentence) :
    finitelyValidCodes L (FirstOrder.Language.encodeSentence α) ↔ FinitelyValid L α :=
  ⟨fun ⟨_, hval, heq⟩ ↦ FirstOrder.Language.encodeSentence_injective heq ▸ hval,
    fun hval ↦ ⟨α, hval, rfl⟩⟩

/-- Verum `⊤` is finitely valid in every first-order language. -/
theorem finitelyValid_top (L : FirstOrder.Language.{u, v}) : FinitelyValid L ⊤ :=
  fun D _ _ _ ↦ by simp

/-- Falsum `⊥` is not finitely valid in any first-order language. -/
theorem not_finitelyValid_bot (L : FirstOrder.Language.{u, v}) : ¬ FinitelyValid L ⊥ := by
  intro h
  have hstr : L.Structure PUnit.{max u v + 1} := Language.Inhabited.trivialStructure L
  exact (FirstOrder.Language.Sentence.not_realize_bot PUnit.{max u v + 1}) (h PUnit.{max u v + 1})

end FiniteValidity

/-! ### 2. Finite Relational Arithmetic Signature `arithRelLang` -/

section ArithRelLang

/-- Relation symbols of the finite purely relational arithmetic signature: unary `zero`, binary
`le`, and ternary `add` and `mul`. -/
inductive ArithRel : ℕ → Type
  /-- Unary predicate identifying the zero element. -/
  | zero : ArithRel 1
  /-- Binary order predicate `x ≤ y`. -/
  | le : ArithRel 2
  /-- Ternary addition graph `x + y = z`. -/
  | add : ArithRel 3
  /-- Ternary multiplication graph `x * y = z`. -/
  | mul : ArithRel 3
  deriving DecidableEq

/-- The finite purely relational arithmetic language with symbols `zero`, `le`, `add`, and `mul`.
-/
def arithRelLang : FirstOrder.Language.{0, 0} := ⟨fun _ ↦ Empty, ArithRel⟩

/-- Definitional unfolding of `arithRelLang`. -/
theorem arithRelLang_def : arithRelLang = ⟨fun _ ↦ Empty, ArithRel⟩ := rfl

private lemma computablePred_mem_pairList (l : List (ℕ × ℕ)) :
    ComputablePred fun p : ℕ × ℕ ↦ p ∈ l := by
  have hmem : Primrec fun p : ℕ × ℕ ↦ l.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (l.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

private def encodeArithRel : ∀ {n : ℕ}, ArithRel n → ℕ
  | _, .zero => 0 | _, .le => 1 | _, .add => 2 | _, .mul => 3

private lemma encodeArithRel_injective {n : ℕ} :
    Function.Injective (encodeArithRel (n := n)) := by
  intro r₁ r₂ h; cases r₁ <;> cases r₂ <;> first | rfl | cases h

private lemma computablePred_arithRelRange :
    ComputablePred fun p : ℕ × ℕ ↦
      ∃ r : arithRelLang.Relations p.1, encodeArithRel r = p.2 := by
  refine (computablePred_mem_pairList [(1, 0), (2, 1), (3, 2), (3, 3)]).of_eq fun ⟨n, c⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by cases r <;> simp [encodeArithRel] at hr <;> simp [hr]⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨ArithRel.zero, rfl⟩
  · exact ⟨ArithRel.le, rfl⟩
  · exact ⟨ArithRel.add, rfl⟩
  · exact ⟨ArithRel.mul, rfl⟩

private lemma computablePred_arithEmptyFuncRange :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ f : arithRelLang.Functions p.1, Empty.elim f = p.2 := by
  have hfalse : ComputablePred fun _ : ℕ × ℕ ↦ False :=
    Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp)
  exact hfalse.of_eq fun _ ↦ ⟨False.elim, fun ⟨f, _⟩ ↦ f.elim⟩

/-- `arithRelLang` is a computable first-order language. -/
@[no_expose]
instance instComputableLanguageArithRelLang :
    FirstOrder.Language.ComputableLanguage arithRelLang where
  encodeFunc {_} := Empty.elim
  encodeFunc_injective {_} f := f.elim
  encodeRel {_} := encodeArithRel
  encodeRel_injective {_} _ _ h := encodeArithRel_injective h
  computablePred_funcRange := computablePred_arithEmptyFuncRange
  computablePred_relRange := computablePred_arithRelRange

/-- Standard finite initial-segment `arithRelLang`-structure on `Fin n`, interpreting `zero`, `le`,
`add`, and `mul` via natural-number `= 0`, `≤`, `+`, and `*`. -/
@[instance_reducible]
def finArithStructure (n : ℕ) : arithRelLang.Structure (Fin n) where
  funMap {_} f _ := f.elim
  RelMap {_} r xs := match r with
    | .zero => (xs 0).val = 0
    | .le => (xs 0).val ≤ (xs 1).val
    | .add => (xs 0).val + (xs 1).val = (xs 2).val
    | .mul => (xs 0).val * (xs 1).val = (xs 2).val

/-- Definitional unfolding of `finArithStructure`. -/
theorem finArithStructure_def (n : ℕ) :
    finArithStructure n =
      { funMap := fun {_} f _ ↦ f.elim
        RelMap := fun {_} r xs ↦ match r with
          | .zero => (xs 0).val = 0
          | .le => (xs 0).val ≤ (xs 1).val
          | .add => (xs 0).val + (xs 1).val = (xs 2).val
          | .mul => (xs 0).val * (xs 1).val = (xs 2).val } := rfl

end ArithRelLang

/-! ### 3. Initial-Segment Arithmetic Axioms and Finite Model Classification -/

section InitialSegmentAxioms

private def vTerm {n : ℕ} (x : Fin n) : arithRelLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr x)

private def eqVar {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  (vTerm x).bdEqual (vTerm y)

private def zeroF {n : ℕ} (x : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.zero : arithRelLang.Relations 1) ![vTerm x]

private def leF {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.le : arithRelLang.Relations 2) ![vTerm x, vTerm y]

private def addF {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.add : arithRelLang.Relations 3) ![vTerm x, vTerm y, vTerm z]

private def mulF {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
  BoundedFormula.rel (ArithRel.mul : arithRelLang.Relations 3) ![vTerm x, vTerm y, vTerm z]

private def iffF {n : ℕ} (φ ψ : arithRelLang.BoundedFormula Empty n) :
    arithRelLang.BoundedFormula Empty n := (φ.imp ψ) ⊓ (ψ.imp φ)

private def isSuccF (n : ℕ) (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
  leF x y ⊓ ∼(eqVar x y) ⊓ BoundedFormula.all
    ((leF x.castSucc (Fin.last n) ⊓ ∼(eqVar x.castSucc (Fin.last n))).imp
      (leF y.castSucc (Fin.last n)))

private lemma realize_eqVar {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y : Fin n) (xs : Fin n → M) : (eqVar x y).Realize Empty.elim xs ↔ xs x = xs y := by
  simp [eqVar, vTerm]

private lemma realize_zeroF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x : Fin n) (xs : Fin n → M) :
    (zeroF x).Realize Empty.elim xs ↔ Structure.RelMap (L :=
      arithRelLang) ArithRel.zero ![xs x] := by
  dsimp only [zeroF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.zero)
    (funext fun i ↦ by fin_cases i; rfl))

private lemma realize_leF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y : Fin n) (xs : Fin n → M) :
    (leF x y).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.le ![xs x, xs y] := by
  dsimp only [leF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.le)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_addF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y z : Fin n) (xs : Fin n → M) :
    (addF x y z).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.add ![xs x, xs y, xs z] := by
  dsimp only [addF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.add)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_mulF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (x y z : Fin n) (xs : Fin n → M) :
    (mulF x y z).Realize Empty.elim xs ↔
      Structure.RelMap (L := arithRelLang) ArithRel.mul ![xs x, xs y, xs z] := by
  dsimp only [mulF, BoundedFormula.Realize, vTerm, Term.realize, Sum.elim_inr]
  exact iff_of_eq (congrArg (Structure.RelMap (L := arithRelLang) ArithRel.mul)
    (funext fun i ↦ by fin_cases i <;> rfl))

private lemma realize_iffF {M : Type*} [arithRelLang.Structure M] {n : ℕ}
    (φ ψ : arithRelLang.BoundedFormula Empty n) (xs : Fin n → M) :
    (iffF φ ψ).Realize Empty.elim xs ↔ (φ.Realize Empty.elim xs ↔ ψ.Realize Empty.elim xs) := by
  simp [iffF, iff_iff_implies_and_implies]

/-- First-order `arithRelLang`-sentence axiomatizing an initial segment of natural-number
arithmetic: unique `zero`, linear order `le` with minimum `zero`, immediate successor existence
for every non-maximal element, and recursive defining equations for `add` and `mul`. -/
def segAxiomsSent : arithRelLang.Sentence :=
  let v {n : ℕ} (x : Fin n) : arithRelLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr x)
  let eq {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n := (v x).bdEqual (v y)
  let zf {n : ℕ} (x : Fin n) : arithRelLang.BoundedFormula Empty n :=
    BoundedFormula.rel (ArithRel.zero : arithRelLang.Relations 1) ![v x]
  let lf {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
    BoundedFormula.rel (ArithRel.le : arithRelLang.Relations 2) ![v x, v y]
  let af {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
    BoundedFormula.rel (ArithRel.add : arithRelLang.Relations 3) ![v x, v y, v z]
  let mf {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
    BoundedFormula.rel (ArithRel.mul : arithRelLang.Relations 3) ![v x, v y, v z]
  let iff {n : ℕ} (φ ψ : arithRelLang.BoundedFormula Empty n) := (φ.imp ψ) ⊓ (ψ.imp φ)
  let succ (n : ℕ) (x y : Fin n) := lf x y ⊓ ∼(eq x y) ⊓ BoundedFormula.all
    ((lf x.castSucc (Fin.last n) ⊓ ∼(eq x.castSucc (Fin.last n))).imp (lf y.castSucc (Fin.last n)))
  (∃' (zf 0 ⊓ ∀' (zf 1 ⟹ eq 1 0))) ⊓ (∀' (lf 0 0)) ⊓
  (∀' (∀' ((lf 0 1 ⊓ lf 1 0) ⟹ eq 0 1))) ⊓ (∀' (∀' (∀' ((lf 0 1 ⊓ lf 1 2) ⟹ lf 0 2)))) ⊓
  (∀' (∀' (lf 0 1 ⊔ lf 1 0))) ⊓ (∀' (∀' (zf 0 ⟹ lf 0 1))) ⊓
  (∀' ((∀' (lf 1 0)) ⊔ (∃' (succ 2 0 1)))) ⊓
  (∀' (∀' (∀' (zf 1 ⟹ iff (af 0 1 2) (eq 2 0))))) ⊓
  (∀' (∀' (∀' (∀' (succ 4 1 2 ⟹ iff (af 0 2 3) (∃' (af 0 1 4 ⊓ succ 5 4 3))))))) ⊓
  (∀' (∀' (∀' (zf 1 ⟹ iff (mf 0 1 2) (eq 2 1))))) ⊓
  (∀' (∀' (∀' (∀' (succ 4 1 2 ⟹ iff (mf 0 2 3) (∃' (mf 0 1 4 ⊓ af 4 0 3)))))))

/-- Definitional unfolding of `segAxiomsSent` in terms of primitive relation atoms. -/
theorem segAxiomsSent_def :
    segAxiomsSent =
      let v {n : ℕ} (x : Fin n) : arithRelLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr x)
      let eq {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n := (v x).bdEqual (v y)
      let zf {n : ℕ} (x : Fin n) : arithRelLang.BoundedFormula Empty n :=
        BoundedFormula.rel (ArithRel.zero : arithRelLang.Relations 1) ![v x]
      let lf {n : ℕ} (x y : Fin n) : arithRelLang.BoundedFormula Empty n :=
        BoundedFormula.rel (ArithRel.le : arithRelLang.Relations 2) ![v x, v y]
      let af {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
        BoundedFormula.rel (ArithRel.add : arithRelLang.Relations 3) ![v x, v y, v z]
      let mf {n : ℕ} (x y z : Fin n) : arithRelLang.BoundedFormula Empty n :=
        BoundedFormula.rel (ArithRel.mul : arithRelLang.Relations 3) ![v x, v y, v z]
      let iff {n : ℕ} (φ ψ : arithRelLang.BoundedFormula Empty n) := (φ.imp ψ) ⊓ (ψ.imp φ)
      let succ (n : ℕ) (x y : Fin n) := lf x y ⊓ ∼(eq x y) ⊓ BoundedFormula.all
        ((lf x.castSucc (Fin.last n) ⊓ ∼(eq x.castSucc (Fin.last n))).imp
          (lf y.castSucc (Fin.last n)))
      (∃' (zf 0 ⊓ ∀' (zf 1 ⟹ eq 1 0))) ⊓ (∀' (lf 0 0)) ⊓
      (∀' (∀' ((lf 0 1 ⊓ lf 1 0) ⟹ eq 0 1))) ⊓ (∀' (∀' (∀' ((lf 0 1 ⊓ lf 1 2) ⟹ lf 0 2)))) ⊓
      (∀' (∀' (lf 0 1 ⊔ lf 1 0))) ⊓ (∀' (∀' (zf 0 ⟹ lf 0 1))) ⊓
      (∀' ((∀' (lf 1 0)) ⊔ (∃' (succ 2 0 1)))) ⊓
      (∀' (∀' (∀' (zf 1 ⟹ iff (af 0 1 2) (eq 2 0))))) ⊓
      (∀' (∀' (∀' (∀' (succ 4 1 2 ⟹ iff (af 0 2 3) (∃' (af 0 1 4 ⊓ succ 5 4 3))))))) ⊓
      (∀' (∀' (∀' (zf 1 ⟹ iff (mf 0 1 2) (eq 2 1))))) ⊓
      (∀' (∀' (∀' (∀' (succ 4 1 2 ⟹ iff (mf 0 2 3) (∃' (mf 0 1 4 ⊓ af 4 0 3))))))) := rfl

private lemma segAxiomsSent_eq_helpers :
    segAxiomsSent =
      (∃' (zeroF 0 ⊓ ∀' (zeroF 1 ⟹ eqVar 1 0))) ⊓ (∀' (leF 0 0)) ⊓
      (∀' (∀' ((leF 0 1 ⊓ leF 1 0) ⟹ eqVar 0 1))) ⊓
      (∀' (∀' (∀' ((leF 0 1 ⊓ leF 1 2) ⟹ leF 0 2)))) ⊓
      (∀' (∀' (leF 0 1 ⊔ leF 1 0))) ⊓ (∀' (∀' (zeroF 0 ⟹ leF 0 1))) ⊓
      (∀' ((∀' (leF 1 0)) ⊔ (∃' (isSuccF 2 0 1)))) ⊓
      (∀' (∀' (∀' (zeroF 1 ⟹ iffF (addF 0 1 2) (eqVar 2 0))))) ⊓
      (∀' (∀' (∀' (∀' (isSuccF 4 1 2 ⟹ iffF (addF 0 2 3) (∃' (addF 0 1 4 ⊓ isSuccF 5 4 3))))))) ⊓
      (∀' (∀' (∀' (zeroF 1 ⟹ iffF (mulF 0 1 2) (eqVar 2 1))))) ⊓
      (∀' (∀' (∀' (∀' (isSuccF 4 1 2 ⟹ iffF (mulF 0 2 3) (∃' (mulF 0 1 4 ⊓ addF 4 0 3))))))) := rfl

private structure SegStruct (R : Type*) where
  z₀ : R
  le : R → R → Prop
  addR : R → R → R → Prop
  mulR : R → R → R → Prop

private def SegStruct.IsSucc {R : Type*} (S : SegStruct R) (x y : R) : Prop :=
  S.le x y ∧ x ≠ y ∧ ∀ w : R, S.le x w → x ≠ w → S.le y w

private def SegStruct.SatisfiesAxioms {R : Type*} (S : SegStruct R) : Prop :=
  (∀ x : R, S.le x x) ∧ (∀ x y : R, S.le x y → S.le y x → x = y) ∧
  (∀ x y z : R, S.le x y → S.le y z → S.le x z) ∧ (∀ x y : R, S.le x y ∨ S.le y x) ∧
  (∀ x : R, S.le S.z₀ x) ∧ (∀ x : R, (∀ y : R, S.le y x) ∨ ∃ y : R, S.IsSucc x y) ∧
  (∀ x z : R, S.addR x S.z₀ z ↔ z = x) ∧
  (∀ x y y' z : R, S.IsSucc y y' → (S.addR x y' z ↔ ∃ w : R, S.addR x y w ∧ S.IsSucc w z)) ∧
  (∀ x z : R, S.mulR x S.z₀ z ↔ z = S.z₀) ∧
  (∀ x y y' z : R, S.IsSucc y y' → (S.mulR x y' z ↔ ∃ w : R, S.mulR x y w ∧ S.addR w x z))

private noncomputable def SegStruct.embed {R : Type*} (S : SegStruct R) : ℕ → Option R
  | 0 => some S.z₀
  | n + 1 => match S.embed n with
    | none => none
    | some v => @dite _ (∃ y, S.IsSucc v y) (Classical.propDecidable _)
        (fun h ↦ some h.choose) (fun _ ↦ none)

private lemma SegStruct.embed_succ_iff {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms)
    (n : ℕ) (y : R) : S.embed (n + 1) = some y ↔ ∃ x, S.embed n = some x ∧ S.IsSucc x y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hsucc⟩ ↦ ?_⟩
  · unfold SegStruct.embed at h
    cases he : S.embed n with
    | none => rw [he] at h; cases h
    | some x =>
      rw [he] at h; dsimp only at h; split_ifs at h with hex
      exact ⟨x, rfl, (Option.some.inj h) ▸ hex.choose_spec⟩
  · have hex : ∃ y', S.IsSucc x y' := ⟨y, hsucc⟩
    unfold SegStruct.embed; simp only [hx, hex, ↓reduceDIte, Option.some.injEq]
    have h1 := hex.choose_spec
    exact hS.2.1 _ y (h1.2.2 y hsucc.1 hsucc.2.1) (hsucc.2.2 _ h1.1 h1.2.1)

private lemma SegStruct.embed_isSome_of_le {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {m n : ℕ} {v : R}, m ≤ n → S.embed n = some v → ∃ u, S.embed m = some u
  | _, 0, v, hmn, hv => ⟨v, (Nat.eq_zero_of_le_zero hmn).symm ▸ hv⟩
  | m, n + 1, v, hmn, hv => by
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨v, hv⟩
    · exact S.embed_isSome_of_le hS (Nat.lt_succ_iff.mp hlt)
        ((S.embed_succ_iff hS n v).mp hv).choose_spec.1

private lemma SegStruct.embed_lt_of_lt {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {m n : ℕ} {u v : R}, m < n → S.embed m = some u → S.embed n = some v →
      S.le u v ∧ u ≠ v := by
  intro m n; induction n with
  | zero => intro _ _ hlt; omega
  | succ n ih =>
    intro u v hlt hu hv
    obtain ⟨w, hw, hsucc⟩ := (S.embed_succ_iff hS n v).mp hv
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
    · exact (Option.some.inj (hu.symm.trans hw)) ▸ ⟨hsucc.1, hsucc.2.1⟩
    · obtain ⟨hle, -⟩ := ih hlt' hu hw
      refine ⟨hS.2.2.1 u w v hle hsucc.1, fun heq ↦ ?_⟩
      subst heq; exact hsucc.2.1 (hS.2.1 w u hsucc.1 hle)

private lemma SegStruct.embed_inj {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms)
    {m n : ℕ} {u : R} (hm : S.embed m = some u) (hn : S.embed n = some u) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · exact False.elim ((S.embed_lt_of_lt hS hlt hm hn).2 rfl)
  · rfl
  · exact False.elim ((S.embed_lt_of_lt hS hgt hn hm).2 rfl)

private lemma SegStruct.embed_le_iff {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms)
    {m n : ℕ} {u v : R} (hu : S.embed m = some u) (hv : S.embed n = some v) :
    S.le u v ↔ m ≤ n := by
  refine ⟨fun hle ↦ ?_, fun hmn ↦ ?_⟩
  · by_contra hnot
    obtain ⟨hvu, hne⟩ := S.embed_lt_of_lt hS (Nat.lt_of_not_ge hnot) hv hu
    exact hne (hS.2.1 v u hvu hle)
  · rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact (Option.some.inj (hu.symm.trans hv)) ▸ hS.1 u
    · exact (S.embed_lt_of_lt hS hlt hu hv).1

private lemma SegStruct.nonstandard_gt_all {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms)
    {u : R} (hns : ∀ k : ℕ, S.embed k ≠ some u) :
    ∀ k : ℕ, ∃ vk, S.embed k = some vk ∧ S.le vk u ∧ vk ≠ u := by
  intro k; induction k with
  | zero => exact ⟨S.z₀, rfl, hS.2.2.2.2.1 u, fun h ↦ hns 0 (congrArg some h)⟩
  | succ k ih =>
    obtain ⟨vk, hvk, hle, hne⟩ := ih
    obtain ⟨vk', hsucc⟩ :=
      (hS.2.2.2.2.2.1 vk).resolve_left fun hmax ↦ hne (hS.2.1 vk u hle (hmax u))
    have hvk'_eq := (S.embed_succ_iff hS k vk').mpr ⟨vk, hvk, hsucc⟩
    exact ⟨vk', hvk'_eq, hsucc.2.2 u hle hne, fun h ↦ hns (k + 1) (h ▸ hvk'_eq)⟩

private lemma SegStruct.embed_add_iff {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {a b : ℕ} {va vb : R}, S.embed a = some va → S.embed b = some vb →
      ∀ z : R, S.addR va vb z ↔ S.embed (a + b) = some z := by
  intro a b; induction b with
  | zero =>
    intro va vb hva hvb z; obtain rfl := Option.some.inj hvb
    rw [hS.2.2.2.2.2.2.1 va z, Nat.add_zero, hva, Option.some.injEq, eq_comm]
  | succ b ih =>
    intro va vb' hva hvb' z
    obtain ⟨vb, hvb, hsucc⟩ := (S.embed_succ_iff hS b vb').mp hvb'
    rw [hS.2.2.2.2.2.2.2.1 va vb vb' z hsucc, Nat.add_succ, S.embed_succ_iff hS (a + b) z]
    exact ⟨fun ⟨w, hadd, hws⟩ ↦ ⟨w, (ih hva hvb w).mp hadd, hws⟩,
      fun ⟨w, hw, hws⟩ ↦ ⟨w, (ih hva hvb w).mpr hw, hws⟩⟩

private lemma SegStruct.embed_mul_iff {R : Type*} {S : SegStruct R} (hS : S.SatisfiesAxioms) :
    ∀ {a b : ℕ} {va vb : R}, S.embed a = some va → S.embed b = some vb →
      ∀ z : R, S.mulR va vb z ↔ S.embed (a * b) = some z := by
  intro a b; induction b with
  | zero =>
    intro va vb hva hvb z; obtain rfl := Option.some.inj hvb
    rw [hS.2.2.2.2.2.2.2.2.1 va z, Nat.mul_zero]; simp [SegStruct.embed, eq_comm]
  | succ b ih =>
    intro va vb' hva hvb' z
    obtain ⟨vb, hvb, hsucc⟩ := (S.embed_succ_iff hS b vb').mp hvb'
    rw [hS.2.2.2.2.2.2.2.2.2 va vb vb' z hsucc]
    refine ⟨fun ⟨w, hmul, hadd⟩ ↦ ?_, fun hmul ↦ ?_⟩
    · rw [Nat.mul_succ]; exact (S.embed_add_iff hS ((ih hva hvb w).mp hmul) hva z).mp hadd
    · rw [Nat.mul_succ] at hmul
      obtain ⟨w, hw⟩ := S.embed_isSome_of_le hS (Nat.le_add_right (a * b) a) hmul
      exact ⟨w, (ih hva hvb w).mpr hw, (S.embed_add_iff hS hw hva z).mpr hmul⟩

private noncomputable def segOfStruct (M : Type*) [Nonempty M] [arithRelLang.Structure M] :
    SegStruct M where
  z₀ := @dite _ (∃ z : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z])
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ Classical.arbitrary M)
  le x y := Structure.RelMap (L := arithRelLang) ArithRel.le ![x, y]
  addR x y z := Structure.RelMap (L := arithRelLang) ArithRel.add ![x, y, z]
  mulR x y z := Structure.RelMap (L := arithRelLang) ArithRel.mul ![x, y, z]

private lemma realize_isSuccF {M : Type*} [Nonempty M] [arithRelLang.Structure M] {n : ℕ}
    (x y : Fin n) (xs : Fin n → M) :
    (isSuccF n x y).Realize Empty.elim xs ↔ (segOfStruct M).IsSucc (xs x) (xs y) := by
  simp only [isSuccF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_leF, realize_eqVar,
    Fin.snoc_castSucc, Fin.snoc_last, SegStruct.IsSucc, segOfStruct, and_assoc, and_imp]

private lemma realize_segAxiomsSent_iff {M : Type*} [Nonempty M] [arithRelLang.Structure M] :
    M ⊨ segAxiomsSent ↔
      (∃ z₀ : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z₀] ∧
        ∀ w : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![w] → w = z₀) ∧
      (∀ x : M, (segOfStruct M).le x x) ∧
      (∀ x y : M, (segOfStruct M).le x y → (segOfStruct M).le y x → x = y) ∧
      (∀ x y z : M, (segOfStruct M).le x y → (segOfStruct M).le y z → (segOfStruct M).le x z) ∧
      (∀ x y : M, (segOfStruct M).le x y ∨ (segOfStruct M).le y x) ∧
      (∀ z x : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z] →
        (segOfStruct M).le z x) ∧
      (∀ x : M, (∀ y : M, (segOfStruct M).le y x) ∨ ∃ y : M, (segOfStruct M).IsSucc x y) ∧
      (∀ x z₀ z : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z₀] →
        ((segOfStruct M).addR x z₀ z ↔ z = x)) ∧
      (∀ x y y' z : M, (segOfStruct M).IsSucc y y' →
        ((segOfStruct M).addR x y' z ↔
          ∃ w : M, (segOfStruct M).addR x y w ∧ (segOfStruct M).IsSucc w z)) ∧
      (∀ x z₀ z : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z₀] →
        ((segOfStruct M).mulR x z₀ z ↔ z = z₀)) ∧
      (∀ x y y' z : M, (segOfStruct M).IsSucc y y' →
        ((segOfStruct M).mulR x y' z ↔
          ∃ w : M, (segOfStruct M).mulR x y w ∧ (segOfStruct M).addR w x z)) := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    segAxiomsSent_eq_helpers]
  simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_imp,
    realize_zeroF, realize_leF, realize_addF, realize_mulF, realize_eqVar, realize_iffF,
    realize_isSuccF, segOfStruct, and_assoc]
  simp [Fin.snoc]

private lemma satisfiesAxioms_of_models_segAxiomsSent {M : Type*} [Nonempty M]
    [arithRelLang.Structure M] (hM : M ⊨ segAxiomsSent) :
    (segOfStruct M).SatisfiesAxioms ∧
      ∀ w : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![w] ↔
        w = (segOfStruct M).z₀ := by
  classical
  rw [realize_segAxiomsSent_iff] at hM
  obtain ⟨⟨u, hu, hu_uniq⟩, hRefl, hAnti, hTrans, hTot, hZMin, hSucc, hAddZ, hAddS,
    hMulZ, hMulS⟩ := hM
  have hex : ∃ z : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![z] := ⟨u, hu⟩
  have hz₀_rel :
      Structure.RelMap (L := arithRelLang) ArithRel.zero ![(segOfStruct M).z₀] := by
    dsimp only [segOfStruct]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
  have hz₀_eq : (segOfStruct M).z₀ = u := hu_uniq _ hz₀_rel
  refine ⟨⟨hRefl, hAnti, hTrans, hTot, fun x ↦ hZMin _ x hz₀_rel, hSucc,
    fun x z ↦ hAddZ x _ z hz₀_rel, hAddS, fun x z ↦ hMulZ x _ z hz₀_rel, hMulS⟩,
    fun w ↦ ⟨fun hw ↦ (hu_uniq w hw).trans hz₀_eq.symm, fun h ↦ h ▸ hz₀_rel⟩⟩

private lemma finite_models_segAxiomsSent_standard {M : Type*} [Nonempty M] [Finite M]
    [arithRelLang.Structure M] (hM : M ⊨ segAxiomsSent) :
    ∀ x : M, ∃ k : ℕ, (segOfStruct M).embed k = some x := by
  have hS := (satisfiesAxioms_of_models_segAxiomsSent hM).1
  intro x; by_contra hns; push Not at hns
  have hall := (segOfStruct M).nonstandard_gt_all hS hns
  let f : ℕ → M := fun k ↦ (hall k).choose
  have hf : Function.Injective f := fun k₁ k₂ heq ↦ by
    have h1 : (segOfStruct M).embed k₁ = some (f k₁) := (hall k₁).choose_spec.1
    have h2 : (segOfStruct M).embed k₂ = some (f k₂) := (hall k₂).choose_spec.1
    exact (segOfStruct M).embed_inj hS (heq ▸ h1) h2
  exact (Infinite.of_injective f hf).not_finite ‹Finite M›

/-- Every finite nonempty model `M` of `segAxiomsSent` embeds `0, ..., Nat.card M - 1`
exhaustively onto `M`, preserving `zero`, `le`, `add`, and `mul`. -/
theorem exists_equiv_fin_of_models_segAxiomsSent (M : Type*) [Nonempty M] [Finite M]
    [arithRelLang.Structure M] (hM : M ⊨ segAxiomsSent) :
    ∃ e : Fin (Nat.card M) ≃ M,
      (∀ x : M, Structure.RelMap (L := arithRelLang) ArithRel.zero ![x] ↔
        x = e ⟨0, Nat.card_pos⟩) ∧
      (∀ i j : Fin (Nat.card M),
        Structure.RelMap (L := arithRelLang) ArithRel.le ![e i, e j] ↔ i.val ≤ j.val) ∧
      (∀ i j k : Fin (Nat.card M),
        Structure.RelMap (L := arithRelLang) ArithRel.add ![e i, e j, e k] ↔
          i.val + j.val = k.val) ∧
      (∀ i j k : Fin (Nat.card M),
        Structure.RelMap (L := arithRelLang) ArithRel.mul ![e i, e j, e k] ↔
          i.val * j.val = k.val) := by
  obtain ⟨hS, hz_iff⟩ := satisfiesAxioms_of_models_segAxiomsSent hM
  let S := segOfStruct M
  have hex_none : ∃ k : ℕ, S.embed k = none := by
    by_contra hall; push Not at hall
    have hsome : ∀ k : ℕ, ∃ v, S.embed k = some v := fun k ↦ Option.ne_none_iff_exists'.mp (hall k)
    let f : ℕ → M := fun k ↦ (hsome k).choose
    have hf : Function.Injective f := fun k₁ k₂ heq ↦ by
      have h1 : S.embed k₁ = some (f k₁) := (hsome k₁).choose_spec
      have h2 : S.embed k₂ = some (f k₂) := (hsome k₂).choose_spec
      exact S.embed_inj hS (heq ▸ h1) h2
    exact (Infinite.of_injective f hf).not_finite ‹Finite M›
  let N : ℕ := Nat.find hex_none
  have hN_none : S.embed N = none := Nat.find_spec hex_none
  have hlt_some : ∀ k : ℕ, k < N → ∃ v, S.embed k = some v := fun k hk ↦
    Option.ne_none_iff_exists'.mp (Nat.find_min hex_none hk)
  have hge_none : ∀ k : ℕ, N ≤ k → S.embed k = none := fun k hk ↦ by
    by_contra hne; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨u, hu⟩ := S.embed_isSome_of_le hS hk hv; rw [hN_none] at hu; cases hu
  let g : Fin N → M := fun i ↦ (hlt_some i.1 i.2).choose
  have hg_embed : ∀ i : Fin N, S.embed i.1 = some (g i) := fun i ↦ (hlt_some i.1 i.2).choose_spec
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i j heq ↦ Fin.ext (S.embed_inj hS (hg_embed i) (heq ▸ hg_embed j)), fun x ↦ ?_⟩
    obtain ⟨k, hk⟩ := finite_models_segAxiomsSent_standard hM x
    have hkN : k < N := by
      by_contra hge; have hkn := hge_none k (Nat.le_of_not_lt hge); rw [hk] at hkn; cases hkn
    exact ⟨⟨k, hkN⟩, Option.some.inj ((hg_embed ⟨k, hkN⟩).symm.trans hk)⟩
  let eN : Fin N ≃ M := Equiv.ofBijective g hg_bij
  have hcard : Nat.card M = N := (Nat.card_congr eN.symm).trans (Nat.card_fin N)
  let e : Fin (Nat.card M) ≃ M := (Fin.castOrderIso hcard).toEquiv.trans eN
  have he_embed : ∀ i : Fin (Nat.card M), S.embed i.1 = some (e i) := fun i ↦
    hg_embed ((Fin.castOrderIso hcard).toEquiv i)
  refine ⟨e, fun x ↦ ?_, fun i j ↦ S.embed_le_iff hS (he_embed i) (he_embed j),
    fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · rw [hz_iff x, Option.some.inj (he_embed ⟨0, Nat.card_pos⟩)]
  · change S.addR (e i) (e j) (e k) ↔ i.1 + j.1 = k.1
    rw [S.embed_add_iff hS (he_embed i) (he_embed j) (e k)]
    exact ⟨fun h ↦ S.embed_inj hS h (he_embed k), fun h ↦ h ▸ he_embed k⟩
  · change S.mulR (e i) (e j) (e k) ↔ i.1 * j.1 = k.1
    rw [S.embed_mul_iff hS (he_embed i) (he_embed j) (e k)]
    exact ⟨fun h ↦ S.embed_inj hS h (he_embed k), fun h ↦ h ▸ he_embed k⟩

private lemma isSucc_finArithStructure_iff (B : ℕ) (x y : Fin (B + 1)) :
    @SegStruct.IsSucc (Fin (B + 1))
      (@segOfStruct (Fin (B + 1)) _ (finArithStructure (B + 1))) x y ↔ y.val = x.val + 1 := by
  dsimp only [SegStruct.IsSucc, segOfStruct, Structure.RelMap, finArithStructure]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hle, hne, hmin⟩
    have hlt : x.val < y.val := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
    have hle' := hmin ⟨x.val + 1, by omega⟩ (by dsimp; omega) (fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega)
    dsimp only [Fin.val_mk] at hle'; omega
  · intro hval
    refine ⟨by omega, fun h ↦ by subst h; omega, fun w hxw hne ↦ ?_⟩
    have hlt : x.val < w.val := lt_of_le_of_ne hxw (Fin.val_ne_of_ne hne); omega

/-- For every `B : ℕ`, `Fin (B + 1)` with `finArithStructure (B + 1)` models `segAxiomsSent`. -/
theorem finArithStructure_models_segAxiomsSent (B : ℕ) :
    @FirstOrder.Language.Sentence.Realize arithRelLang (Fin (B + 1))
      (finArithStructure (B + 1)) segAxiomsSent := by
  let _ := finArithStructure (B + 1)
  rw [realize_segAxiomsSent_iff]
  simp only [isSucc_finArithStructure_iff]
  dsimp only [segOfStruct, Structure.RelMap, finArithStructure]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  refine ⟨⟨⟨0, Nat.succ_pos B⟩, rfl, fun w hw ↦ Fin.ext hw⟩,
    fun _ ↦ le_rfl, fun _ _ hxy hyx ↦ Fin.ext (le_antisymm hxy hyx),
    fun _ _ _ hxy hyz ↦ le_trans hxy hyz, fun x y ↦ le_total x.val y.val,
    fun _ _ hz ↦ by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; by_cases htop : x.val = B
    · exact Or.inl fun _ ↦ by omega
    · exact Or.inr ⟨⟨x.val + 1, by omega⟩, rfl⟩
  · intro _ _ _ hz₀; rw [hz₀, Nat.add_zero]; exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
  · intro x y _ _ hy'; rw [hy']
    refine ⟨fun hsum ↦ ⟨⟨x.val + y.val, by omega⟩, rfl, by dsimp; omega⟩, ?_⟩
    rintro ⟨_, hw1, hw2⟩; omega
  · intro _ _ _ hz₀; rw [hz₀, Nat.mul_zero]; exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h,
    hz₀]⟩
  · intro x y _ _ hy'; rw [hy']
    refine ⟨fun hprod ↦ ?_, fun ⟨_, hw1, hw2⟩ ↦ ?_⟩
    · rw [Nat.mul_succ] at hprod; exact ⟨⟨x.val * y.val, by omega⟩, rfl, hprod⟩
    · rw [Nat.mul_succ, hw1, hw2]

end InitialSegmentAxioms

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete finite model witness: `Fin 2` with `finArithStructure 2` models `segAxiomsSent`. -/
theorem fin_two_models_segAxiomsSent :
    @FirstOrder.Language.Sentence.Realize arithRelLang (Fin 2) (finArithStructure 2)
      segAxiomsSent := finArithStructure_models_segAxiomsSent 1

/-- Positive non-vacuity witness: `arithRelLang` admits a finitely valid sentence. -/
theorem exists_finitelyValid_arithRelLang :
    ∃ α : arithRelLang.Sentence, FinitelyValid arithRelLang α :=
  ⟨⊤, finitelyValid_top arithRelLang⟩

/-- Negative separation witness: `arithRelLang` admits a sentence that is not finitely valid
(refuted already on `Fin 2`). -/
theorem exists_not_finitelyValid_arithRelLang :
    ∃ α : arithRelLang.Sentence, ¬ FinitelyValid arithRelLang α :=
  ⟨∼segAxiomsSent, fun h ↦ @h (Fin 2) inferInstance inferInstance (finArithStructure 2)
    fin_two_models_segAxiomsSent⟩

end Witnesses

end FirstOrder.Language
