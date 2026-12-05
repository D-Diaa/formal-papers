module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import PaperLib.Computability.Circuit.AlgebraicFormula.Defs

/-!
# Parse Trees, Monomial Expansions, and Semantic Formula Classes

This module develops inductive parse trees of algebraic formulas, their non-commutative and
commutative monomial expansions, and the semantic notions of non-vanishing gates, semantic
homogeneity, and monotonicity.

## Main definitions

- `PaperLib.AlgFormula.wordToMonomial`: monoid homomorphism projecting `FreeMonoid ι` words to
  commutative exponent vectors `ι →₀ ℕ`.
- `PaperLib.AlgFormula.ParseTree`, `PaperLib.AlgFormula.ParseTree.instFintype`,
  `PaperLib.AlgFormula.ParseTree.scalar`, `PaperLib.AlgFormula.ParseTree.word`,
  `PaperLib.AlgFormula.ParseTree.monomial`, `PaperLib.AlgFormula.ParseTree.evalNC`,
  `PaperLib.AlgFormula.ParseTree.evalComm`: inductive parse trees and their monomial evaluations.
- `PaperLib.AlgFormula.NoZeroGateNC`, `PaperLib.AlgFormula.NoZeroGateComm`,
  `PaperLib.AlgFormula.IsHomogeneousNC`, `PaperLib.AlgFormula.IsHomogeneousComm`,
  `PaperLib.AlgFormula.IsMonotoneNC`, `PaperLib.AlgFormula.IsMonotoneComm`: semantic formula
  predicates.

## Main results

- `PaperLib.AlgFormula.sum_evalNC_parseTree`, `PaperLib.AlgFormula.sum_evalComm_parseTree`:
  parse-tree sum expansions for non-commutative and commutative evaluation.
- `PaperLib.AlgFormula.IsWellFormed.nonempty_parseTree`,
  `PaperLib.AlgFormula.IsWellFormed.scalar_ne_zero`,
  `PaperLib.AlgFormula.IsSyntacticallyHomogeneous.word_length_eq`: non-degeneracy and degree
  invariants of parse trees.
- `PaperLib.AlgFormula.isMonotoneNC_of_evalNC_eq_of_words_subset`,
  `PaperLib.AlgFormula.isMonotoneComm_of_evalComm_eq_of_monomials_subset`,
  `PaperLib.AlgFormula.isMonotoneComm_of_evalNC_eq_of_words_subset`: monotonicity transfer under
  evaluation preservation and parse-word inclusion.

## References

- A. Shpilka and A. Yehudayoff, *Arithmetic Circuits: A survey of recent results and open
  questions*, Foundations and Trends in Theoretical Computer Science 5 (2010), 207–388,
  doi:10.1561/0400000039.
- R. Saptharishi, *A survey of lower bounds in arithmetic circuit complexity* (2021), GitHub
  survey.
-/

public section

namespace PaperLib

namespace AlgFormula

section WordToMonomial

variable {F ι : Type*}

/-- Converts a non-commutative word `w : FreeMonoid ι` into its commutative exponent vector
`ι →₀ ℕ`. -/
@[expose] noncomputable def wordToMonomial (w : FreeMonoid ι) : ι →₀ ℕ :=
  (w.toList.map fun x ↦ Finsupp.single x 1).sum

@[simp, grind =] theorem wordToMonomial_one :
    wordToMonomial (1 : FreeMonoid ι) = 0 := by
  simp [wordToMonomial]

@[simp, grind =] theorem wordToMonomial_of (x : ι) :
    wordToMonomial (FreeMonoid.of x) = Finsupp.single x 1 := by
  simp [wordToMonomial]

@[simp, grind =] theorem wordToMonomial_mul (u v : FreeMonoid ι) :
    wordToMonomial (u * v) = wordToMonomial u + wordToMonomial v := by
  simp [wordToMonomial, FreeMonoid.toList_mul]

/-- The exponent of `x` in `wordToMonomial w` equals the multiplicity of `x` in `w.toList`. -/
@[simp] theorem wordToMonomial_apply [DecidableEq ι] (w : FreeMonoid ι) (x : ι) :
    wordToMonomial w x = w.toList.count x := by
  rw [wordToMonomial]
  induction w.toList with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons]
    by_cases h : hd = x
    · subst h; simp [Nat.add_comm]
    · simp [h, beq_false_of_ne h]

/-- Commutative exponent degree of `wordToMonomial w` equals the length of `w`. -/
@[simp, grind =] theorem degree_wordToMonomial (w : FreeMonoid ι) :
    (wordToMonomial w).degree = w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [FreeMonoid.toList_of_mul, List.length_cons]
    have hmul : wordToMonomial (FreeMonoid.of x * xs) =
        Finsupp.single x 1 + wordToMonomial xs := by
      rw [wordToMonomial_mul, wordToMonomial_of]
    have hdeg : (Finsupp.single x 1 + wordToMonomial xs).degree =
        (Finsupp.single x 1).degree + (wordToMonomial xs).degree := by
      simp only [Finsupp.degree_eq_weight_one, map_add]
    rw [show FreeMonoid.of x * xs = FreeMonoid.of x * xs from rfl, hmul, hdeg,
      Finsupp.degree_single, ih]
    omega

/-- `wordToMonomial` of a list product in `FreeMonoid ι` equals the sum of `wordToMonomial`. -/
@[simp, grind =] theorem wordToMonomial_list_prod (l : List (FreeMonoid ι)) :
    wordToMonomial l.prod = (l.map wordToMonomial).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

/-- Abelianization sends `FreeAlgebra.basisFreeMonoid F ι w` to
`MvPolynomial.monomial (wordToMonomial w) 1`. -/
theorem abelianize_basisFreeMonoid [CommSemiring F] (w : FreeMonoid ι) :
    FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F)
      (FreeAlgebra.basisFreeMonoid F ι w) = MvPolynomial.monomial (wordToMonomial w) 1 := by
  rw [FreeAlgebra.basisFreeMonoid_apply]
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, map_mul, FreeAlgebra.lift_ι_apply, ih]
    have hmul : wordToMonomial (FreeMonoid.of x * xs) =
        Finsupp.single x 1 + wordToMonomial xs := by
      rw [wordToMonomial_mul, wordToMonomial_of]
    rw [hmul, show (MvPolynomial.X x : MvPolynomial ι F) =
      MvPolynomial.monomial (Finsupp.single x 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one]

end WordToMonomial

/-! ### Inductive Parse Trees and Evaluations -/

/-- A parse tree of an algebraic formula `f : AlgFormula F ι`, branching at `prod` gates and
selecting one child at `sum` gates. -/
inductive ParseTree (F ι : Type*) : AlgFormula F ι → Type _ where
  /-- The unique parse tree of a `constOne` leaf. -/
  | constOne : ParseTree F ι .constOne
  /-- The unique parse tree of a `var x` leaf. -/
  | var (x : ι) : ParseTree F ι (.var x)
  /-- Parse tree of a `+`-gate choosing child index `i` and a parse tree of that child. -/
  | sum {cs : List (F × AlgFormula F ι)} (i : Fin cs.length)
      (t : ParseTree F ι cs[i].2) : ParseTree F ι (.sum cs)
  /-- Parse tree of a `×`-gate choosing one parse tree for each child. -/
  | prod {cs : List (F × AlgFormula F ι)}
      (ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2) : ParseTree F ι (.prod cs)

namespace ParseTree

section Core

variable {F ι : Type*}

/-- Equivalence between `ParseTree F ι .constOne` and `Unit`. -/
@[expose] def equivConstOne : ParseTree F ι .constOne ≃ Unit where
  toFun _ := ()
  invFun _ := .constOne
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Equivalence between `ParseTree F ι (.var x)` and `Unit`. -/
@[expose] def equivVar (x : ι) : ParseTree F ι (.var x) ≃ Unit where
  toFun _ := ()
  invFun _ := .var x
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Equivalence between `ParseTree F ι (.sum cs)` and
`Σ i : Fin cs.length, ParseTree F ι cs[i].2`. -/
@[expose] def equivSum (cs : List (F × AlgFormula F ι)) :
    ParseTree F ι (.sum cs) ≃ Σ i : Fin cs.length, ParseTree F ι cs[i].2 where
  toFun | .sum i t => ⟨i, t⟩
  invFun | ⟨i, t⟩ => .sum i t
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Equivalence between `ParseTree F ι (.prod cs)` and
`∀ i : Fin cs.length, ParseTree F ι cs[i].2`. -/
@[expose] def equivProd (cs : List (F × AlgFormula F ι)) :
    ParseTree F ι (.prod cs) ≃ ∀ i : Fin cs.length, ParseTree F ι cs[i].2 where
  toFun | .prod ts => ts
  invFun ts := .prod ts
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Every algebraic formula has finitely many parse trees. -/
noncomputable instance instFintype (f : AlgFormula F ι) : Fintype (ParseTree F ι f) :=
  match f with
  | .constOne => Fintype.ofEquiv Unit equivConstOne.symm
  | .var x => Fintype.ofEquiv Unit (equivVar x).symm
  | .sum cs =>
    have : ∀ i : Fin cs.length, Fintype (ParseTree F ι cs[i].2) := fun i ↦
      have := sizeOf_snd_lt_list (List.getElem_mem i.isLt)
      instFintype cs[i].2
    Fintype.ofEquiv (Σ i : Fin cs.length, ParseTree F ι cs[i].2) (equivSum cs).symm
  | .prod cs =>
    have : ∀ i : Fin cs.length, Fintype (ParseTree F ι cs[i].2) := fun i ↦
      have := sizeOf_snd_lt_list (List.getElem_mem i.isLt)
      instFintype cs[i].2
    Fintype.ofEquiv (∀ i : Fin cs.length, ParseTree F ι cs[i].2) (equivProd cs).symm
termination_by sizeOf f

/-- Product of scalar edge weights appearing in a parse tree. -/
def scalar [One F] [Mul F] : {f : AlgFormula F ι} → ParseTree F ι f → F
  | .constOne, .constOne => 1
  | .var _, .var _ => 1
  | .sum cs, .sum i t => cs[i].1 * t.scalar
  | .prod cs, .prod ts => (List.ofFn fun i : Fin cs.length ↦ cs[i].1 * (ts i).scalar).prod

@[simp, grind =] theorem scalar_constOne [One F] [Mul F] :
    (.constOne : ParseTree F ι .constOne).scalar = 1 := by rfl

@[simp, grind =] theorem scalar_var [One F] [Mul F] (x : ι) :
    (.var x : ParseTree F ι (.var x)).scalar = 1 := by rfl

@[simp, grind =] theorem scalar_sum [One F] [Mul F] {cs : List (F × AlgFormula F ι)}
    (i : Fin cs.length) (t : ParseTree F ι cs[i].2) :
    (ParseTree.sum i t).scalar = cs[i].1 * t.scalar := by rfl

@[simp, grind =] theorem scalar_prod [One F] [Mul F] {cs : List (F × AlgFormula F ι)}
    (ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2) :
    (ParseTree.prod ts).scalar =
      (List.ofFn fun i : Fin cs.length ↦ cs[i].1 * (ts i).scalar).prod := by rfl

/-- Ordered word of variable leaves appearing in a parse tree. -/
def word : {f : AlgFormula F ι} → ParseTree F ι f → FreeMonoid ι
  | .constOne, .constOne => 1
  | .var _, .var x => FreeMonoid.of x
  | .sum _, .sum _ t => t.word
  | .prod cs, .prod ts => (List.ofFn fun i : Fin cs.length ↦ (ts i).word).prod

@[simp, grind =] theorem word_constOne :
    (.constOne : ParseTree F ι .constOne).word = 1 := by rfl

@[simp, grind =] theorem word_var (x : ι) :
    (.var x : ParseTree F ι (.var x)).word = FreeMonoid.of x := by rfl

@[simp, grind =] theorem word_sum {cs : List (F × AlgFormula F ι)}
    (i : Fin cs.length) (t : ParseTree F ι cs[i].2) :
    (ParseTree.sum i t).word = t.word := by rfl

@[simp, grind =] theorem word_prod {cs : List (F × AlgFormula F ι)}
    (ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2) :
    (ParseTree.prod ts).word = (List.ofFn fun i : Fin cs.length ↦ (ts i).word).prod := by rfl

/-- Commutative exponent vector of the monomial computed by a parse tree. -/
@[expose] noncomputable def monomial {f : AlgFormula F ι} (t : ParseTree F ι f) : ι →₀ ℕ :=
  wordToMonomial t.word

/-- `t.monomial` equals `wordToMonomial t.word`. -/
theorem monomial_eq_wordToMonomial {f : AlgFormula F ι} (t : ParseTree F ι f) :
    t.monomial = wordToMonomial t.word := rfl

@[simp, grind =] theorem monomial_constOne :
    (.constOne : ParseTree F ι .constOne).monomial = 0 := by simp [monomial]

@[simp, grind =] theorem monomial_var (x : ι) :
    (.var x : ParseTree F ι (.var x)).monomial = Finsupp.single x 1 := by simp [monomial]

@[simp, grind =] theorem monomial_sum {cs : List (F × AlgFormula F ι)}
    (i : Fin cs.length) (t : ParseTree F ι cs[i].2) :
    (ParseTree.sum i t).monomial = t.monomial := by simp [monomial]

@[simp, grind =] theorem monomial_prod {cs : List (F × AlgFormula F ι)}
    (ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2) :
    (ParseTree.prod ts).monomial = (List.ofFn fun i : Fin cs.length ↦ (ts i).monomial).sum := by
  simp [monomial, List.map_ofFn, Function.comp_def]

/-- Non-commutative monomial computed by a parse tree in `FreeAlgebra F ι`. -/
@[expose] noncomputable def evalNC [CommSemiring F] {f : AlgFormula F ι} (t : ParseTree F ι f) :
    FreeAlgebra F ι :=
  t.scalar • FreeAlgebra.basisFreeMonoid F ι t.word

/-- Commutative monomial computed by a parse tree in `MvPolynomial ι F`. -/
@[expose] noncomputable def evalComm [CommSemiring F] {f : AlgFormula F ι} (t : ParseTree F ι f) :
    MvPolynomial ι F :=
  MvPolynomial.monomial t.monomial t.scalar

/-- Coefficient of a monomial `m` in `t.evalComm`. -/
@[simp, grind =] theorem coeff_evalComm [CommSemiring F] [DecidableEq ι] {f : AlgFormula F ι}
    (t : ParseTree F ι f) (m : ι →₀ ℕ) :
    t.evalComm.coeff m = if t.monomial = m then t.scalar else 0 := by
  by_cases h : t.monomial = m <;> simp [evalComm, MvPolynomial.coeff_monomial, h]

/-- Image of `t.evalNC` under an `F`-algebra homomorphism `φ : FreeAlgebra F ι →ₐ[F] A`. -/
theorem map_evalNC [CommSemiring F] {A : Type*} [Semiring A] [Algebra F A]
    (φ : FreeAlgebra F ι →ₐ[F] A) {f : AlgFormula F ι} (t : ParseTree F ι f) :
    φ t.evalNC = t.scalar • (t.word.toList.map fun x ↦ φ (FreeAlgebra.ι F x)).prod := by
  rw [evalNC, map_smul]
  congr 1
  rw [FreeAlgebra.basisFreeMonoid_apply]
  induction t.word using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [FreeMonoid.toList_of_mul, List.map_cons, List.prod_cons, ← ih, map_mul,
      FreeMonoid.lift_eval_of, map_mul]

@[simp, grind =] theorem abelianize_evalNC [CommSemiring F] {f : AlgFormula F ι}
    (t : ParseTree F ι f) :
    FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F) t.evalNC = t.evalComm := by
  rw [evalNC, map_smul, abelianize_basisFreeMonoid, evalComm, monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

@[simp, grind =] theorem evalNC_sum [CommSemiring F] {cs : List (F × AlgFormula F ι)}
    (i : Fin cs.length) (t : ParseTree F ι cs[i].2) :
    (ParseTree.sum i t).evalNC = cs[i].1 • t.evalNC := by
  simp [evalNC, mul_smul]

@[simp, grind =] theorem evalNC_prod [CommSemiring F] {cs : List (F × AlgFormula F ι)}
    (ts : ∀ i : Fin cs.length, ParseTree F ι cs[i].2) :
    (ParseTree.prod ts).evalNC =
      (List.ofFn fun i : Fin cs.length ↦ cs[i].1 • (ts i).evalNC).prod := by
  rw [evalNC, scalar_prod, word_prod]
  suffices h : ∀ (n : ℕ) (a : Fin n → F) (b : Fin n → FreeMonoid ι),
      (List.ofFn a).prod • FreeAlgebra.basisFreeMonoid F ι (List.ofFn b).prod =
        (List.ofFn fun i : Fin n ↦ a i • FreeAlgebra.basisFreeMonoid F ι (b i)).prod by
    simpa [evalNC, smul_smul] using
      h cs.length (fun i ↦ cs[i].1 * (ts i).scalar) (fun i ↦ (ts i).word)
  intro n a b
  induction n with
  | zero => simp [FreeAlgebra.basisFreeMonoid_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons]
    have hmul : FreeAlgebra.basisFreeMonoid F ι (b 0 * (List.ofFn fun i ↦ b i.succ).prod) =
        FreeAlgebra.basisFreeMonoid F ι (b 0) *
          FreeAlgebra.basisFreeMonoid F ι (List.ofFn fun i ↦ b i.succ).prod := by
      simp [FreeAlgebra.basisFreeMonoid_apply]
    rw [hmul, ← ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)]
    simp only [mul_smul, smul_mul_assoc, mul_smul_comm]
    exact smul_comm _ _ _

end Core

end ParseTree

section ParseTreeSum

variable {F ι : Type*}

private lemma list_ofFn_prod_sum {R : Type*} [Semiring R] :
    ∀ (n : ℕ) (T : Fin n → Type*) [∀ i, Fintype (T i)] (g : ∀ i : Fin n, T i → R),
      (List.ofFn fun i : Fin n ↦ ∑ t : T i, g i t).prod =
        ∑ ts : (∀ i : Fin n, T i), (List.ofFn fun i : Fin n ↦ g i (ts i)).prod
  | 0, T, _, g => by
    simp only [List.ofFn_zero, List.prod_nil]
    symm
    exact Finset.sum_eq_single (fun i ↦ Fin.elim0 i)
      (fun x _ hx ↦ False.elim (hx (funext fun i ↦ Fin.elim0 i)))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  | n + 1, T, _, g => by
    have ih := list_ofFn_prod_sum n (fun i ↦ T i.succ) (fun i t ↦ g i.succ t)
    rw [List.ofFn_succ, List.prod_cons, ih, Finset.sum_mul_sum]
    let e : (T 0 × ∀ i : Fin n, T i.succ) ≃ (∀ i : Fin (n + 1), T i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ts ↦ (ts 0, fun i ↦ ts i.succ)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (funext fun i ↦ rfl)
        right_inv := fun ts ↦ by ext i; cases i using Fin.cases <;> rfl }
    have hprod := Fintype.sum_prod_type
      (fun p : T 0 × (∀ i : Fin n, T i.succ) ↦
        g 0 p.1 * (List.ofFn fun i : Fin n ↦ g i.succ (p.2 i)).prod)
    rw [← hprod]
    refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ ↦ ?_
    simp [e, List.ofFn_succ]

/-- The non-commutative polynomial computed by `f` equals the sum of monomials computed by all
parse trees of `f`. -/
theorem sum_evalNC_parseTree [CommSemiring F] (f : AlgFormula F ι) :
    ∑ t : ParseTree F ι f, t.evalNC = f.evalNC := by
  induction f using AlgFormula.ind with
  | constOne =>
    rw [Fintype.sum_equiv (ParseTree.equivConstOne (F := F) (ι := ι)) _ (fun _ ↦ 1)
      fun t ↦ by cases t; simp [ParseTree.evalNC, FreeAlgebra.basisFreeMonoid_apply]]
    simp
  | var x =>
    rw [Fintype.sum_equiv (ParseTree.equivVar (F := F) x) _ (fun _ ↦ FreeAlgebra.ι F x)
      fun t ↦ by cases t; simp [ParseTree.evalNC, FreeAlgebra.basisFreeMonoid_apply]]
    simp
  | sum cs ih =>
    rw [Fintype.sum_equiv (ParseTree.equivSum cs) _
      (fun p ↦ cs[p.1].1 • p.2.evalNC)
      (fun t ↦ by cases t; dsimp [ParseTree.equivSum]; exact ParseTree.evalNC_sum _ _)]
    rw [Fintype.sum_sigma]
    have hpull : ∀ i : Fin cs.length,
        (∑ t : ParseTree F ι cs[i].2, cs[i].1 • t.evalNC) =
          cs[i].1 • ∑ t : ParseTree F ι cs[i].2, t.evalNC :=
      fun i ↦ Finset.smul_sum.symm
    simp_rw [hpull]
    have hchild : ∀ i : Fin cs.length, ∑ t : ParseTree F ι cs[i].2, t.evalNC = cs[i].2.evalNC :=
      fun i ↦ ih cs[i] (List.getElem_mem i.isLt)
    simp_rw [hchild, evalNC_sum]
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  | prod cs ih =>
    rw [Fintype.sum_equiv (ParseTree.equivProd cs) _
      (fun ts ↦ (List.ofFn fun i : Fin cs.length ↦ cs[i].1 • (ts i).evalNC).prod)
      (fun t ↦ by cases t; dsimp [ParseTree.equivProd]; exact ParseTree.evalNC_prod _)]
    rw [← list_ofFn_prod_sum cs.length (fun i ↦ ParseTree F ι cs[i].2)
      (fun i t ↦ cs[i].1 • t.evalNC)]
    simp_rw [← Finset.smul_sum]
    have hchild : ∀ i : Fin cs.length, ∑ t : ParseTree F ι cs[i].2, t.evalNC = cs[i].2.evalNC :=
      fun i ↦ ih cs[i] (List.getElem_mem i.isLt)
    simp_rw [hchild, evalNC_prod]
    congr 1
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- The commutative polynomial computed by `f` equals the sum of monomials computed by all parse
trees of `f`. -/
theorem sum_evalComm_parseTree [CommSemiring F] (f : AlgFormula F ι) :
    ∑ t : ParseTree F ι f, t.evalComm = f.evalComm := by
  have h := congrArg (FreeAlgebra.lift F (MvPolynomial.X : ι → MvPolynomial ι F))
    (sum_evalNC_parseTree f)
  simpa only [map_sum, ParseTree.abelianize_evalNC, AlgFormula.abelianize_evalNC] using h

/-- Every well-formed formula admits at least one parse tree. -/
theorem IsWellFormed.nonempty_parseTree [Zero F] {f : AlgFormula F ι} (hf : f.IsWellFormed) :
    Nonempty (ParseTree F ι f) := by
  induction f using AlgFormula.ind with
  | constOne => exact ⟨.constOne⟩
  | var x => exact ⟨.var x⟩
  | sum cs ih =>
    have hne : cs ≠ [] := hf.1
    have hpos : 0 < cs.length := List.length_pos_of_ne_nil hne
    let i0 : Fin cs.length := ⟨0, hpos⟩
    obtain ⟨t⟩ := ih cs[i0] (List.getElem_mem hpos) (hf.child (List.getElem_mem hpos))
    exact ⟨.sum i0 t⟩
  | prod cs ih =>
    have hchoose : ∀ i : Fin cs.length, ParseTree F ι cs[i].2 := fun i ↦
      Classical.choice (ih cs[i] (List.getElem_mem i.isLt) (hf.child (List.getElem_mem i.isLt)))
    exact ⟨.prod hchoose⟩

/-- Every parse tree of a well-formed formula over a domain has non-zero scalar product. -/
theorem IsWellFormed.scalar_ne_zero [CommSemiring F] [NoZeroDivisors F] [Nontrivial F]
    {f : AlgFormula F ι} (hf : f.IsWellFormed) (t : ParseTree F ι f) : t.scalar ≠ 0 := by
  induction f using AlgFormula.ind with
  | constOne => cases t; simp
  | var _ => cases t; simp
  | sum cs ih =>
    cases t with
    | sum i t' =>
      simp only [ParseTree.scalar_sum]
      exact mul_ne_zero (hf.nonzero_weight (List.getElem_mem i.isLt))
        (ih cs[i] (List.getElem_mem i.isLt) (hf.child (List.getElem_mem i.isLt)) t')
  | prod cs ih =>
    cases t with
    | prod ts =>
      simp only [ParseTree.scalar_prod]
      refine List.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h0
      exact mul_ne_zero (hf.nonzero_weight (List.getElem_mem i.isLt))
        (ih cs[i] (List.getElem_mem i.isLt) (hf.child (List.getElem_mem i.isLt)) (ts i)) hi

/-- In a syntactically homogeneous formula, every parse tree produces a word of length equal to
`f.syntacticDegree`. -/
theorem IsSyntacticallyHomogeneous.word_length_eq {f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) (t : ParseTree F ι f) :
    t.word.toList.length = f.syntacticDegree := by
  induction f using AlgFormula.ind with
  | constOne => cases t; simp
  | var _ => cases t; simp
  | sum cs ih =>
    cases t with
    | sum i t' =>
      have hgate := (forallGates_sum_iff _ cs).mp hf
      have hdeg := hgate.1 cs[i] (List.getElem_mem i.isLt)
      have hsub := ih cs[i] (List.getElem_mem i.isLt) (hgate.2 cs[i] (List.getElem_mem i.isLt)) t'
      exact hsub.trans hdeg
  | prod cs ih =>
    cases t with
    | prod ts =>
      have hgate := ((forallGates_prod_iff _ cs).mp hf).2
      simp only [ParseTree.word_prod, syntacticDegree_prod]
      have hlen : ((List.ofFn fun i : Fin cs.length ↦ (ts i).word).prod).toList.length =
          ∑ i : Fin cs.length, (ts i).word.toList.length := by
        suffices h : ∀ (n : ℕ) (w : Fin n → FreeMonoid ι),
            (List.ofFn w).prod.toList.length = ∑ i : Fin n, (w i).toList.length from
          h cs.length fun i ↦ (ts i).word
        intro n w
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.ofFn_succ, List.prod_cons, FreeMonoid.toList_mul, List.length_append,
            Fin.sum_univ_succ, ihn (fun i ↦ w i.succ)]
      rw [hlen]
      have hterm : ∀ i : Fin cs.length, (ts i).word.toList.length = cs[i].2.syntacticDegree :=
        fun i ↦ ih cs[i] (List.getElem_mem i.isLt) (hgate cs[i] (List.getElem_mem i.isLt)) (ts i)
      simp_rw [hterm]
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

/-- In a syntactically homogeneous formula, every parse tree produces a monomial of degree equal to
`f.syntacticDegree`. -/
theorem IsSyntacticallyHomogeneous.monomial_degree_eq {f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) (t : ParseTree F ι f) :
    t.monomial.degree = f.syntacticDegree := by
  rw [ParseTree.monomial, degree_wordToMonomial]
  exact hf.word_length_eq t

end ParseTreeSum

/-! ### Semantic Predicates and Monotonicity Transfer -/

section SemanticPredicates

variable {F ι : Type*}

/-- Every gate of `f` computes a non-zero polynomial in `FreeAlgebra F ι`. -/
@[expose] def NoZeroGateNC [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ g.evalNC ≠ 0

/-- Semantic characterization of `NoZeroGateNC` across all subformulas. -/
theorem noZeroGateNC_iff [CommSemiring F] {f : AlgFormula F ι} :
    f.NoZeroGateNC ↔ ∀ g, Subformula g f → g.evalNC ≠ 0 :=
  forallGates_iff_forall_subformula _ f

/-- `NoZeroGateNC` is inherited by arbitrary subformulas. -/
theorem NoZeroGateNC.subformula [CommSemiring F] {g f : AlgFormula F ι}
    (hf : f.NoZeroGateNC) (hsub : Subformula g f) : g.NoZeroGateNC :=
  noZeroGateNC_iff.mpr fun g' hg' ↦ noZeroGateNC_iff.mp hf g' (hg'.trans hsub)

/-- Every gate of `f` computes a non-zero polynomial in `MvPolynomial ι F`. -/
@[expose] def NoZeroGateComm [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ g.evalComm ≠ 0

/-- Semantic characterization of `NoZeroGateComm` across all subformulas. -/
theorem noZeroGateComm_iff [CommSemiring F] {f : AlgFormula F ι} :
    f.NoZeroGateComm ↔ ∀ g, Subformula g f → g.evalComm ≠ 0 :=
  forallGates_iff_forall_subformula _ f

/-- `NoZeroGateComm` is inherited by arbitrary subformulas. -/
theorem NoZeroGateComm.subformula [CommSemiring F] {g f : AlgFormula F ι}
    (hf : f.NoZeroGateComm) (hsub : Subformula g f) : g.NoZeroGateComm :=
  noZeroGateComm_iff.mpr fun g' hg' ↦ noZeroGateComm_iff.mp hf g' (hg'.trans hsub)

/-- Every gate of `f` computes a homogeneous polynomial in `FreeAlgebra F ι`. -/
@[expose] def IsHomogeneousNC [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ ∃ d : ℕ, g.evalNC.IsHomogeneous d

/-- `IsHomogeneousNC` is inherited by arbitrary subformulas. -/
theorem IsHomogeneousNC.subformula [CommSemiring F] {g f : AlgFormula F ι}
    (hf : f.IsHomogeneousNC) (hsub : Subformula g f) : g.IsHomogeneousNC := by
  rw [IsHomogeneousNC, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- Every gate of `f` computes a homogeneous polynomial in `MvPolynomial ι F`. -/
@[expose] def IsHomogeneousComm [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  f.ForallGates fun g ↦ ∃ d : ℕ, g.evalComm.IsHomogeneous d

/-- `IsHomogeneousComm` is inherited by arbitrary subformulas. -/
theorem IsHomogeneousComm.subformula [CommSemiring F] {g f : AlgFormula F ι}
    (hf : f.IsHomogeneousComm) (hsub : Subformula g f) : g.IsHomogeneousComm := by
  rw [IsHomogeneousComm, forallGates_iff_forall_subformula] at hf ⊢
  exact fun g' hg' ↦ hf g' (hg'.trans hsub)

/-- A formula is non-commutatively monotone if every monomial computed by a parse tree appears with
a non-zero coefficient in `f.evalNC`. -/
@[expose] def IsMonotoneNC [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  ∀ t : ParseTree F ι f, FreeAlgebra.coeff t.word f.evalNC ≠ 0

/-- A formula is commutatively monotone if every monomial computed by a parse tree appears with a
non-zero coefficient in `f.evalComm`. -/
@[expose] def IsMonotoneComm [CommSemiring F] (f : AlgFormula F ι) : Prop :=
  ∀ t : ParseTree F ι f, f.evalComm.coeff t.monomial ≠ 0

/-- If `f` has no zero gate in `MvPolynomial ι F`, then it has no zero gate in `FreeAlgebra F ι`. -/
theorem NoZeroGateComm.noZeroGateNC [CommSemiring F] {f : AlgFormula F ι}
    (hf : f.NoZeroGateComm) : f.NoZeroGateNC := by
  rw [NoZeroGateNC, forallGates_iff_forall_subformula]
  intro g hsub hzero
  have hcomm : g.evalComm = 0 := by
    rw [← abelianize_evalNC, hzero, map_zero]
  exact (forallGates_iff_forall_subformula _ f |>.mp hf g hsub) hcomm

/-- Every syntactically homogeneous formula is semantically homogeneous in `FreeAlgebra F ι`. -/
theorem IsSyntacticallyHomogeneous.isHomogeneousNC [CommSemiring F] {f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) : f.IsHomogeneousNC := by
  rw [IsHomogeneousNC, forallGates_iff_forall_subformula]
  intro g hsub
  exact ⟨g.syntacticDegree, (hf.subformula hsub).evalNC_isHomogeneous⟩

/-- Every syntactically homogeneous formula is semantically homogeneous in `MvPolynomial ι F`. -/
theorem IsSyntacticallyHomogeneous.isHomogeneousComm [CommSemiring F] {f : AlgFormula F ι}
    (hf : f.IsSyntacticallyHomogeneous) : f.IsHomogeneousComm := by
  rw [IsHomogeneousComm, forallGates_iff_forall_subformula]
  intro g hsub
  exact ⟨g.syntacticDegree, (hf.subformula hsub).evalComm_isHomogeneous⟩

/-- Monotonicity in `FreeAlgebra F ι` transfers whenever evaluation is preserved and every parse
tree word of `g` arises from a parse tree of `f`. -/
theorem isMonotoneNC_of_evalNC_eq_of_words_subset [CommSemiring F] {f g : AlgFormula F ι}
    (hf : f.IsMonotoneNC) (heq : g.evalNC = f.evalNC)
    (hwords : ∀ t : ParseTree F ι g, ∃ t' : ParseTree F ι f, t'.word = t.word) :
    g.IsMonotoneNC := by
  intro t
  obtain ⟨t', ht'⟩ := hwords t
  rw [heq, ← ht']
  exact hf t'

/-- Monotonicity in `MvPolynomial ι F` transfers whenever evaluation is preserved and every parse
tree monomial of `g` arises from a parse tree of `f`. -/
theorem isMonotoneComm_of_evalComm_eq_of_monomials_subset [CommSemiring F] {f g : AlgFormula F ι}
    (hf : f.IsMonotoneComm) (heq : g.evalComm = f.evalComm)
    (hmons : ∀ t : ParseTree F ι g, ∃ t' : ParseTree F ι f, t'.monomial = t.monomial) :
    g.IsMonotoneComm := by
  intro t
  obtain ⟨t', ht'⟩ := hmons t
  rw [heq, ← ht']
  exact hf t'

/-- Word-level inclusion of parse trees automatically implies monomial-level inclusion and transfers
`IsMonotoneComm` when `g.evalNC = f.evalNC`. -/
theorem isMonotoneComm_of_evalNC_eq_of_words_subset [CommSemiring F] {f g : AlgFormula F ι}
    (hf : f.IsMonotoneComm) (heq : g.evalNC = f.evalNC)
    (hwords : ∀ t : ParseTree F ι g, ∃ t' : ParseTree F ι f, t'.word = t.word) :
    g.IsMonotoneComm := by
  refine isMonotoneComm_of_evalComm_eq_of_monomials_subset hf ?_ fun t ↦ ?_
  · rw [← abelianize_evalNC, ← abelianize_evalNC, heq]
  · obtain ⟨t', ht'⟩ := hwords t
    exact ⟨t', by simp [ParseTree.monomial, ht']⟩

end SemanticPredicates

end AlgFormula

end PaperLib
