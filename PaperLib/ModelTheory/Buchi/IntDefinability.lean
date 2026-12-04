module

public import PaperLib.ModelTheory.Buchi.IntArithmetic

/-!
# Definable Arithmetic Combinators and Gödel-Code Closure in Integer Büchi Arithmetic

Provides first-order definable arithmetic predicates over `FirstOrder.Language.intBuchi` (`= 1`,
constant multiplication `c * ·`, constant equality `= c`, absolute-value equality `= |·|`, and
absolute-value inequality `|·| ≥ |·|`), together with their explicit pure-`ℕ` Gödel-code
constructors, `Primrec` / `Computable` closure theorems, and concrete evaluation witnesses under
standard Lean axioms.

## Main declarations

- Definable formulas and semantic characterizations in `buchiStructureInt p`:
  `FirstOrder.IntBuchi.isOneFormula`, `intMulFormula`, `intConstEqFormula`, `intAbsEqFormula`,
  `intAbsGeFormula` (`realize_isOneFormula`, `realize_intMulFormula`,
  `realize_intConstEqFormula`, `realize_intAbsEqFormula`, `realize_intAbsGeFormula`).
- Pure-`ℕ` Gödel-code constructors and `Primrec` witnesses: `intZeroCode`, `intVarCode`,
  `intAddCode`, `intVpCode`, `nsmulTermCode`, `intGeCode`, `intLeCode`, `intLtCode`, `intGtCode`,
  `isOneCode`, `intMulCode`, `intConstEqCode`, `intAbsEqCode`, `intAbsGeCode`, `conjCode`,
  `disjCode`, `exsNCode`.
- Exact encoding equations and `Primrec` / `Computable` closure for term and formula combinators:
  `encodeTerm_var_intBuchi`, `encodeTerm_zero_intBuchi`, `encodeTerm_add_intBuchi`,
  `encodeTerm_vpTerm_intBuchi`, `encodeTerm_nsmulTerm`, `encodeBoundedFormula_geFormula`,
  `encodeBoundedFormula_leFormula`, `encodeBoundedFormula_ltFormula`,
  `encodeBoundedFormula_gtFormula`, `encodeBoundedFormula_isOneFormula`,
  `encodeBoundedFormula_intMulFormula`, `encodeBoundedFormula_intConstEqFormula`,
  `encodeBoundedFormula_intAbsEqFormula`, `encodeBoundedFormula_intAbsGeFormula`,
  `encodeBoundedFormula_conjFormula`, `encodeBoundedFormula_disjFormula`,
  `encodeBoundedFormula_exsN`, and `primrec_*` / `computable_*` closure theorems.
- Concrete witnesses: `realize_intConstEqFormula_neg_twelve`, `realize_intAbsGeFormula_witness`,
  `not_realize_isOneFormula_zero`.
-/

public section

namespace FirstOrder.IntBuchi

open FirstOrder.Language Buchi BoundedFormula

/-! ### 1. First-Order Definable Arithmetic Combinators -/

section DefinableHelpers

variable {k : ℕ}

private lemma realize_relabel_castSucc {p : ℕ} (v : Empty → ℤ) (xs : Fin k → ℤ) (y : ℤ)
    (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v (Fin.snoc xs y))
        (t.relabel (Sum.map id Fin.castSucc)) =
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t := by
  let _ := buchiStructureInt p; rw [Term.realize_relabel]; congr 1; ext x; cases x <;> simp

/-- First-order formula expressing `t = 1` as `0 < t ∧ ∀ y, 0 < y → t ≤ y`. -/
def isOneFormula (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula Empty k :=
  ltFormula 0 t ⊓ ∀' ((ltFormula 0 (&(Fin.last k))).imp
    (leFormula (t.relabel (Sum.map id Fin.castSucc)) (&(Fin.last k))))

/-- Definitional unfolding of `isOneFormula`. -/
theorem isOneFormula_def (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    isOneFormula t = ltFormula 0 t ⊓ ∀' ((ltFormula 0 (&(Fin.last k))).imp
      (leFormula (t.relabel (Sum.map id Fin.castSucc)) (&(Fin.last k)))) := by rfl

/-- Realization of `isOneFormula t` in `buchiStructureInt p` is equivalent to `t = 1`. -/
@[simp] theorem realize_isOneFormula (p : ℕ) (v : Empty → ℤ) (xs : Fin k → ℤ)
    (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        (isOneFormula t) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t = 1 := by
  let _ := buchiStructureInt p
  rw [isOneFormula_def, realize_inf, realize_ltFormula_buchiStructureInt, realize_all]
  simp only [realize_imp, realize_ltFormula_buchiStructureInt, realize_leFormula_buchiStructureInt,
    realize_zero, intBuchiZero_buchiStructureInt, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
  exact ⟨fun ⟨_, hall⟩ ↦ by have := hall 1 (by decide); omega,
    fun heq ↦ ⟨by omega, fun y hy ↦ by omega⟩⟩

/-- First-order quantifier-free formula expressing `t₁ = c * t₂` for `c : ℤ`. -/
def intMulFormula (c : ℤ) (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula Empty k :=
  if 0 ≤ c then t₁ =' nsmulTerm c.natAbs t₂ else (t₁ + nsmulTerm c.natAbs t₂) =' 0

/-- Definitional unfolding of `intMulFormula`. -/
theorem intMulFormula_def (c : ℤ) (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intMulFormula c t₁ t₂ =
      if 0 ≤ c then t₁ =' nsmulTerm c.natAbs t₂ else (t₁ + nsmulTerm c.natAbs t₂) =' 0 := by rfl

/-- Realization of `intMulFormula c t₁ t₂` in `buchiStructureInt p` is `t₁ = c * t₂`. -/
@[simp] theorem realize_intMulFormula (p : ℕ) (v : Empty → ℤ) (xs : Fin k → ℤ)
    (c : ℤ) (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        (intMulFormula c t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ =
        c * @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂ := by
  let _ := buchiStructureInt p; rw [intMulFormula_def]
  split_ifs with hc
  · rw [realize_bdEqual, realize_nsmulTerm_buchiStructureInt, Int.natAbs_of_nonneg hc]
  · rw [not_le] at hc
    rw [realize_bdEqual, realize_add, intBuchiAdd_buchiStructureInt, realize_zero,
      intBuchiZero_buchiStructureInt, realize_nsmulTerm_buchiStructureInt,
      Int.ofNat_natAbs_of_nonpos hc.le, neg_mul, ← sub_eq_add_neg, sub_eq_zero]

/-- First-order formula expressing `t = c` for `c : ℤ` via `∃ y, isOneFormula y ∧ t = c * y`. -/
def intConstEqFormula (c : ℤ) (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula Empty k :=
  ∃' (isOneFormula (&(Fin.last k)) ⊓
    intMulFormula c (t.relabel (Sum.map id Fin.castSucc)) (&(Fin.last k)))

/-- Definitional unfolding of `intConstEqFormula`. -/
theorem intConstEqFormula_def (c : ℤ) (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intConstEqFormula c t = ∃' (isOneFormula (&(Fin.last k)) ⊓
      intMulFormula c (t.relabel (Sum.map id Fin.castSucc)) (&(Fin.last k))) := by rfl

/-- Realization of `intConstEqFormula c t` in `buchiStructureInt p` is `t = c`. -/
@[simp] theorem realize_intConstEqFormula (p : ℕ) (v : Empty → ℤ) (xs : Fin k → ℤ)
    (c : ℤ) (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        (intConstEqFormula c t) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t = c := by
  let _ := buchiStructureInt p
  rw [intConstEqFormula_def, realize_ex]
  simp only [realize_inf, realize_isOneFormula, realize_intMulFormula, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_relabel_castSucc]
  exact ⟨fun ⟨y, hy1, hy2⟩ ↦ by rw [hy1, mul_one] at hy2; exact hy2,
    fun h ↦ ⟨1, rfl, by rw [h, mul_one]⟩⟩

/-- First-order quantifier-free formula expressing `t₁ = |t₂|`. -/
def intAbsEqFormula (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula Empty k :=
  (geFormula t₂ 0 ⊓ (t₁ =' t₂)) ⊔ (ltFormula t₂ 0 ⊓ ((t₁ + t₂) =' 0))

/-- Definitional unfolding of `intAbsEqFormula`. -/
theorem intAbsEqFormula_def (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intAbsEqFormula t₁ t₂ =
      (geFormula t₂ 0 ⊓ (t₁ =' t₂)) ⊔ (ltFormula t₂ 0 ⊓ ((t₁ + t₂) =' 0)) := by rfl

/-- Realization of `intAbsEqFormula t₁ t₂` in `buchiStructureInt p` is `t₁ = |t₂|`. -/
@[simp] theorem realize_intAbsEqFormula (p : ℕ) (v : Empty → ℤ) (xs : Fin k → ℤ)
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        (intAbsEqFormula t₁ t₂) v xs ↔
      @Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁ =
        |@Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂| := by
  let _ := buchiStructureInt p; rw [intAbsEqFormula_def, realize_sup]
  simp only [realize_inf, realize_geFormula_buchiStructureInt, realize_ltFormula_buchiStructureInt,
    realize_bdEqual, realize_add, intBuchiAdd_buchiStructureInt, realize_zero,
    intBuchiZero_buchiStructureInt]
  rcases abs_cases (Term.realize (Sum.elim v xs) t₂) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    rw [habs] <;> omega

/-- First-order quantifier-free formula expressing `|t₁| ≥ |t₂|`. -/
def intAbsGeFormula (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.intBuchi.BoundedFormula Empty k :=
  (geFormula t₁ 0 ⊓ geFormula t₁ t₂ ⊓ geFormula (t₁ + t₂) 0) ⊔
    (ltFormula t₁ 0 ⊓ geFormula t₂ t₁ ⊓ leFormula (t₁ + t₂) 0)

/-- Definitional unfolding of `intAbsGeFormula`. -/
theorem intAbsGeFormula_def (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    intAbsGeFormula t₁ t₂ =
      (geFormula t₁ 0 ⊓ geFormula t₁ t₂ ⊓ geFormula (t₁ + t₂) 0) ⊔
        (ltFormula t₁ 0 ⊓ geFormula t₂ t₁ ⊓ leFormula (t₁ + t₂) 0) := by rfl

/-- Realization of `intAbsGeFormula t₁ t₂` in `buchiStructureInt p` is `|t₂| ≤ |t₁|`. -/
@[simp] theorem realize_intAbsGeFormula (p : ℕ) (v : Empty → ℤ) (xs : Fin k → ℤ)
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt p) Empty k
        (intAbsGeFormula t₁ t₂) v xs ↔
      |@Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₂| ≤
        |@Term.realize Language.intBuchi ℤ (buchiStructureInt p) _ (Sum.elim v xs) t₁| := by
  let _ := buchiStructureInt p; rw [intAbsGeFormula_def, realize_sup]
  simp only [realize_inf, realize_geFormula_buchiStructureInt, realize_ltFormula_buchiStructureInt,
    realize_leFormula_buchiStructureInt, realize_add, intBuchiAdd_buchiStructureInt, realize_zero,
    intBuchiZero_buchiStructureInt]
  rcases abs_cases (Term.realize (Sum.elim v xs) t₁) with ⟨ha₁, _⟩ | ⟨ha₁, _⟩ <;>
    rcases abs_cases (Term.realize (Sum.elim v xs) t₂) with ⟨ha₂, _⟩ | ⟨ha₂, _⟩ <;>
    rw [ha₁, ha₂] <;> omega

end DefinableHelpers

/-! ### 2. Pure-`ℕ` Gödel-Code Constructors and Primitive-Recursive Closure -/

section CodeClosure

private lemma encode_int_eq (c : ℤ) :
    Encodable.encode c = match c with | .ofNat n => 2 * n | .negSucc n => 2 * n + 1 := by
  change Equiv.intEquivNat c = _; rcases c with n | n <;> rfl

private lemma primrecPred_int_nonneg : PrimrecPred (fun c : ℤ ↦ 0 ≤ c) := by
  refine (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 0)).of_eq fun c ↦ ?_
  rcases c with n | n <;> simp [encode_int_eq, Int.ofNat_eq_natCast, Int.negSucc_not_nonneg]

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  refine (Primrec.ite primrecPred_int_nonneg
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq fun c ↦ ?_
  rcases c with n | n <;> simp [encode_int_eq, Int.ofNat_eq_natCast, Int.negSucc_not_nonneg]; omega

private lemma primrec_encList2 {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) : Primrec fun x ↦ Encodable.encode [a x, b x] :=
  Primrec.encode.comp (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb (Primrec.const [])))

private lemma primrec_foldrCode {op : ℕ → ℕ → ℕ} (hop : Primrec₂ op) (z : ℕ) :
    Primrec fun cs : List ℕ ↦ cs.foldr op z :=
  Primrec.list_foldr Primrec.id (Primrec.const z)
    (hop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Gödel code of the constant zero term `0` in `Language.intBuchi`. -/
def intZeroCode : ℕ := Language.funcCode 0 0 (Encodable.encode ([] : List ℕ))

/-- Definitional unfolding of `intZeroCode`. -/
theorem intZeroCode_def :
    intZeroCode = Language.funcCode 0 0 (Encodable.encode ([] : List ℕ)) := by rfl

/-- Gödel code of the `i`-th bound variable `&i` in `Language.intBuchi.Term (Empty ⊕ Fin k)`. -/
def intVarCode (i : ℕ) : ℕ := Language.varCode (2 * i + 1)

/-- Definitional unfolding of `intVarCode`. -/
theorem intVarCode_def (i : ℕ) : intVarCode i = Language.varCode (2 * i + 1) := by rfl

/-- Gödel code constructor for integer addition `t₁ + t₂`. -/
def intAddCode (c₁ c₂ : ℕ) : ℕ := Language.funcCode 2 1 (Encodable.encode [c₁, c₂])

/-- Definitional unfolding of `intAddCode`. -/
theorem intAddCode_def (c₁ c₂ : ℕ) :
    intAddCode c₁ c₂ = Language.funcCode 2 1 (Encodable.encode [c₁, c₂]) := by rfl

/-- Gödel code constructor for integer power valuation `vpTerm t`. -/
def intVpCode (c : ℕ) : ℕ := Language.funcCode 1 2 (Encodable.encode [c])

/-- Definitional unfolding of `intVpCode`. -/
theorem intVpCode_def (c : ℕ) :
    intVpCode c = Language.funcCode 1 2 (Encodable.encode [c]) := by rfl

/-- Gödel code constructor for `nsmulTerm n t`. -/
def nsmulTermCode (n c : ℕ) : ℕ := (fun acc ↦ intAddCode acc c)^[n] intZeroCode

/-- Definitional unfolding of `nsmulTermCode`. -/
theorem nsmulTermCode_def (n c : ℕ) :
    nsmulTermCode n c = (fun acc ↦ intAddCode acc c)^[n] intZeroCode := by rfl

/-- Gödel code constructor for `geFormula t₁ t₂`. -/
def intGeCode (c₁ c₂ : ℕ) : ℕ := Language.relCode 2 0 (Encodable.encode [c₁, c₂])

/-- Definitional unfolding of `intGeCode`. -/
theorem intGeCode_def (c₁ c₂ : ℕ) :
    intGeCode c₁ c₂ = Language.relCode 2 0 (Encodable.encode [c₁, c₂]) := by rfl

/-- Gödel code constructor for `leFormula t₁ t₂`. -/
def intLeCode (c₁ c₂ : ℕ) : ℕ := intGeCode c₂ c₁

/-- Definitional unfolding of `intLeCode`. -/
theorem intLeCode_def (c₁ c₂ : ℕ) : intLeCode c₁ c₂ = intGeCode c₂ c₁ := by rfl

/-- Gödel code constructor for `ltFormula t₁ t₂`. -/
def intLtCode (c₁ c₂ : ℕ) : ℕ := Language.negCode (intGeCode c₁ c₂)

/-- Definitional unfolding of `intLtCode`. -/
theorem intLtCode_def (c₁ c₂ : ℕ) : intLtCode c₁ c₂ = Language.negCode (intGeCode c₁ c₂) := by rfl

/-- Gödel code constructor for `gtFormula t₁ t₂`. -/
def intGtCode (c₁ c₂ : ℕ) : ℕ := Language.negCode (intLeCode c₁ c₂)

/-- Definitional unfolding of `intGtCode`. -/
theorem intGtCode_def (c₁ c₂ : ℕ) : intGtCode c₁ c₂ = Language.negCode (intLeCode c₁ c₂) := by rfl

/-- Gödel code constructor for `isOneFormula t` in `k` bound variables. -/
def isOneCode (k c : ℕ) : ℕ :=
  Language.andCode (intLtCode intZeroCode c)
    (Language.allCode (Language.impCode (intLtCode intZeroCode (intVarCode k))
      (intLeCode c (intVarCode k))))

/-- Definitional unfolding of `isOneCode`. -/
theorem isOneCode_def (k c : ℕ) :
    isOneCode k c = Language.andCode (intLtCode intZeroCode c)
      (Language.allCode (Language.impCode (intLtCode intZeroCode (intVarCode k))
        (intLeCode c (intVarCode k)))) := by rfl

/-- Gödel code constructor for `intMulFormula c t₁ t₂`. -/
def intMulCode (c : ℤ) (c₁ c₂ : ℕ) : ℕ :=
  if 0 ≤ c then Language.equalCode c₁ (nsmulTermCode c.natAbs c₂)
  else Language.equalCode (intAddCode c₁ (nsmulTermCode c.natAbs c₂)) intZeroCode

/-- Definitional unfolding of `intMulCode`. -/
theorem intMulCode_def (c : ℤ) (c₁ c₂ : ℕ) :
    intMulCode c c₁ c₂ = if 0 ≤ c then Language.equalCode c₁ (nsmulTermCode c.natAbs c₂)
      else Language.equalCode (intAddCode c₁ (nsmulTermCode c.natAbs c₂)) intZeroCode := by rfl

/-- Gödel code constructor for `intConstEqFormula c t` in `k` bound variables. -/
def intConstEqCode (k : ℕ) (c : ℤ) (c₁ : ℕ) : ℕ :=
  Language.exCode (Language.andCode (isOneCode (k + 1) (intVarCode k))
    (intMulCode c c₁ (intVarCode k)))

/-- Definitional unfolding of `intConstEqCode`. -/
theorem intConstEqCode_def (k : ℕ) (c : ℤ) (c₁ : ℕ) :
    intConstEqCode k c c₁ = Language.exCode (Language.andCode (isOneCode (k + 1) (intVarCode k))
      (intMulCode c c₁ (intVarCode k))) := by rfl

/-- Gödel code constructor for `intAbsEqFormula t₁ t₂`. -/
def intAbsEqCode (c₁ c₂ : ℕ) : ℕ :=
  Language.orCode (Language.andCode (intGeCode c₂ intZeroCode) (Language.equalCode c₁ c₂))
    (Language.andCode (intLtCode c₂ intZeroCode)
      (Language.equalCode (intAddCode c₁ c₂) intZeroCode))

/-- Definitional unfolding of `intAbsEqCode`. -/
theorem intAbsEqCode_def (c₁ c₂ : ℕ) :
    intAbsEqCode c₁ c₂ =
      Language.orCode (Language.andCode (intGeCode c₂ intZeroCode) (Language.equalCode c₁ c₂))
        (Language.andCode (intLtCode c₂ intZeroCode)
          (Language.equalCode (intAddCode c₁ c₂) intZeroCode)) := by rfl

/-- Gödel code constructor for `intAbsGeFormula t₁ t₂`. -/
def intAbsGeCode (c₁ c₂ : ℕ) : ℕ :=
  Language.orCode
    (Language.andCode (Language.andCode (intGeCode c₁ intZeroCode) (intGeCode c₁ c₂))
      (intGeCode (intAddCode c₁ c₂) intZeroCode))
    (Language.andCode (Language.andCode (intLtCode c₁ intZeroCode) (intGeCode c₂ c₁))
      (intLeCode (intAddCode c₁ c₂) intZeroCode))

/-- Definitional unfolding of `intAbsGeCode`. -/
theorem intAbsGeCode_def (c₁ c₂ : ℕ) :
    intAbsGeCode c₁ c₂ =
      Language.orCode
        (Language.andCode (Language.andCode (intGeCode c₁ intZeroCode) (intGeCode c₁ c₂))
          (intGeCode (intAddCode c₁ c₂) intZeroCode))
        (Language.andCode (Language.andCode (intLtCode c₁ intZeroCode) (intGeCode c₂ c₁))
          (intLeCode (intAddCode c₁ c₂) intZeroCode)) := by rfl

/-- Gödel code constructor for `conjFormula`. -/
def conjCode (cs : List ℕ) : ℕ := cs.foldr Language.andCode Language.topCode

/-- Definitional unfolding of `conjCode`. -/
theorem conjCode_def (cs : List ℕ) : conjCode cs = cs.foldr Language.andCode Language.topCode := by
  rfl

/-- Gödel code constructor for `disjFormula`. -/
def disjCode (cs : List ℕ) : ℕ := cs.foldr Language.orCode Language.falsumCode

/-- Definitional unfolding of `disjCode`. -/
theorem disjCode_def (cs : List ℕ) :
    disjCode cs = cs.foldr Language.orCode Language.falsumCode := by rfl

/-- Gödel code constructor for `exsN`. -/
def exsNCode (m c : ℕ) : ℕ := Language.exCode^[m] c

/-- Definitional unfolding of `exsNCode`. -/
theorem exsNCode_def (m c : ℕ) : exsNCode m c = Language.exCode^[m] c := by rfl

/-- `intVarCode` is primitive recursive. -/
theorem primrec_intVarCode : Primrec intVarCode :=
  Language.primrec_varCode.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

/-- `intAddCode` is binary primitive recursive. -/
theorem primrec₂_intAddCode : Primrec₂ intAddCode :=
  (Language.primrec_funcCode.comp (((Primrec.const 2).pair (Primrec.const 1)).pair
    (primrec_encList2 Primrec.fst Primrec.snd))).to₂

/-- `intVpCode` is primitive recursive. -/
theorem primrec_intVpCode : Primrec intVpCode :=
  Language.primrec_funcCode.comp (((Primrec.const 1).pair (Primrec.const 2)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

/-- `nsmulTermCode` is binary primitive recursive. -/
theorem primrec₂_nsmulTermCode : Primrec₂ nsmulTermCode :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const intZeroCode)
    (primrec₂_intAddCode.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

/-- `intGeCode` is binary primitive recursive. -/
theorem primrec₂_intGeCode : Primrec₂ intGeCode :=
  (Language.primrec_relCode.comp (((Primrec.const 2).pair (Primrec.const 0)).pair
    (primrec_encList2 Primrec.fst Primrec.snd))).to₂

/-- `intLeCode` is binary primitive recursive. -/
theorem primrec₂_intLeCode : Primrec₂ intLeCode :=
  (primrec₂_intGeCode.comp Primrec.snd Primrec.fst).to₂

/-- `intLtCode` is binary primitive recursive. -/
theorem primrec₂_intLtCode : Primrec₂ intLtCode :=
  (Language.primrec_negCode.comp (primrec₂_intGeCode.comp Primrec.fst Primrec.snd)).to₂

/-- `intGtCode` is binary primitive recursive. -/
theorem primrec₂_intGtCode : Primrec₂ intGtCode :=
  (Language.primrec_negCode.comp (primrec₂_intLeCode.comp Primrec.fst Primrec.snd)).to₂

/-- `isOneCode` is binary primitive recursive. -/
theorem primrec₂_isOneCode : Primrec₂ isOneCode :=
  (Language.primrec₂_andCode.comp
    (primrec₂_intLtCode.comp (Primrec.const intZeroCode) Primrec.snd)
    (Language.primrec_allCode.comp (Language.primrec₂_impCode.comp
      (primrec₂_intLtCode.comp (Primrec.const intZeroCode) (primrec_intVarCode.comp Primrec.fst))
      (primrec₂_intLeCode.comp Primrec.snd (primrec_intVarCode.comp Primrec.fst))))).to₂

/-- `intMulCode` is primitive recursive in `(c, c₁, c₂)`. -/
theorem primrec_intMulCode : Primrec fun p : (ℤ × ℕ) × ℕ ↦ intMulCode p.1.1 p.1.2 p.2 := by
  have hns : Primrec fun p : (ℤ × ℕ) × ℕ ↦ nsmulTermCode p.1.1.natAbs p.2 :=
    primrec₂_nsmulTermCode.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.ite (primrecPred_int_nonneg.comp (Primrec.fst.comp Primrec.fst))
    (Language.primrec₂_equalCode.comp (Primrec.snd.comp Primrec.fst) hns)
    (Language.primrec₂_equalCode.comp
      (primrec₂_intAddCode.comp (Primrec.snd.comp Primrec.fst) hns) (Primrec.const intZeroCode))

/-- `intConstEqCode` is primitive recursive in `(k, c, c₁)`. -/
theorem primrec_intConstEqCode :
    Primrec fun p : (ℕ × ℤ) × ℕ ↦ intConstEqCode p.1.1 p.1.2 p.2 := by
  have hk := Primrec.fst.comp (Primrec.fst (α := ℕ × ℤ) (β := ℕ))
  have hc := Primrec.snd.comp (Primrec.fst (α := ℕ × ℤ) (β := ℕ))
  have hv := primrec_intVarCode.comp hk
  exact Language.primrec_exCode.comp (Language.primrec₂_andCode.comp
    (primrec₂_isOneCode.comp (Primrec.succ.comp hk) hv)
    (primrec_intMulCode.comp ((hc.pair Primrec.snd).pair hv)))

/-- `intAbsEqCode` is binary primitive recursive. -/
theorem primrec₂_intAbsEqCode : Primrec₂ intAbsEqCode :=
  (Language.primrec₂_orCode.comp
    (Language.primrec₂_andCode.comp
      (primrec₂_intGeCode.comp Primrec.snd (Primrec.const intZeroCode))
      (Language.primrec₂_equalCode.comp Primrec.fst Primrec.snd))
    (Language.primrec₂_andCode.comp
      (primrec₂_intLtCode.comp Primrec.snd (Primrec.const intZeroCode))
      (Language.primrec₂_equalCode.comp (primrec₂_intAddCode.comp Primrec.fst Primrec.snd)
        (Primrec.const intZeroCode)))).to₂

/-- `intAbsGeCode` is binary primitive recursive. -/
theorem primrec₂_intAbsGeCode : Primrec₂ intAbsGeCode := by
  have hl := Language.primrec₂_andCode.comp (Language.primrec₂_andCode.comp
    (primrec₂_intGeCode.comp Primrec.fst (Primrec.const intZeroCode))
    (primrec₂_intGeCode.comp Primrec.fst Primrec.snd))
    (primrec₂_intGeCode.comp (primrec₂_intAddCode.comp Primrec.fst Primrec.snd)
      (Primrec.const intZeroCode))
  have hr := Language.primrec₂_andCode.comp (Language.primrec₂_andCode.comp
    (primrec₂_intLtCode.comp Primrec.fst (Primrec.const intZeroCode))
    (primrec₂_intGeCode.comp Primrec.snd Primrec.fst))
    (primrec₂_intLeCode.comp (primrec₂_intAddCode.comp Primrec.fst Primrec.snd)
      (Primrec.const intZeroCode))
  exact (Language.primrec₂_orCode.comp hl hr).to₂

/-- `conjCode` is primitive recursive. -/
theorem primrec_conjCode : Primrec conjCode :=
  (primrec_foldrCode Language.primrec₂_andCode Language.topCode).of_eq fun _ ↦ rfl

/-- `disjCode` is primitive recursive. -/
theorem primrec_disjCode : Primrec disjCode :=
  (primrec_foldrCode Language.primrec₂_orCode Language.falsumCode).of_eq fun _ ↦ rfl

/-- `exsNCode` is binary primitive recursive. -/
theorem primrec₂_exsNCode : Primrec₂ exsNCode :=
  (Primrec.nat_iterate Primrec.fst Primrec.snd
    (Language.primrec_exCode.comp Primrec.snd).to₂).to₂

/-- Gödel encoding of a bound variable `&(i : Fin k)` in `Language.intBuchi`. -/
theorem encodeTerm_var_intBuchi {k : ℕ} (i : Fin k) :
    Language.encodeTerm (&i : Language.intBuchi.Term (Empty ⊕ Fin k)) =
      intVarCode i.val := by
  rw [Function.comp_apply, Language.encodeTerm_var, intVarCode_def]; rfl

/-- Gödel encoding of `0 : Language.intBuchi.Term α`. -/
@[simp] theorem encodeTerm_zero_intBuchi {α : Type*} [Encodable α] :
    Language.encodeTerm (0 : Language.intBuchi.Term α) = intZeroCode := by
  rw [zero_def, zeroTerm_def, Constants.term, Language.encodeTerm_func,
    Language.encodeFunc_intBuchi_zero]
  simp [intZeroCode_def]

/-- Gödel encoding of `t₁ + t₂` in `Language.intBuchi`. -/
@[simp] theorem encodeTerm_add_intBuchi {α : Type*} [Encodable α]
    (t₁ t₂ : Language.intBuchi.Term α) :
    Language.encodeTerm (t₁ + t₂) =
      intAddCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [add_def, addTerm_def, Functions.apply₂, Language.encodeTerm_func,
    Language.encodeFunc_intBuchi_add]
  simp [intAddCode_def, List.ofFn_succ]

/-- Gödel encoding of `vpTerm t` in `Language.intBuchi`. -/
@[simp] theorem encodeTerm_vpTerm_intBuchi {α : Type*} [Encodable α]
    (t : Language.intBuchi.Term α) :
    Language.encodeTerm (vpTerm t) = intVpCode (Language.encodeTerm t) := by
  rw [vpTerm_def, Functions.apply₁, Language.encodeTerm_func, Language.encodeFunc_intBuchi_vp]
  simp [intVpCode_def, List.ofFn_succ]

/-- Gödel encoding of `nsmulTerm n t`. -/
theorem encodeTerm_nsmulTerm {α : Type*} [Encodable α] (n : ℕ)
    (t : Language.intBuchi.Term α) :
    Language.encodeTerm (nsmulTerm n t) = nsmulTermCode n (Language.encodeTerm t) := by
  induction n with
  | zero => simp [nsmulTermCode_def]
  | succ n ih =>
    rw [nsmulTerm_succ, encodeTerm_add_intBuchi, ih]
    simp only [nsmulTermCode_def, Function.iterate_succ_apply']

/-- Gödel encoding of `geFormula t₁ t₂`. -/
theorem encodeBoundedFormula_geFormula {α : Type*} [Encodable α] {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.encodeBoundedFormula (geFormula t₁ t₂) =
      intGeCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [geFormula_def, Relations.boundedFormula₂, Relations.boundedFormula,
    Language.encodeBoundedFormula_rel, Language.encodeRel_intBuchi_ge]
  simp [intGeCode_def, List.ofFn_succ]

/-- Gödel encoding of `leFormula t₁ t₂`. -/
theorem encodeBoundedFormula_leFormula {α : Type*} [Encodable α] {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.encodeBoundedFormula (leFormula t₁ t₂) =
      intLeCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [leFormula_def, encodeBoundedFormula_geFormula, intLeCode_def]

/-- Gödel encoding of `ltFormula t₁ t₂`. -/
theorem encodeBoundedFormula_ltFormula {α : Type*} [Encodable α] {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.encodeBoundedFormula (ltFormula t₁ t₂) =
      intLtCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [ltFormula_def, Language.encodeBoundedFormula_not, encodeBoundedFormula_geFormula,
    intLtCode_def]

/-- Gödel encoding of `gtFormula t₁ t₂`. -/
theorem encodeBoundedFormula_gtFormula {α : Type*} [Encodable α] {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (α ⊕ Fin k)) :
    Language.encodeBoundedFormula (gtFormula t₁ t₂) =
      intGtCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [gtFormula_def, Language.encodeBoundedFormula_not, encodeBoundedFormula_leFormula,
    intGtCode_def]

/-- Gödel encoding of `isOneFormula t`. -/
theorem encodeBoundedFormula_isOneFormula {k : ℕ}
    (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (isOneFormula t) = isOneCode k (Language.encodeTerm t) := by
  rw [isOneFormula_def, Language.encodeBoundedFormula_inf, encodeBoundedFormula_ltFormula,
    Language.encodeBoundedFormula_all, Language.encodeBoundedFormula_imp,
    encodeBoundedFormula_ltFormula, encodeBoundedFormula_leFormula, encodeTerm_zero_intBuchi,
    encodeTerm_zero_intBuchi, encodeTerm_var_intBuchi (Fin.last k), Fin.val_last,
    show (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.castLE (Nat.le_succ k) from rfl,
    Language.encodeTerm_relabel_castLE (Nat.le_succ k), isOneCode_def]

/-- Gödel encoding of `intMulFormula c t₁ t₂`. -/
theorem encodeBoundedFormula_intMulFormula {k : ℕ}
    (c : ℤ) (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (intMulFormula c t₁ t₂) =
      intMulCode c (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  rw [intMulFormula_def, intMulCode_def]
  split_ifs <;> simp [encodeTerm_nsmulTerm]

/-- Gödel encoding of `intConstEqFormula c t`. -/
theorem encodeBoundedFormula_intConstEqFormula {k : ℕ}
    (c : ℤ) (t : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (intConstEqFormula c t) =
      intConstEqCode k c (Language.encodeTerm t) := by
  rw [intConstEqFormula_def, Language.encodeBoundedFormula_ex, Language.encodeBoundedFormula_inf,
    encodeBoundedFormula_isOneFormula, encodeBoundedFormula_intMulFormula,
    encodeTerm_var_intBuchi (Fin.last k), Fin.val_last,
    show (Fin.castSucc : Fin k → Fin (k + 1)) = Fin.castLE (Nat.le_succ k) from rfl,
    Language.encodeTerm_relabel_castLE (Nat.le_succ k), intConstEqCode_def]

/-- Gödel encoding of `intAbsEqFormula t₁ t₂`. -/
theorem encodeBoundedFormula_intAbsEqFormula {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (intAbsEqFormula t₁ t₂) =
      intAbsEqCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  simp only [intAbsEqFormula_def, intAbsEqCode_def, Language.encodeBoundedFormula_sup,
    Language.encodeBoundedFormula_inf, encodeBoundedFormula_geFormula,
    encodeBoundedFormula_ltFormula, Language.encodeBoundedFormula_bdEqual,
    encodeTerm_zero_intBuchi, encodeTerm_add_intBuchi]

/-- Gödel encoding of `intAbsGeFormula t₁ t₂`. -/
theorem encodeBoundedFormula_intAbsGeFormula {k : ℕ}
    (t₁ t₂ : Language.intBuchi.Term (Empty ⊕ Fin k)) :
    Language.encodeBoundedFormula (intAbsGeFormula t₁ t₂) =
      intAbsGeCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  simp only [intAbsGeFormula_def, intAbsGeCode_def, Language.encodeBoundedFormula_sup,
    Language.encodeBoundedFormula_inf, encodeBoundedFormula_geFormula,
    encodeBoundedFormula_ltFormula, encodeBoundedFormula_leFormula,
    encodeTerm_zero_intBuchi, encodeTerm_add_intBuchi]

/-- Gödel encoding of `conjFormula fs`. -/
theorem encodeBoundedFormula_conjFormula {α : Type*} [Encodable α] {k : ℕ}
    (fs : List (Language.intBuchi.BoundedFormula α k)) :
    Language.encodeBoundedFormula (conjFormula fs) =
      conjCode (fs.map Language.encodeBoundedFormula) := by
  induction fs with
  | nil =>
    rw [conjFormula_nil, List.map_nil, conjCode_def, List.foldr_nil,
      Language.encodeBoundedFormula_top]
  | cons φ fs ih =>
    rw [conjFormula_cons, List.map_cons, conjCode_def, List.foldr_cons,
      Language.encodeBoundedFormula_inf, ih, conjCode_def]

/-- Gödel encoding of `disjFormula fs`. -/
theorem encodeBoundedFormula_disjFormula {α : Type*} [Encodable α] {k : ℕ}
    (fs : List (Language.intBuchi.BoundedFormula α k)) :
    Language.encodeBoundedFormula (disjFormula fs) =
      disjCode (fs.map Language.encodeBoundedFormula) := by
  induction fs with
  | nil =>
    rw [disjFormula_nil, List.map_nil, disjCode_def, List.foldr_nil,
      Language.encodeBoundedFormula_bot]
  | cons φ fs ih =>
    rw [disjFormula_cons, List.map_cons, disjCode_def, List.foldr_cons,
      Language.encodeBoundedFormula_sup, ih, disjCode_def]

/-- Gödel encoding of `exsN m φ`. -/
theorem encodeBoundedFormula_exsN {α : Type*} [Encodable α] :
    ∀ {k m : ℕ} (φ : Language.intBuchi.BoundedFormula α (k + m)),
      Language.encodeBoundedFormula (exsN m φ) =
        exsNCode m (Language.encodeBoundedFormula φ)
  | _, 0, _ => by rw [exsN_zero, exsNCode_def, Function.iterate_zero, id_eq]
  | _, m + 1, φ => by
    rw [exsN_succ, encodeBoundedFormula_exsN φ.ex, Language.encodeBoundedFormula_ex,
      exsNCode_def, exsNCode_def, Function.iterate_succ_apply]

/-- `Primrec` closure for `nsmulTerm` on Gödel codes. -/
theorem primrec_encodeTerm_nsmulTerm {β α : Type*} [Primcodable β] [Encodable α]
    {n : β → ℕ} {t : β → Language.intBuchi.Term α}
    (hn : Primrec n) (ht : Primrec fun b ↦ Language.encodeTerm (t b)) :
    Primrec fun b ↦ Language.encodeTerm (nsmulTerm (n b) (t b)) :=
  (primrec₂_nsmulTermCode.comp hn ht).of_eq fun b ↦ (encodeTerm_nsmulTerm (n b) (t b)).symm

/-- `Computable` closure for `nsmulTerm` on Gödel codes. -/
theorem computable_encodeTerm_nsmulTerm {β α : Type*} [Primcodable β] [Encodable α]
    {n : β → ℕ} {t : β → Language.intBuchi.Term α}
    (hn : Computable n) (ht : Computable fun b ↦ Language.encodeTerm (t b)) :
    Computable fun b ↦ Language.encodeTerm (nsmulTerm (n b) (t b)) :=
  (primrec₂_nsmulTermCode.to_comp.comp hn ht).of_eq fun b ↦ (encodeTerm_nsmulTerm (n b) (t b)).symm

/-- `Primrec` closure for `intMulFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_intMulFormula {β : Type*} [Primcodable β] {k : ℕ}
    {c : β → ℤ} {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (hc : Primrec c) (ht₁ : Primrec fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Primrec fun b ↦ Language.encodeTerm (t₂ b)) :
    Primrec fun b ↦ Language.encodeBoundedFormula (intMulFormula (c b) (t₁ b) (t₂ b)) :=
  (primrec_intMulCode.comp ((hc.pair ht₁).pair ht₂)).of_eq fun b ↦
    (encodeBoundedFormula_intMulFormula (c b) (t₁ b) (t₂ b)).symm

/-- `Computable` closure for `intMulFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_intMulFormula {β : Type*} [Primcodable β] {k : ℕ}
    {c : β → ℤ} {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (hc : Computable c) (ht₁ : Computable fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Computable fun b ↦ Language.encodeTerm (t₂ b)) :
    Computable fun b ↦ Language.encodeBoundedFormula (intMulFormula (c b) (t₁ b) (t₂ b)) :=
  (primrec_intMulCode.to_comp.comp ((hc.pair ht₁).pair ht₂)).of_eq fun b ↦
    (encodeBoundedFormula_intMulFormula (c b) (t₁ b) (t₂ b)).symm

/-- `Primrec` closure for `intConstEqFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_intConstEqFormula {β : Type*} [Primcodable β] {k : ℕ}
    {c : β → ℤ} {t : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (hc : Primrec c) (ht : Primrec fun b ↦ Language.encodeTerm (t b)) :
    Primrec fun b ↦ Language.encodeBoundedFormula (intConstEqFormula (c b) (t b)) :=
  (primrec_intConstEqCode.comp (((Primrec.const k).pair hc).pair ht)).of_eq fun b ↦
    (encodeBoundedFormula_intConstEqFormula (c b) (t b)).symm

/-- `Computable` closure for `intConstEqFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_intConstEqFormula {β : Type*} [Primcodable β] {k : ℕ}
    {c : β → ℤ} {t : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (hc : Computable c) (ht : Computable fun b ↦ Language.encodeTerm (t b)) :
    Computable fun b ↦ Language.encodeBoundedFormula (intConstEqFormula (c b) (t b)) :=
  (primrec_intConstEqCode.to_comp.comp (((Computable.const k).pair hc).pair ht)).of_eq fun b ↦
    (encodeBoundedFormula_intConstEqFormula (c b) (t b)).symm

/-- `Primrec` closure for `intAbsEqFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_intAbsEqFormula {β : Type*} [Primcodable β] {k : ℕ}
    {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (ht₁ : Primrec fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Primrec fun b ↦ Language.encodeTerm (t₂ b)) :
    Primrec fun b ↦ Language.encodeBoundedFormula (intAbsEqFormula (t₁ b) (t₂ b)) :=
  (primrec₂_intAbsEqCode.comp ht₁ ht₂).of_eq fun b ↦
    (encodeBoundedFormula_intAbsEqFormula (t₁ b) (t₂ b)).symm

/-- `Computable` closure for `intAbsEqFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_intAbsEqFormula {β : Type*} [Primcodable β] {k : ℕ}
    {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (ht₁ : Computable fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Computable fun b ↦ Language.encodeTerm (t₂ b)) :
    Computable fun b ↦ Language.encodeBoundedFormula (intAbsEqFormula (t₁ b) (t₂ b)) :=
  (primrec₂_intAbsEqCode.to_comp.comp ht₁ ht₂).of_eq fun b ↦
    (encodeBoundedFormula_intAbsEqFormula (t₁ b) (t₂ b)).symm

/-- `Primrec` closure for `intAbsGeFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_intAbsGeFormula {β : Type*} [Primcodable β] {k : ℕ}
    {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (ht₁ : Primrec fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Primrec fun b ↦ Language.encodeTerm (t₂ b)) :
    Primrec fun b ↦ Language.encodeBoundedFormula (intAbsGeFormula (t₁ b) (t₂ b)) :=
  (primrec₂_intAbsGeCode.comp ht₁ ht₂).of_eq fun b ↦
    (encodeBoundedFormula_intAbsGeFormula (t₁ b) (t₂ b)).symm

/-- `Computable` closure for `intAbsGeFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_intAbsGeFormula {β : Type*} [Primcodable β] {k : ℕ}
    {t₁ t₂ : β → Language.intBuchi.Term (Empty ⊕ Fin k)}
    (ht₁ : Computable fun b ↦ Language.encodeTerm (t₁ b))
    (ht₂ : Computable fun b ↦ Language.encodeTerm (t₂ b)) :
    Computable fun b ↦ Language.encodeBoundedFormula (intAbsGeFormula (t₁ b) (t₂ b)) :=
  (primrec₂_intAbsGeCode.to_comp.comp ht₁ ht₂).of_eq fun b ↦
    (encodeBoundedFormula_intAbsGeFormula (t₁ b) (t₂ b)).symm

/-- `Primrec` closure for `conjFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_conjFormula {β α : Type*} [Primcodable β] [Encodable α]
    {k : ℕ} {fs : β → List (Language.intBuchi.BoundedFormula α k)}
    (hfs : Primrec fun b ↦ (fs b).map Language.encodeBoundedFormula) :
    Primrec fun b ↦ Language.encodeBoundedFormula (conjFormula (fs b)) :=
  (primrec_conjCode.comp hfs).of_eq fun b ↦ (encodeBoundedFormula_conjFormula (fs b)).symm

/-- `Computable` closure for `conjFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_conjFormula {β α : Type*} [Primcodable β] [Encodable α]
    {k : ℕ} {fs : β → List (Language.intBuchi.BoundedFormula α k)}
    (hfs : Computable fun b ↦ (fs b).map Language.encodeBoundedFormula) :
    Computable fun b ↦ Language.encodeBoundedFormula (conjFormula (fs b)) :=
  (primrec_conjCode.to_comp.comp hfs).of_eq fun b ↦ (encodeBoundedFormula_conjFormula (fs b)).symm

/-- `Primrec` closure for `disjFormula` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_disjFormula {β α : Type*} [Primcodable β] [Encodable α]
    {k : ℕ} {fs : β → List (Language.intBuchi.BoundedFormula α k)}
    (hfs : Primrec fun b ↦ (fs b).map Language.encodeBoundedFormula) :
    Primrec fun b ↦ Language.encodeBoundedFormula (disjFormula (fs b)) :=
  (primrec_disjCode.comp hfs).of_eq fun b ↦ (encodeBoundedFormula_disjFormula (fs b)).symm

/-- `Computable` closure for `disjFormula` on Gödel codes. -/
theorem computable_encodeBoundedFormula_disjFormula {β α : Type*} [Primcodable β] [Encodable α]
    {k : ℕ} {fs : β → List (Language.intBuchi.BoundedFormula α k)}
    (hfs : Computable fun b ↦ (fs b).map Language.encodeBoundedFormula) :
    Computable fun b ↦ Language.encodeBoundedFormula (disjFormula (fs b)) :=
  (primrec_disjCode.to_comp.comp hfs).of_eq fun b ↦ (encodeBoundedFormula_disjFormula (fs b)).symm

/-- `Primrec` closure for `exsN` on Gödel codes. -/
theorem primrec_encodeBoundedFormula_exsN {β α : Type*} [Primcodable β] [Encodable α]
    {k m : ℕ} {φ : β → Language.intBuchi.BoundedFormula α (k + m)}
    (hφ : Primrec fun b ↦ Language.encodeBoundedFormula (φ b)) :
    Primrec fun b ↦ Language.encodeBoundedFormula (exsN m (φ b)) :=
  (primrec₂_exsNCode.comp (Primrec.const m) hφ).of_eq fun b ↦
    (encodeBoundedFormula_exsN (φ b)).symm

/-- `Computable` closure for `exsN` on Gödel codes. -/
theorem computable_encodeBoundedFormula_exsN {β α : Type*} [Primcodable β] [Encodable α]
    {k m : ℕ} {φ : β → Language.intBuchi.BoundedFormula α (k + m)}
    (hφ : Computable fun b ↦ Language.encodeBoundedFormula (φ b)) :
    Computable fun b ↦ Language.encodeBoundedFormula (exsN m (φ b)) :=
  (primrec₂_exsNCode.to_comp.comp (Computable.const m) hφ).of_eq fun b ↦
    (encodeBoundedFormula_exsN (φ b)).symm

end CodeClosure

/-! ### 3. Concrete Witnesses -/

/-- Positive witness: `intConstEqFormula 4 (vpTerm &0)` is satisfied at `-12` in `ℤ`. -/
theorem realize_intConstEqFormula_neg_twelve :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt 2) Empty 1
      (intConstEqFormula 4 (vpTerm (&0))) Empty.elim ![-12] := by
  let _ := buchiStructureInt 2
  rw [realize_intConstEqFormula, realize_vpTerm, intBuchiVp_buchiStructureInt]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero]
  rw [Int.powVal_two_neg_twelve]
  decide

/-- Positive witness: `intAbsGeFormula &0 &1` is satisfied at `(-12, 5)` in `ℤ`. -/
theorem realize_intAbsGeFormula_witness :
    @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt 2) Empty 2
      (intAbsGeFormula (&0) (&1)) Empty.elim ![-12, 5] := by
  rw [realize_intAbsGeFormula]; simp

/-- Negative witness: `isOneFormula 0` is false in `buchiStructureInt 2`. -/
theorem not_realize_isOneFormula_zero :
    ¬ @BoundedFormula.Realize Language.intBuchi ℤ (buchiStructureInt 2) Empty 0
      (isOneFormula (0 : Language.intBuchi.Term (Empty ⊕ Fin 0))) Empty.elim Fin.elim0 := by
  let _ := buchiStructureInt 2
  rw [realize_isOneFormula, realize_zero, intBuchiZero_buchiStructureInt]
  decide

end FirstOrder.IntBuchi
