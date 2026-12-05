module

public import PaperLib.ModelTheory.Buchi.TableDFA
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import Mathlib.Tactic.FinCases

/-!
# Büchi–Bruyère Decidability of Base-`p` Büchi Arithmetic

This module registers a `ComputableLanguage` instance on `FirstOrder.Language.buchi`, compiles
terms and bounded formulas directly to executable `TableDFA`s (`termTableDFA`, `formulaTableDFA`)
and via well-founded strong recursion on Gödel codes (`compileBuchiCode`,
`evalBuchiSentenceCode`), and establishes Büchi–Bruyère decidability of base-`p` Büchi
arithmetic `buchiTheory p` (`buchiTheory_isDecidable`) for every integer `p ≥ 2` under standard
Lean axioms, together with general decidability of computable families of Büchi sentences
(`computablePred_realize_of_computable`) and concrete evaluation witnesses.

## Main declarations

- `FirstOrder.Language.instComputableLanguageBuchi`,
  `FirstOrder.Language.encodeFunc_buchi_zero`, `FirstOrder.Language.encodeFunc_buchi_succ`,
  `FirstOrder.Language.encodeFunc_buchi_add`, `FirstOrder.Language.encodeFunc_buchi_vp`:
  computable Gödel encoding of the signature `(0, S, +, V_p)` of `Language.buchi`.
- `FirstOrder.Buchi.termTableDFA`, `FirstOrder.Buchi.valid_termTableDFA`,
  `FirstOrder.Buchi.accepts_termTableDFA`: direct compilation of Büchi terms to valid `TableDFA`s
  recognizing their graphs.
- `FirstOrder.Buchi.formulaTableDFA`, `FirstOrder.Buchi.valid_formulaTableDFA`,
  `FirstOrder.Buchi.accepts_formulaTableDFA`, `FirstOrder.Buchi.acceptsEmpty_formulaTableDFA_iff`:
  direct compilation of Büchi bounded formulas to valid `TableDFA`s and empty-word sentence
  acceptance equivalence.
- `FirstOrder.Buchi.compileBuchiCode`, `FirstOrder.Buchi.computable_compileBuchiCode`,
  `FirstOrder.Buchi.compileBuchiCode_encodeTerm`,
  `FirstOrder.Buchi.compileBuchiCode_encodeBoundedFormula`: computable Gödel-code compiler via
  paired recursion `Nat.pair (k + c) c`.
- `FirstOrder.Buchi.evalBuchiSentenceCode`, `FirstOrder.Buchi.evalBuchiSentenceCode_def`,
  `FirstOrder.Buchi.computable_evalBuchiSentenceCode`,
  `FirstOrder.Buchi.evalBuchiSentenceCode_encodeSentence`,
  `FirstOrder.Buchi.buchiTheory_isDecidable`,
  `FirstOrder.Buchi.computablePred_realize_of_computable`: computable sentence truth evaluator,
  Büchi–Bruyère decidability of `buchiTheory p` (`p ≥ 2`), and concrete witnesses.
-/

public section

/-! ### 1. `ComputableLanguage` Instance for `Language.buchi` -/

namespace FirstOrder.Language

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

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  refine (computablePred_mem_pairList (l.map fun s ↦ (s.1, enc s.1 s.2))).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩
  simp only [List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩,
    fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

@[instance_reducible]
private def buchiOfFiniteLists (L : Language.{0, 0})
    (ef : ∀ n, L.Functions n → ℕ) (hef : ∀ n, Function.Injective (ef n))
    (lf : List (Σ n, L.Functions n)) (hlf : ∀ n (f : L.Functions n), ⟨n, f⟩ ∈ lf)
    (er : ∀ n, L.Relations n → ℕ) (her : ∀ n, Function.Injective (er n))
    (lr : List (Σ n, L.Relations n)) (hlr : ∀ n (r : L.Relations n), ⟨n, r⟩ ∈ lr) :
    ComputableLanguage L where
  encodeFunc {n} := ef n
  encodeFunc_injective {n} := hef n
  encodeRel {n} := er n
  encodeRel_injective {n} := her n
  computablePred_funcRange := computablePred_finiteRange L.Functions ef lf hlf
  computablePred_relRange := computablePred_finiteRange L.Relations er lr hlr

/-- `Language.buchi` is a computable first-order language with function codes
`.zero ↦ 0`, `.succ ↦ 1`, `.add ↦ 2`, `.vp ↦ 3` and no relations. -/
@[no_expose]
instance instComputableLanguageBuchi : ComputableLanguage Language.buchi :=
  buchiOfFiniteLists Language.buchi
    (fun _ f ↦ match f with | .zero => 0 | .succ => 1 | .add => 2 | .vp => 3)
    (fun _ f₁ f₂ h ↦ by cases f₁ <;> cases f₂ <;> first | rfl | cases h)
    [⟨0, .zero⟩, ⟨1, .succ⟩, ⟨2, .add⟩, ⟨1, .vp⟩] (fun _ f ↦ by cases f <;> simp)
    (fun _ ↦ Empty.elim) (fun _ r ↦ r.elim) [] (fun _ r ↦ r.elim)

@[simp] theorem encodeFunc_buchi_zero :
    ComputableLanguage.encodeFunc (L := Language.buchi) buchiFunc.zero = 0 := by rfl

@[simp] theorem encodeFunc_buchi_succ :
    ComputableLanguage.encodeFunc (L := Language.buchi) buchiFunc.succ = 1 := by rfl

@[simp] theorem encodeFunc_buchi_add :
    ComputableLanguage.encodeFunc (L := Language.buchi) buchiFunc.add = 2 := by rfl

@[simp] theorem encodeFunc_buchi_vp :
    ComputableLanguage.encodeFunc (L := Language.buchi) buchiFunc.vp = 3 := by rfl

end FirstOrder.Language

/-! ### 2. Direct Compilation of Büchi Terms and Formulas to `TableDFA` -/

namespace FirstOrder.Buchi

private lemma accepts_toDFA_eq_of_eq {p k : ℕ} (hp : 0 < p) {D₁ D₂ : TableDFA} (heq : D₁ = D₂)
    (h₁ : D₁.Valid p k) (h₂ : D₂.Valid p k) :
    (D₁.toDFA hp h₁).accepts = (D₂.toDFA hp h₂).accepts := by subst heq; rfl

private lemma term_realize_func_zero {α : Type*} (p : ℕ) (v : α → ℕ)
    (ts : Fin 0 → Language.buchi.Term α) :
    @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) α v
      (.func (zeroFunc : Language.buchi.Functions 0) ts) = 0 := by
  rw [@Language.Term.realize_func Language.buchi ℕ (buchiStructureNat p),
    @funMap_zero ℕ (buchiStructureNat p), buchiZero_buchiStructureNat]

/-- Direct structural compilation of a Büchi term over `Empty ⊕ Fin k` to a `TableDFA` over
base `p` and arity `k + 1`. -/
def termTableDFA (p k : ℕ) : Language.buchi.Term (Empty ⊕ Fin k) → TableDFA
  | .var (.inl e) => e.elim
  | .var (.inr i) => TableDFA.eqCoord p k i.val
  | .func .zero _ => TableDFA.zeroLast p k
  | .func .succ ts => TableDFA.unarySucc p k (termTableDFA p k (ts 0))
  | .func .vp ts => TableDFA.unaryVp p k (termTableDFA p k (ts 0))
  | .func .add ts =>
    TableDFA.binaryAdd p k (termTableDFA p k (ts 0)) (termTableDFA p k (ts 1))

@[simp, grind =] theorem termTableDFA_var (p k : ℕ) (i : Fin k) :
    termTableDFA p k (.var (.inr i)) = TableDFA.eqCoord p k i.val := by rfl

@[simp, grind =] theorem termTableDFA_func_zero (p k : ℕ)
    (ts : Fin 0 → Language.buchi.Term (Empty ⊕ Fin k)) :
    termTableDFA p k (.func .zero ts) = TableDFA.zeroLast p k := by rfl

@[simp, grind =] theorem termTableDFA_func_succ (p k : ℕ)
    (ts : Fin 1 → Language.buchi.Term (Empty ⊕ Fin k)) :
    termTableDFA p k (.func .succ ts) = TableDFA.unarySucc p k (termTableDFA p k (ts 0)) := by rfl

@[simp, grind =] theorem termTableDFA_func_vp (p k : ℕ)
    (ts : Fin 1 → Language.buchi.Term (Empty ⊕ Fin k)) :
    termTableDFA p k (.func .vp ts) = TableDFA.unaryVp p k (termTableDFA p k (ts 0)) := by rfl

@[simp, grind =] theorem termTableDFA_func_add (p k : ℕ)
    (ts : Fin 2 → Language.buchi.Term (Empty ⊕ Fin k)) :
    termTableDFA p k (.func .add ts) =
      TableDFA.binaryAdd p k (termTableDFA p k (ts 0)) (termTableDFA p k (ts 1)) := by rfl

/-- Every `termTableDFA p k t` (`0 < p`) is valid over base `p` and arity `k + 1`. -/
theorem valid_termTableDFA {p : ℕ} (hp : 0 < p) (k : ℕ)
    (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    (termTableDFA p k t).Valid p (k + 1) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [termTableDFA_var]; exact TableDFA.valid_eqCoord p k i.val
  | func f ts ih =>
    cases f with
    | zero => rw [termTableDFA_func_zero]; exact TableDFA.valid_zeroLast p k
    | succ => rw [termTableDFA_func_succ]; exact TableDFA.valid_unarySucc hp (ih 0)
    | vp => rw [termTableDFA_func_vp]; exact TableDFA.valid_unaryVp hp (ih 0)
    | add => rw [termTableDFA_func_add]; exact TableDFA.valid_binaryAdd hp (ih 0) (ih 1)

/-- For `2 ≤ p`, `termTableDFA p k t` accepts `Nat.buchiLanguage p` of the realization graph of
`t` in `buchiStructureNat p`. -/
theorem accepts_termTableDFA {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (t : Language.buchi.Term (Empty ⊕ Fin k)) {h : (termTableDFA p k t).Valid p (k + 1)} :
    ((termTableDFA p k t).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
        @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (Fin.init v)) t = v (Fin.last k)} := by
  have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [accepts_toDFA_eq_of_eq hp0 (termTableDFA_var p k i) h
          (TableDFA.valid_eqCoord p k i.val),
        TableDFA.accepts_eqCoord hp i.isLt]
      rfl
  | func f ts ih =>
    cases f with
    | zero =>
      rw [accepts_toDFA_eq_of_eq hp0 (termTableDFA_func_zero p k ts) h
          (TableDFA.valid_zeroLast p k),
        TableDFA.accepts_zeroLast hp]
      congr 1; ext v; simp [term_realize_func_zero, eq_comm]
    | succ =>
      have h0 := valid_termTableDFA hp0 k (ts 0)
      rw [accepts_toDFA_eq_of_eq hp0 (termTableDFA_func_succ p k ts) h
          (TableDFA.valid_unarySucc hp0 h0),
        TableDFA.accepts_unarySucc_buchiLanguage hp h0
          (fun x ↦ @Language.Term.realize Language.buchi ℕ (buchiStructureNat p)
            (Empty ⊕ Fin k) (Sum.elim Empty.elim x) (ts 0)) (ih 0)
          (hU := TableDFA.valid_unarySucc hp0 h0)]
      congr 1
    | vp =>
      have h0 := valid_termTableDFA hp0 k (ts 0)
      rw [accepts_toDFA_eq_of_eq hp0 (termTableDFA_func_vp p k ts) h
          (TableDFA.valid_unaryVp hp0 h0),
        TableDFA.accepts_unaryVp_buchiLanguage hp h0
          (fun x ↦ @Language.Term.realize Language.buchi ℕ (buchiStructureNat p)
            (Empty ⊕ Fin k) (Sum.elim Empty.elim x) (ts 0)) (ih 0)
          (hU := TableDFA.valid_unaryVp hp0 h0)]
      congr 1
    | add =>
      have h0 := valid_termTableDFA hp0 k (ts 0)
      have h1 := valid_termTableDFA hp0 k (ts 1)
      rw [accepts_toDFA_eq_of_eq hp0 (termTableDFA_func_add p k ts) h
          (TableDFA.valid_binaryAdd hp0 h0 h1),
        TableDFA.accepts_binaryAdd_buchiLanguage hp h0 h1
          (fun x ↦ @Language.Term.realize Language.buchi ℕ (buchiStructureNat p)
            (Empty ⊕ Fin k) (Sum.elim Empty.elim x) (ts 0))
          (fun x ↦ @Language.Term.realize Language.buchi ℕ (buchiStructureNat p)
            (Empty ⊕ Fin k) (Sum.elim Empty.elim x) (ts 1))
          (ih 0) (ih 1) (hB := TableDFA.valid_binaryAdd hp0 h0 h1)]
      congr 1

/-- Direct structural compilation of a bounded Büchi formula
`φ : Language.buchi.BoundedFormula Empty k` to a `TableDFA` over base `p` and arity `k`. -/
def formulaTableDFA (p : ℕ) : ∀ {k : ℕ}, Language.buchi.BoundedFormula Empty k → TableDFA
  | k, .falsum => TableDFA.falsum p k
  | k, .equal t₁ t₂ =>
    TableDFA.projectLast p k
      (TableDFA.prodInter p (k + 1) (termTableDFA p k t₁) (termTableDFA p k t₂))
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ => TableDFA.impProd p k (formulaTableDFA p φ) (formulaTableDFA p ψ)
  | k, .all φ => (TableDFA.projectLast p k (formulaTableDFA p φ).compl).compl

@[simp, grind =] theorem formulaTableDFA_falsum (p k : ℕ) :
    formulaTableDFA p (.falsum : Language.buchi.BoundedFormula Empty k) =
      TableDFA.falsum p k := by rfl

@[simp, grind =] theorem formulaTableDFA_equal (p k : ℕ)
    (t₁ t₂ : Language.buchi.Term (Empty ⊕ Fin k)) :
    formulaTableDFA p (t₁ =' t₂) =
      TableDFA.projectLast p k
        (TableDFA.prodInter p (k + 1) (termTableDFA p k t₁) (termTableDFA p k t₂)) := by rfl

@[simp, grind =] theorem formulaTableDFA_imp (p k : ℕ)
    (φ ψ : Language.buchi.BoundedFormula Empty k) :
    formulaTableDFA p (φ.imp ψ) =
      TableDFA.impProd p k (formulaTableDFA p φ) (formulaTableDFA p ψ) := by rfl

@[simp, grind =] theorem formulaTableDFA_all (p k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty (k + 1)) :
    formulaTableDFA p φ.all =
      (TableDFA.projectLast p k (formulaTableDFA p φ).compl).compl := by rfl

/-- Every `formulaTableDFA p φ` (`0 < p`) is valid over base `p` and arity `k`. -/
theorem valid_formulaTableDFA {p : ℕ} (hp : 0 < p) {k : ℕ}
    (φ : Language.buchi.BoundedFormula Empty k) :
    (formulaTableDFA p φ).Valid p k := by
  induction φ with
  | falsum => rw [formulaTableDFA_falsum]; exact TableDFA.valid_falsum p _
  | @equal k' t₁ t₂ =>
    rw [show Language.BoundedFormula.equal t₁ t₂ = t₁ =' t₂ from rfl, formulaTableDFA_equal]
    exact TableDFA.valid_projectLast
      (TableDFA.valid_prodInter (valid_termTableDFA hp k' t₁) (valid_termTableDFA hp k' t₂))
  | rel r _ => exact (IsEmpty.false r).elim
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    rw [formulaTableDFA_imp]; exact TableDFA.valid_impProd ih₁ ih₂
  | @all k' φ ih =>
    rw [formulaTableDFA_all]
    exact TableDFA.valid_compl (TableDFA.valid_projectLast (TableDFA.valid_compl ih))

/-- For `2 ≤ p`, `formulaTableDFA p φ` accepts `Nat.buchiLanguage p` of the set of tuples
satisfying `φ` in `buchiStructureNat p`. -/
theorem accepts_formulaTableDFA {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (φ : Language.buchi.BoundedFormula Empty k) {h : (formulaTableDFA p φ).Valid p k} :
    ((formulaTableDFA p φ).toDFA (lt_of_lt_of_le (by decide) hp) h).accepts =
      Nat.buchiLanguage p {v : Fin k → ℕ |
        @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
          Empty k φ Empty.elim v} := by
  induction φ with
  | falsum =>
    rw [accepts_toDFA_eq_of_eq _ (formulaTableDFA_falsum p _) h (TableDFA.valid_falsum p _),
      TableDFA.accepts_falsum _]
    ext w; simp [Language.BoundedFormula.Realize]
  | @equal k' t₁ t₂ =>
    have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
    have h₁ := valid_termTableDFA hp0 k' t₁
    have h₂ := valid_termTableDFA hp0 k' t₂
    have hP := TableDFA.valid_prodInter h₁ h₂
    have hprod : ((TableDFA.prodInter p (k' + 1) (termTableDFA p k' t₁)
        (termTableDFA p k' t₂)).toDFA (lt_of_lt_of_le (by decide) hp) hP).accepts =
        Nat.buchiLanguage p ({v : Fin (k' + 1) → ℕ |
          @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k')
            (Sum.elim Empty.elim (Fin.init v)) t₁ = v (Fin.last k')} ∩
          {v : Fin (k' + 1) → ℕ |
            @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k')
              (Sum.elim Empty.elim (Fin.init v)) t₂ = v (Fin.last k')}) := by
      rw [TableDFA.accepts_prodInter _ h₁ h₂, accepts_termTableDFA hp k' t₁,
        accepts_termTableDFA hp k' t₂, Nat.buchiLanguage_inter]
    have heq : formulaTableDFA p (Language.BoundedFormula.equal t₁ t₂) =
        TableDFA.projectLast p k'
          (TableDFA.prodInter p (k' + 1) (termTableDFA p k' t₁) (termTableDFA p k' t₂)) :=
      formulaTableDFA_equal p k' t₁ t₂
    rw [accepts_toDFA_eq_of_eq _ heq h (TableDFA.valid_projectLast hP),
      TableDFA.accepts_projectLast_buchiLanguage hp hP _ hprod]
    congr 1; ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    change (∃ y, _) ↔ @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
      Empty k' (t₁ =' t₂) Empty.elim v
    rw [@Language.BoundedFormula.realize_bdEqual Language.buchi ℕ (buchiStructureNat p)]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm, fun heq ↦ ⟨_, rfl, heq.symm⟩⟩
  | rel r _ => exact (IsEmpty.false r).elim
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
    have h₁ := valid_formulaTableDFA hp0 φ₁
    have h₂ := valid_formulaTableDFA hp0 φ₂
    rw [accepts_toDFA_eq_of_eq _ (formulaTableDFA_imp p k' φ₁ φ₂) h
        (TableDFA.valid_impProd h₁ h₂),
      TableDFA.accepts_impProd _ h₁ h₂, ih₁, ih₂]
    ext w
    change (w ∈ Nat.buchiLanguage p _ → w ∈ Nat.buchiLanguage p _) ↔ _
    simp [Language.BoundedFormula.realize_imp]
  | @all k' φ ih =>
    have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
    have hφ := valid_formulaTableDFA hp0 φ
    have hφc := TableDFA.valid_compl hφ
    have hP := TableDFA.valid_projectLast hφc
    have hcomp : ((formulaTableDFA p φ).compl.toDFA
        (lt_of_lt_of_le (by decide) hp) hφc).accepts =
        Nat.buchiLanguage p {v : Fin (k' + 1) → ℕ |
          ¬ @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
            Empty (k' + 1) φ Empty.elim v} := by
      rw [TableDFA.accepts_compl _ hφ, ih]; rfl
    rw [accepts_toDFA_eq_of_eq _ (formulaTableDFA_all p k' φ) h (TableDFA.valid_compl hP),
      TableDFA.accepts_compl _ hP, TableDFA.accepts_projectLast_buchiLanguage hp hφc _ hcomp,
      Nat.buchiLanguage_compl]
    congr 1; ext v; simp [Language.BoundedFormula.realize_all]

/-- For a sentence `σ : Language.buchi.Sentence` and `2 ≤ p`, `(formulaTableDFA p σ).acceptsEmpty`
is `true` if and only if `σ` holds in `buchiStructureNat p`. -/
theorem acceptsEmpty_formulaTableDFA_iff {p : ℕ} (hp : 2 ≤ p) (σ : Language.buchi.Sentence) :
    (formulaTableDFA p σ).acceptsEmpty = true ↔
      @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) σ := by
  have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
  have hvalid := valid_formulaTableDFA hp0 σ
  rw [TableDFA.acceptsEmpty_eq_true_iff hp0 hvalid, accepts_formulaTableDFA hp σ,
    Nat.mem_buchiLanguage_iff]
  simp only [Set.mem_ofPred_eq]
  dsimp only [Language.Sentence.Realize, Language.Formula.Realize]
  exact (congr_arg₂
    (@Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 0 σ)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)).to_iff

/-! ### 3. Computable Gödel-Code Compilation and Decidability of `buchiTheory p` -/

private lemma add_le_pair (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h

private lemma succ_lt_allCode (c : ℕ) : c + 1 < Language.allCode c := by
  have h := add_le_pair 4 c; rw [Language.allCode_def]; omega

private lemma pair_lt_pair_of_lt {m' c' m c : ℕ} (hm : m' < m) (hc' : c' ≤ m') (hc : c ≤ m) :
    Nat.pair m' c' < Nat.pair m c := by
  have h1 : ¬ m' < c' := by omega
  have h2 : ¬ m < c := by omega
  simp only [Nat.pair, h1, h2, ↓reduceIte]
  nlinarith

private lemma computable_nat_strong_rec {σ : Type*} [Primcodable σ] (f : ℕ → σ)
    {step : List σ → Option σ} (hstep : Computable step)
    (H : ∀ c, step ((List.range c).map f) = some (f c)) : Computable f :=
  (Computable.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ f c) (hstep.comp Computable.snd).to₂
    fun _ c ↦ H c).comp (Computable.const PUnit.unit) Computable.id

private lemma list_getElem?_range_map {α : Type*} (f : ℕ → α) (c x : ℕ) :
    ((List.range c).map f)[x]? = if x < c then some (f x) else none := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega)]

private lemma computable_option_map₂ {α β γ δ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {f : α → Option β} {g : α → Option γ} (h : α → β → γ → δ)
    (hf : Computable f) (hg : Computable g)
    (hh : Computable fun x : (α × β) × γ ↦ h x.1.1 x.1.2 x.2) :
    Computable fun a ↦ (f a).bind fun b ↦ (g a).map fun c ↦ h a b c :=
  Computable.option_bind hf (Computable.option_map (hg.comp Computable.fst) hh.to₂).to₂

private lemma computable_ite_eq {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} (hf : Computable f) (m : ℕ) {t e : α → σ}
    (ht : Computable t) (he : Computable e) :
    Computable fun a ↦ if f a = m then t a else e a :=
  (Computable.cond (Primrec.eq.decide.to_comp.comp hf (Computable.const m)) ht he).of_eq
    fun a ↦ by simp only [Bool.cond_decide]

private lemma computable_ite_le {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f g : α → ℕ} (hf : Computable f) (hg : Computable g) {t e : α → σ}
    (ht : Computable t) (he : Computable e) :
    Computable fun a ↦ if f a ≤ g a then t a else e a :=
  (Computable.cond (Primrec.nat_le.decide.to_comp.comp hf hg) ht he).of_eq
    fun a ↦ by simp only [Bool.cond_decide]

private lemma computable_ite_and {α σ : Type*} [Primcodable α] [Primcodable σ]
    (p₁ p₂ : α → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (h₁ : Computable fun a ↦ decide (p₁ a)) (h₂ : Computable fun a ↦ decide (p₂ a))
    {t e : α → σ} (ht : Computable t) (he : Computable e) :
    Computable fun a ↦ if p₁ a ∧ p₂ a then t a else e a :=
  (Computable.cond (Primrec.and.to_comp.comp h₁ h₂) ht he).of_eq fun a ↦ by
    simp only [← Bool.decide_and, Bool.cond_decide]

private lemma computable_ite_eq₃ {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f₁ f₂ f₃ : α → ℕ} (hf₁ : Computable f₁) (m₁ : ℕ)
    (hf₂ : Computable f₂) (m₂ : ℕ) (hf₃ : Computable f₃) (m₃ : ℕ)
    {t e : α → σ} (ht : Computable t) (he : Computable e) :
    Computable fun a ↦ if f₁ a = m₁ ∧ f₂ a = m₂ ∧ f₃ a = m₃ then t a else e a :=
  (Computable.cond
    (Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp hf₁ (Computable.const m₁))
      (Primrec.and.to_comp.comp
        (Primrec.eq.decide.to_comp.comp hf₂ (Computable.const m₂))
        (Primrec.eq.decide.to_comp.comp hf₃ (Computable.const m₃))))
    ht he).of_eq fun a ↦ by simp only [← Bool.decide_and, Bool.cond_decide]

private lemma computable_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

/-- Computable simultaneous Gödel-code compiler `(tVal, fVal)` parameterized by
`n = Nat.pair (k + c) c` (`m := n.unpair.1`, `c := n.unpair.2`, `k := m - c`). -/
def compileBuchiCode (p n : ℕ) : Option TableDFA × Option TableDFA :=
  let m := n.unpair.1
  let c := n.unpair.2
  if c ≤ m then
    let k := m - c
    let tag := c.unpair.1
    let body := c.unpair.2
    let tVal : Option TableDFA :=
      if tag = 0 then
        if body % 2 = 1 ∧ body / 2 < k then some (TableDFA.eqCoord p k (body / 2)) else none
      else if tag = 1 then
        let arity := body.unpair.1
        let fcode := body.unpair.2.unpair.1
        let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
        if arity = 0 ∧ fcode = 0 ∧ args.length = 0 then
          some (TableDFA.zeroLast p k)
        else if arity = 1 ∧ fcode = 1 ∧ args.length = 1 then
          let c₀ := args.getD 0 0
          let idx := Nat.pair (k + c₀) c₀
          (if _ : idx < n then (compileBuchiCode p idx).1 else none).map (TableDFA.unarySucc p k)
        else if arity = 1 ∧ fcode = 3 ∧ args.length = 1 then
          let c₀ := args.getD 0 0
          let idx := Nat.pair (k + c₀) c₀
          (if _ : idx < n then (compileBuchiCode p idx).1 else none).map (TableDFA.unaryVp p k)
        else if arity = 2 ∧ fcode = 2 ∧ args.length = 2 then
          let c₀ := args.getD 0 0
          let c₁ := args.getD 1 0
          let idx₀ := Nat.pair (k + c₀) c₀
          let idx₁ := Nat.pair (k + c₁) c₁
          (if _ : idx₀ < n then (compileBuchiCode p idx₀).1 else none).bind fun D₀ ↦
            (if _ : idx₁ < n then (compileBuchiCode p idx₁).1 else none).map fun D₁ ↦
              TableDFA.binaryAdd p k D₀ D₁
        else none
      else none
    let fVal : Option TableDFA :=
      if tag = 0 then
        if body = 0 then some (TableDFA.falsum p k) else none
      else if tag = 1 then
        let c₁ := body.unpair.1
        let c₂ := body.unpair.2
        let idx₁ := Nat.pair (k + c₁) c₁
        let idx₂ := Nat.pair (k + c₂) c₂
        (if _ : idx₁ < n then (compileBuchiCode p idx₁).1 else none).bind fun D₁ ↦
          (if _ : idx₂ < n then (compileBuchiCode p idx₂).1 else none).map fun D₂ ↦
            TableDFA.projectLast p k (TableDFA.prodInter p (k + 1) D₁ D₂)
      else if tag = 3 then
        let c₁ := body.unpair.1
        let c₂ := body.unpair.2
        let idx₁ := Nat.pair (k + c₁) c₁
        let idx₂ := Nat.pair (k + c₂) c₂
        (if _ : idx₁ < n then (compileBuchiCode p idx₁).2 else none).bind fun D₁ ↦
          (if _ : idx₂ < n then (compileBuchiCode p idx₂).2 else none).map fun D₂ ↦
            TableDFA.impProd p k D₁ D₂
      else if tag = 4 then
        let idx := Nat.pair (k + 1 + body) body
        (if _ : idx < n then (compileBuchiCode p idx).2 else none).map fun D ↦
          (TableDFA.projectLast p k D.compl).compl
      else none
    (tVal, fVal)
  else (none, none)
termination_by n

private def compileStepLookupFst (hist : List (Option TableDFA × Option TableDFA)) (k c : ℕ) :
    Option TableDFA :=
  (hist[Nat.pair (k + c) c]?).bind Prod.fst

private def compileStepLookupSnd (hist : List (Option TableDFA × Option TableDFA)) (k c : ℕ) :
    Option TableDFA :=
  (hist[Nat.pair (k + c) c]?).bind Prod.snd

private lemma primrec_compileStepLookupFst :
    Primrec fun x : (List (Option TableDFA × Option TableDFA) × ℕ) × ℕ ↦
      compileStepLookupFst x.1.1 x.1.2 x.2 :=
  Primrec.option_bind
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd))
    (Primrec.fst.comp Primrec.snd).to₂

private lemma primrec_compileStepLookupSnd :
    Primrec fun x : (List (Option TableDFA × Option TableDFA) × ℕ) × ℕ ↦
      compileStepLookupSnd x.1.1 x.1.2 x.2 :=
  Primrec.option_bind
    (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd))
    (Primrec.snd.comp Primrec.snd).to₂

private def compileTermApp (p : ℕ)
    (x : (List (Option TableDFA × Option TableDFA) × ℕ) × ℕ) : Option TableDFA :=
  let hist := x.1.1
  let k := x.1.2
  let body := x.2
  let arity := body.unpair.1
  let fcode := body.unpair.2.unpair.1
  let args := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
  if arity = 0 ∧ fcode = 0 ∧ args.length = 0 then
    some (TableDFA.zeroLast p k)
  else if arity = 1 ∧ fcode = 1 ∧ args.length = 1 then
    (compileStepLookupFst hist k (args.getD 0 0)).map (TableDFA.unarySucc p k)
  else if arity = 1 ∧ fcode = 3 ∧ args.length = 1 then
    (compileStepLookupFst hist k (args.getD 0 0)).map (TableDFA.unaryVp p k)
  else if arity = 2 ∧ fcode = 2 ∧ args.length = 2 then
    (compileStepLookupFst hist k (args.getD 0 0)).bind fun D₀ ↦
      (compileStepLookupFst hist k (args.getD 1 0)).map fun D₁ ↦
        TableDFA.binaryAdd p k D₀ D₁
  else none

private lemma computable_compileTermApp (p : ℕ) : Computable (compileTermApp p) := by
  let S := Option TableDFA × Option TableDFA
  have hk : Computable fun x : (List S × ℕ) × ℕ ↦ x.1.2 := Computable.snd.comp Computable.fst
  have hbody : Computable fun x : (List S × ℕ) × ℕ ↦ x.2 := Computable.snd
  have harity := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hfcode := Computable.fst.comp (Computable.unpair.comp hb2)
  have hargs :=
    (Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp (Computable.unpair.comp hb2))
  have hargsLen := Computable.list_length.comp hargs
  have hc0 := (Primrec.list_getD (0 : ℕ)).to_comp.comp hargs (Computable.const 0)
  have hc1 := (Primrec.list_getD (0 : ℕ)).to_comp.comp hargs (Computable.const 1)
  have hlook0 := primrec_compileStepLookupFst.to_comp.comp (Computable.fst.pair hc0)
  have hlook1 := primrec_compileStepLookupFst.to_comp.comp (Computable.fst.pair hc1)
  have hzero := Computable.option_some.comp
    (TableDFA.primrec_zeroLast.to_comp.comp (Computable.const p) hk)
  have hsucc := Computable.option_map hlook0
    (TableDFA.primrec_unarySucc.to_comp.comp
      (((Computable.const p).pair (hk.comp Computable.fst)).pair Computable.snd)).to₂
  have hvp := Computable.option_map hlook0
    (TableDFA.primrec_unaryVp.to_comp.comp
      (((Computable.const p).pair (hk.comp Computable.fst)).pair Computable.snd)).to₂
  have hadd := computable_option_map₂ (fun x D₀ D₁ ↦ TableDFA.binaryAdd p x.1.2 D₀ D₁)
    hlook0 hlook1
    (TableDFA.primrec_binaryAdd.to_comp.comp
      (((Computable.const p).pair (hk.comp (Computable.fst.comp Computable.fst))).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))
  have h3 := computable_ite_eq₃ harity 2 hfcode 2 hargsLen 2 hadd (Computable.const none)
  have h2 := computable_ite_eq₃ harity 1 hfcode 3 hargsLen 1 hvp h3
  have h1 := computable_ite_eq₃ harity 1 hfcode 1 hargsLen 1 hsucc h2
  exact computable_ite_eq₃ harity 0 hfcode 0 hargsLen 0 hzero h1

private def compileTermStep (p : ℕ) (hist : List (Option TableDFA × Option TableDFA)) :
    Option TableDFA :=
  let m := hist.length.unpair.1
  let c := hist.length.unpair.2
  if c ≤ m then
    let k := m - c
    let tag := c.unpair.1
    let body := c.unpair.2
    if tag = 0 then
      if body % 2 = 1 ∧ body / 2 < k then some (TableDFA.eqCoord p k (body / 2)) else none
    else if tag = 1 then compileTermApp p ((hist, k), body)
    else none
  else none

private lemma computable_compileTermStep (p : ℕ) : Computable (compileTermStep p) := by
  let S := Option TableDFA × Option TableDFA
  have hn : Computable fun hist : List S ↦ hist.length := Computable.list_length
  have hm := Computable.fst.comp (Computable.unpair.comp hn)
  have hc := Computable.snd.comp (Computable.unpair.comp hn)
  have hk := Primrec.nat_sub.to_comp.comp hm hc
  have htag := Computable.fst.comp (Computable.unpair.comp hc)
  have hbody := Computable.snd.comp (Computable.unpair.comp hc)
  have heqCoord := Computable.option_some.comp
    (TableDFA.primrec_eqCoord.to_comp.comp (((Computable.const p).pair hk).pair
      (Primrec.nat_div.to_comp.comp hbody (Computable.const 2))))
  have hvar := computable_ite_and
    (fun hist : List S ↦ hist.length.unpair.2.unpair.2 % 2 = 1)
    (fun hist : List S ↦ hist.length.unpair.2.unpair.2 / 2 <
      hist.length.unpair.1 - hist.length.unpair.2)
    (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp hbody (Computable.const 2)) (Computable.const 1))
    (Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_div.to_comp.comp hbody (Computable.const 2)) hk)
    heqCoord (Computable.const none)
  have happ := (computable_compileTermApp p).comp ((Computable.id.pair hk).pair hbody)
  have htag1 := computable_ite_eq htag 1 happ (Computable.const none)
  have htag0 := computable_ite_eq htag 0 hvar htag1
  exact computable_ite_le hc hm htag0 (Computable.const none)

private def compileFormulaBody (p : ℕ)
    (x : ((List (Option TableDFA × Option TableDFA) × ℕ) × ℕ) × ℕ) : Option TableDFA :=
  let hist := x.1.1.1
  let k := x.1.1.2
  let tag := x.1.2
  let body := x.2
  if tag = 0 then
    if body = 0 then some (TableDFA.falsum p k) else none
  else if tag = 1 then
    (compileStepLookupFst hist k body.unpair.1).bind fun D₁ ↦
      (compileStepLookupFst hist k body.unpair.2).map fun D₂ ↦
        TableDFA.projectLast p k (TableDFA.prodInter p (k + 1) D₁ D₂)
  else if tag = 3 then
    (compileStepLookupSnd hist k body.unpair.1).bind fun D₁ ↦
      (compileStepLookupSnd hist k body.unpair.2).map fun D₂ ↦
        TableDFA.impProd p k D₁ D₂
  else if tag = 4 then
    (compileStepLookupSnd hist (k + 1) body).map fun D ↦
      (TableDFA.projectLast p k D.compl).compl
  else none

private lemma computable_compileFormulaBody (p : ℕ) : Computable (compileFormulaBody p) := by
  let S := Option TableDFA × Option TableDFA
  have hpair : Computable fun x : ((List S × ℕ) × ℕ) × ℕ ↦ x.1.1 :=
    Computable.fst.comp Computable.fst
  have hk := Computable.snd.comp hpair
  have htag : Computable fun x : ((List S × ℕ) × ℕ) × ℕ ↦ x.1.2 :=
    Computable.snd.comp Computable.fst
  have hbody : Computable fun x : ((List S × ℕ) × ℕ) × ℕ ↦ x.2 := Computable.snd
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hT1 := primrec_compileStepLookupFst.to_comp.comp (hpair.pair hb1)
  have hT2 := primrec_compileStepLookupFst.to_comp.comp (hpair.pair hb2)
  have hF1 := primrec_compileStepLookupSnd.to_comp.comp (hpair.pair hb1)
  have hF2 := primrec_compileStepLookupSnd.to_comp.comp (hpair.pair hb2)
  have hFallIdx := primrec_compileStepLookupSnd.to_comp.comp
    (((Computable.fst.comp hpair).pair (Primrec.succ.to_comp.comp hk)).pair hbody)
  have hfalsum := Computable.option_some.comp
    (TableDFA.primrec_falsum.to_comp.comp (Computable.const p) hk)
  have heqOp :=
    have hkx := hk.comp (Computable.fst.comp Computable.fst)
    TableDFA.primrec_projectLast.to_comp.comp (((Computable.const p).pair hkx).pair
      (TableDFA.primrec_prodInter.to_comp.comp (((Computable.const p).pair
        (Primrec.succ.to_comp.comp hkx)).pair
          ((Computable.snd.comp Computable.fst).pair Computable.snd))))
  have himpOp := TableDFA.primrec_impProd.to_comp.comp
    (((Computable.const p).pair (hk.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hallOp := TableDFA.primrec_compl.to_comp.comp
    (TableDFA.primrec_projectLast.to_comp.comp
      (((Computable.const p).pair (hk.comp Computable.fst)).pair
        (TableDFA.primrec_compl.to_comp.comp Computable.snd)))
  have hB0 := computable_ite_eq hbody 0 hfalsum (Computable.const none)
  have hBeq := computable_option_map₂
    (fun x D₁ D₂ ↦ TableDFA.projectLast p x.1.1.2 (TableDFA.prodInter p (x.1.1.2 + 1) D₁ D₂))
    hT1 hT2 heqOp
  have hBimp := computable_option_map₂
    (fun x D₁ D₂ ↦ TableDFA.impProd p x.1.1.2 D₁ D₂) hF1 hF2 himpOp
  have hBall := Computable.option_map hFallIdx hallOp.to₂
  have h3 := computable_ite_eq htag 4 hBall (Computable.const none)
  have h2 := computable_ite_eq htag 3 hBimp h3
  have h1 := computable_ite_eq htag 1 hBeq h2
  exact computable_ite_eq htag 0 hB0 h1

private def compileFormulaStep (p : ℕ) (hist : List (Option TableDFA × Option TableDFA)) :
    Option TableDFA :=
  let m := hist.length.unpair.1
  let c := hist.length.unpair.2
  if c ≤ m then
    compileFormulaBody p (((hist, m - c), c.unpair.1), c.unpair.2)
  else none

private lemma computable_compileFormulaStep (p : ℕ) : Computable (compileFormulaStep p) := by
  let S := Option TableDFA × Option TableDFA
  have hn : Computable fun hist : List S ↦ hist.length := Computable.list_length
  have hm := Computable.fst.comp (Computable.unpair.comp hn)
  have hc := Computable.snd.comp (Computable.unpair.comp hn)
  have hk := Primrec.nat_sub.to_comp.comp hm hc
  have htag := Computable.fst.comp (Computable.unpair.comp hc)
  have hbody := Computable.snd.comp (Computable.unpair.comp hc)
  have hbodyComp := (computable_compileFormulaBody p).comp
    (((Computable.id.pair hk).pair htag).pair hbody)
  exact computable_ite_le hc hm hbodyComp (Computable.const none)

/-- `compileBuchiCode p` is `Computable` for every `p : ℕ`. -/
theorem computable_compileBuchiCode (p : ℕ) : Computable (compileBuchiCode p) := by
  have hstep : Computable (fun hist ↦ some (compileTermStep p hist, compileFormulaStep p hist)) :=
    Computable.option_some.comp
      ((computable_compileTermStep p).pair (computable_compileFormulaStep p))
  refine computable_nat_strong_rec _ hstep fun n ↦ ?_
  conv_rhs => rw [compileBuchiCode]
  rw [Option.some.injEq]
  have hf (i : ℕ) :
      (((List.range n).map (compileBuchiCode p))[i]?).bind Prod.fst =
        if i < n then (compileBuchiCode p i).1 else none := by
    rw [list_getElem?_range_map]; split_ifs <;> rfl
  have hs (i : ℕ) :
      (((List.range n).map (compileBuchiCode p))[i]?).bind Prod.snd =
        if i < n then (compileBuchiCode p i).2 else none := by
    rw [list_getElem?_range_map]; split_ifs <;> rfl
  simp only [compileTermStep, compileTermApp, compileFormulaStep, compileFormulaBody,
    compileStepLookupFst, compileStepLookupSnd, List.length_map, List.length_range, hf, hs,
    dite_eq_ite]
  by_cases hcm : n.unpair.2 ≤ n.unpair.1
  · simp only [hcm, ↓reduceIte]
  · simp only [hcm, ↓reduceIte]

private lemma compileBuchiCode_term_aux {p k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    (compileBuchiCode p (Nat.pair (k + Language.encodeTerm t) (Language.encodeTerm t))).1 =
      some (termTableDFA p k t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [compileBuchiCode]
      have hc : Language.encodeTerm (.var (.inr i) : Language.buchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 0 (2 * i.val + 1) := by
        rw [Language.encodeTerm_var, Language.varCode_def]; rfl
      rw [hc]
      have hle : Nat.pair 0 (2 * i.val + 1) ≤ k + Nat.pair 0 (2 * i.val + 1) := by omega
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, hmod, hdiv, i.isLt,
        and_self, termTableDFA_var]
  | func f ts ih =>
    cases f with
    | zero =>
      rw [compileBuchiCode]
      have hc : Language.encodeTerm
          (.func (zeroFunc : Language.buchi.Functions 0) ts :
            Language.buchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 0 (Nat.pair 0 (Encodable.encode ([] : List ℕ)))) := by
        rw [Language.encodeTerm_func (f := (zeroFunc : Language.buchi.Functions 0)),
          Language.funcCode_def, Language.encodeFunc_buchi_zero]
        rfl
      rw [hc]
      have hle : Nat.pair 1 (Nat.pair 0 (Nat.pair 0 (Encodable.encode ([] : List ℕ)))) ≤
          k + Nat.pair 1 (Nat.pair 0 (Nat.pair 0 (Encodable.encode ([] : List ℕ)))) := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_nil, and_self, termTableDFA_func_zero]
    | succ =>
      set c₀ := Language.encodeTerm (ts 0)
      have hargs : (List.ofFn fun i : Fin 1 ↦ Language.encodeTerm (ts i)) = [c₀] := by
        simp [List.ofFn_succ, c₀]
      have hlt_c : c₀ < Language.funcCode 1 1 (Encodable.encode [c₀]) :=
        Language.lt_funcCode_of_mem List.mem_cons_self
      have hc : Language.encodeTerm
          (.func (succFunc : Language.buchi.Functions 1) ts :
            Language.buchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Encodable.encode [c₀]))) := by
        rw [Language.encodeTerm_func (f := (succFunc : Language.buchi.Functions 1)),
          Language.funcCode_def, Language.encodeFunc_buchi_succ, hargs]
      have hlt_pair : Nat.pair (k + c₀) c₀ <
          Nat.pair (k + Language.encodeTerm (.func succFunc ts))
            (Language.encodeTerm (.func succFunc ts)) := by
        rw [hc]
        exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt_c k) (Nat.le_add_left c₀ k)
          (Nat.le_add_left _ k)
      conv_lhs => rw [compileBuchiCode]
      rw [hc] at hlt_pair ⊢
      have hle : Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Encodable.encode [c₀]))) ≤
          k + Nat.pair 1 (Nat.pair 1 (Nat.pair 1 (Encodable.encode [c₀]))) := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Denumerable.ofNat_encode,
        List.length_cons, List.length_nil, Nat.zero_add, one_ne_zero, and_false, true_and,
        List.getD_cons_zero, hlt_pair, ↓reduceDIte, termTableDFA_func_succ]
      rw [ih 0, Option.map_some]
    | vp =>
      set c₀ := Language.encodeTerm (ts 0)
      have hargs : (List.ofFn fun i : Fin 1 ↦ Language.encodeTerm (ts i)) = [c₀] := by
        simp [List.ofFn_succ, c₀]
      have hlt_c : c₀ < Language.funcCode 1 3 (Encodable.encode [c₀]) :=
        Language.lt_funcCode_of_mem List.mem_cons_self
      have hc : Language.encodeTerm
          (.func (vpFunc : Language.buchi.Functions 1) ts :
            Language.buchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 1 (Nat.pair 3 (Encodable.encode [c₀]))) := by
        rw [Language.encodeTerm_func (f := (vpFunc : Language.buchi.Functions 1)),
          Language.funcCode_def, Language.encodeFunc_buchi_vp, hargs]
      have hlt_pair : Nat.pair (k + c₀) c₀ <
          Nat.pair (k + Language.encodeTerm (.func vpFunc ts))
            (Language.encodeTerm (.func vpFunc ts)) := by
        rw [hc]
        exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt_c k) (Nat.le_add_left c₀ k)
          (Nat.le_add_left _ k)
      conv_lhs => rw [compileBuchiCode]
      rw [hc] at hlt_pair ⊢
      have hle : Nat.pair 1 (Nat.pair 1 (Nat.pair 3 (Encodable.encode [c₀]))) ≤
          k + Nat.pair 1 (Nat.pair 1 (Nat.pair 3 (Encodable.encode [c₀]))) := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_cons, List.length_nil, Nat.zero_add,
        one_ne_zero, and_false, false_and, true_and, List.getD_cons_zero, hlt_pair, ↓reduceDIte,
        termTableDFA_func_vp]
      rw [ih 0, Option.map_some]
    | add =>
      set c₀ := Language.encodeTerm (ts 0)
      set c₁ := Language.encodeTerm (ts 1)
      have hargs : (List.ofFn fun i : Fin 2 ↦ Language.encodeTerm (ts i)) = [c₀, c₁] := by
        simp [List.ofFn_succ, c₀, c₁]
      have hlt_c₀ : c₀ < Language.funcCode 2 2 (Encodable.encode [c₀, c₁]) :=
        Language.lt_funcCode_of_mem List.mem_cons_self
      have hlt_c₁ : c₁ < Language.funcCode 2 2 (Encodable.encode [c₀, c₁]) :=
        Language.lt_funcCode_of_mem (List.mem_cons_of_mem c₀ List.mem_cons_self)
      have hc : Language.encodeTerm
          (.func (addFunc : Language.buchi.Functions 2) ts :
            Language.buchi.Term (Empty ⊕ Fin k)) =
          Nat.pair 1 (Nat.pair 2 (Nat.pair 2 (Encodable.encode [c₀, c₁]))) := by
        rw [Language.encodeTerm_func (f := (addFunc : Language.buchi.Functions 2)),
          Language.funcCode_def, Language.encodeFunc_buchi_add, hargs]
      have hlt_p₀ : Nat.pair (k + c₀) c₀ <
          Nat.pair (k + Language.encodeTerm (.func addFunc ts))
            (Language.encodeTerm (.func addFunc ts)) := by
        rw [hc]
        exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt_c₀ k) (Nat.le_add_left c₀ k)
          (Nat.le_add_left _ k)
      have hlt_p₁ : Nat.pair (k + c₁) c₁ <
          Nat.pair (k + Language.encodeTerm (.func addFunc ts))
            (Language.encodeTerm (.func addFunc ts)) := by
        rw [hc]
        exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt_c₁ k) (Nat.le_add_left c₁ k)
          (Nat.le_add_left _ k)
      conv_lhs => rw [compileBuchiCode]
      rw [hc] at hlt_p₀ hlt_p₁ ⊢
      have hle : Nat.pair 1 (Nat.pair 2 (Nat.pair 2 (Encodable.encode [c₀, c₁]))) ≤
          k + Nat.pair 1 (Nat.pair 2 (Nat.pair 2 (Encodable.encode [c₀, c₁]))) := by omega
      simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
        Denumerable.ofNat_encode, List.length_cons, List.length_nil, Nat.zero_add,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, and_false, true_and, List.getD_cons_zero,
        List.getD_cons_succ, hlt_p₀, hlt_p₁, ↓reduceDIte, termTableDFA_func_add]
      rw [ih 0, ih 1, Option.bind_some, Option.map_some]

/-- On the encoded pair `Nat.pair (k + Language.encodeTerm t) (Language.encodeTerm t)`,
`compileBuchiCode p` returns `some (termTableDFA p k t)` in its first component. -/
theorem compileBuchiCode_encodeTerm (p k : ℕ) (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    (compileBuchiCode p (Nat.pair (k + Language.encodeTerm t) (Language.encodeTerm t))).1 =
      some (termTableDFA p k t) :=
  compileBuchiCode_term_aux t

/-- On the encoded pair
`Nat.pair (k + Language.encodeBoundedFormula φ) (Language.encodeBoundedFormula φ)`,
`compileBuchiCode p` returns `some (formulaTableDFA p φ)` in its second component. -/
theorem compileBuchiCode_encodeBoundedFormula (p k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty k) :
    (compileBuchiCode p
        (Nat.pair (k + Language.encodeBoundedFormula φ) (Language.encodeBoundedFormula φ))).2 =
      some (formulaTableDFA p φ) := by
  induction φ with
  | @falsum k' =>
    rw [compileBuchiCode, Language.encodeBoundedFormula_falsum, Language.falsumCode_def]
    have hle : Nat.pair 0 0 ≤ k' + Nat.pair 0 0 := by omega
    simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, formulaTableDFA_falsum]
  | @equal k' t₁ t₂ =>
    set c₁ := Language.encodeTerm t₁
    set c₂ := Language.encodeTerm t₂
    have hlt₁ : c₁ < Language.equalCode c₁ c₂ := Language.lt_equalCode_left c₁ c₂
    have hlt₂ : c₂ < Language.equalCode c₁ c₂ := Language.lt_equalCode_right c₁ c₂
    have hc : Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂) =
        Nat.pair 1 (Nat.pair c₁ c₂) := by
      rw [Language.encodeBoundedFormula_equal, Language.equalCode_def]
    have hp₁ : Nat.pair (k' + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂))
          (Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂)) := by
      rw [hc]; exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt₁ k')
        (Nat.le_add_left c₁ k') (Nat.le_add_left _ k')
    have hp₂ : Nat.pair (k' + c₂) c₂ <
        Nat.pair (k' + Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂))
          (Language.encodeBoundedFormula (Language.BoundedFormula.equal t₁ t₂)) := by
      rw [hc]; exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt₂ k')
        (Nat.le_add_left c₂ k') (Nat.le_add_left _ k')
    conv_lhs => rw [compileBuchiCode]
    rw [hc] at hp₁ hp₂ ⊢
    have hle : Nat.pair 1 (Nat.pair c₁ c₂) ≤ k' + Nat.pair 1 (Nat.pair c₁ c₂) := by omega
    simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, one_ne_zero,
      hp₁, hp₂, ↓reduceDIte]
    rw [compileBuchiCode_encodeTerm p k' t₁, compileBuchiCode_encodeTerm p k' t₂,
      Option.bind_some, Option.map_some]
    rfl
  | rel r _ => exact (IsEmpty.false r).elim
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    set c₁ := Language.encodeBoundedFormula φ₁
    set c₂ := Language.encodeBoundedFormula φ₂
    have hlt₁ : c₁ < Language.impCode c₁ c₂ := Language.lt_impCode_left c₁ c₂
    have hlt₂ : c₂ < Language.impCode c₁ c₂ := Language.lt_impCode_right c₁ c₂
    have hc : Language.encodeBoundedFormula (φ₁.imp φ₂) = Nat.pair 3 (Nat.pair c₁ c₂) := by
      rw [Language.encodeBoundedFormula_imp, Language.impCode_def]
    have hp₁ : Nat.pair (k' + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula (φ₁.imp φ₂))
          (Language.encodeBoundedFormula (φ₁.imp φ₂)) := by
      rw [hc]; exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt₁ k')
        (Nat.le_add_left c₁ k') (Nat.le_add_left _ k')
    have hp₂ : Nat.pair (k' + c₂) c₂ <
        Nat.pair (k' + Language.encodeBoundedFormula (φ₁.imp φ₂))
          (Language.encodeBoundedFormula (φ₁.imp φ₂)) := by
      rw [hc]; exact pair_lt_pair_of_lt (Nat.add_lt_add_left hlt₂ k')
        (Nat.le_add_left c₂ k') (Nat.le_add_left _ k')
    conv_lhs => rw [compileBuchiCode]
    rw [hc] at hp₁ hp₂ ⊢
    have hle : Nat.pair 3 (Nat.pair c₁ c₂) ≤ k' + Nat.pair 3 (Nat.pair c₁ c₂) := by omega
    simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
      hp₁, hp₂, ↓reduceDIte, formulaTableDFA_imp]
    rw [ih₁, ih₂, Option.bind_some, Option.map_some]
  | @all k' φ ih =>
    set c₁ := Language.encodeBoundedFormula φ
    have hlt : c₁ + 1 < Language.allCode c₁ := succ_lt_allCode c₁
    have hc : Language.encodeBoundedFormula φ.all = Nat.pair 4 c₁ := by
      rw [Language.encodeBoundedFormula_all, Language.allCode_def]
    have hm : k' + 1 + c₁ < k' + Language.allCode c₁ := by omega
    have hp : Nat.pair (k' + 1 + c₁) c₁ <
        Nat.pair (k' + Language.encodeBoundedFormula φ.all)
          (Language.encodeBoundedFormula φ.all) := by
      rw [hc]; exact pair_lt_pair_of_lt hm (by omega) (Nat.le_add_left _ k')
    conv_lhs => rw [compileBuchiCode]
    rw [hc] at hp ⊢
    have hle : Nat.pair 4 c₁ ≤ k' + Nat.pair 4 c₁ := by omega
    simp only [Nat.unpair_pair, hle, ↓reduceIte, Nat.add_sub_cancel, Nat.reduceEqDiff,
      hp, ↓reduceDIte, formulaTableDFA_all]
    rw [ih, Option.map_some]

/-- Computable Boolean evaluator returning whether a Gödel code `c` compiles as a Büchi sentence
whose DFA accepts the empty word. -/
def evalBuchiSentenceCode (p c : ℕ) : Bool :=
  ((compileBuchiCode p (Nat.pair c c)).2.map TableDFA.acceptsEmpty).getD false

theorem evalBuchiSentenceCode_def (p c : ℕ) :
    evalBuchiSentenceCode p c =
      ((compileBuchiCode p (Nat.pair c c)).2.map TableDFA.acceptsEmpty).getD false := by rfl

/-- `evalBuchiSentenceCode p` is `Computable` for every `p : ℕ`. -/
theorem computable_evalBuchiSentenceCode (p : ℕ) : Computable (evalBuchiSentenceCode p) :=
  (Computable.option_getD
    (Computable.option_map
      (Computable.snd.comp ((computable_compileBuchiCode p).comp
        (Primrec₂.natPair.to_comp.comp Computable.id Computable.id)))
      (TableDFA.primrec_acceptsEmpty.to_comp.comp Computable.snd).to₂)
    (Computable.const false)).of_eq fun _ ↦ (evalBuchiSentenceCode_def p _).symm

/-- On encoded sentences `Language.encodeSentence σ` (`2 ≤ p`), `evalBuchiSentenceCode p`
decides truth in `buchiStructureNat p`. -/
theorem evalBuchiSentenceCode_encodeSentence {p : ℕ} (hp : 2 ≤ p) (σ : Language.buchi.Sentence) :
    evalBuchiSentenceCode p (Language.encodeSentence σ) = true ↔
      @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) σ := by
  rw [evalBuchiSentenceCode_def]
  have hcode : Language.encodeSentence σ = Language.encodeBoundedFormula σ := by
    rw [Language.encodeSentence_def, Language.encodeFormula_def]
  have hcomp := compileBuchiCode_encodeBoundedFormula p 0 σ
  rw [Nat.zero_add] at hcomp
  rw [← hcode] at hcomp
  rw [hcomp, Option.map_some, Option.getD_some, acceptsEmpty_formulaTableDFA_iff hp σ]

/-- **Büchi–Bruyère decidability theorem**: for every integer base `p ≥ 2`, the complete
first-order theory `buchiTheory p` of `(ℕ, 0, S, +, V_p)` is decidable. -/
theorem buchiTheory_isDecidable {p : ℕ} (hp : 2 ≤ p) : (buchiTheory p).IsDecidable := by
  have hclosed : (buchiTheory p).IsDeductivelyClosed :=
    @Language.Theory.completeTheory_isDeductivelyClosed Language.buchi ℕ _ (buchiStructureNat p)
  rw [hclosed.isDecidable_iff]
  refine (computable_and (Language.computablePred_isSentenceCode Language.buchi)
    (Computable.computablePred (p := fun c ↦ evalBuchiSentenceCode p c = true)
      ((computable_evalBuchiSentenceCode p).of_eq fun _ ↦ by simp))).of_eq fun c ↦ ?_
  rw [Language.theoryCodes_iff, Language.isSentenceCode_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, heval⟩
    exact ⟨σ, (mem_buchiTheory_iff p σ).2 ((evalBuchiSentenceCode_encodeSentence hp σ).1 heval),
      rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨⟨σ, rfl⟩, (evalBuchiSentenceCode_encodeSentence hp σ).2 ?_⟩
    rwa [mem_buchiTheory_iff] at hσ

/-- Any computably indexed family of Büchi sentences has a computable realization predicate over
`buchiStructureNat p` (`2 ≤ p`). -/
theorem computablePred_realize_of_computable {α : Type*} [Primcodable α] {p : ℕ} (hp : 2 ≤ p)
    {f : α → Language.buchi.Sentence} (hf : Computable fun a ↦ Language.encodeSentence (f a)) :
    ComputablePred fun a ↦
      @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (f a) :=
  (Computable.computablePred (p := fun a ↦
      evalBuchiSentenceCode p (Language.encodeSentence (f a)) = true)
    (((computable_evalBuchiSentenceCode p).comp hf).of_eq fun _ ↦ by simp)).of_eq
    fun a ↦ evalBuchiSentenceCode_encodeSentence hp (f a)

/-! ### 4. Concrete Witnesses -/

/-- Positive witness: `formulaTableDFA 2 (0 =' 0)` accepts the empty word. -/
theorem formulaTableDFA_two_zero_eq_zero_acceptsEmpty :
    (formulaTableDFA 2 (((0 : Language.buchi.Term _) =' 0) :
      Language.buchi.Sentence)).acceptsEmpty = true := by
  rw [acceptsEmpty_formulaTableDFA_iff (by decide : 2 ≤ 2)]
  simp [Language.Sentence.Realize, Language.Formula.Realize]

/-- Negative witness: `formulaTableDFA 2 (1 =' 0)` rejects the empty word. -/
theorem formulaTableDFA_two_one_eq_zero_not_acceptsEmpty :
    (formulaTableDFA 2 (((1 : Language.buchi.Term _) =' 0) :
      Language.buchi.Sentence)).acceptsEmpty = false := by
  rw [Bool.eq_false_iff, ne_eq, acceptsEmpty_formulaTableDFA_iff (by decide : 2 ≤ 2)]
  simp [Language.Sentence.Realize, Language.Formula.Realize]

/-- Positive composite-base witness: `formulaTableDFA 4 (V_4(4 + 4) =' 4)` accepts the empty
word. -/
theorem formulaTableDFA_four_vp_eight_acceptsEmpty :
    (formulaTableDFA 4 ((vpTerm ((4 : Language.buchi.Term _) + 4) =' 4) :
      Language.buchi.Sentence)).acceptsEmpty = true := by
  rw [acceptsEmpty_formulaTableDFA_iff (by decide : 2 ≤ 4)]
  simp [Language.Sentence.Realize, Language.Formula.Realize, Nat.powVal_four_eight]

end FirstOrder.Buchi
