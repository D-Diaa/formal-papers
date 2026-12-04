module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.UniformInterpretation

/-!
# Sequent Witnessing Rules and Tuple Combinators for Uniform Soundness

This module provides cast-free tuple combinators, heterogeneous congruence and antecedent-context
lemmas, and per-rule uniform witnessing lemmas for structural, propositional, and cut rules in
the intuitionistic Gentzen sequent calculus:

- Cast-free tuple combinators and type-cast transport lemmas: `nilTuple`, `tCast`, `tCast_rfl`,
  `tCast_tCast`, `varsRevSplit4₁`–`varsRevSplit4₄`, `castTuple`, `castFun`, `closedLams`, and
  `swapMid23`.
- Antecedent context witnessing helpers: `starTuple_uCtxNegTypes_cons`, `uCtxInterp_cons'`,
  `uCtxInterp_heq_iff`, `uCtxInterp_cons_mk`, `uCtxInterp_cons_elim`,
  `uCtxInterp_cons_mk_append`, `uCtxInterp_cons_elim_append`, `uCtxInterp_mono`,
  `uCtxPosTypes_map_weaken`, `uCtxNegTypes_map_weaken`, and `uCtxInterp_map_weaken_heq`.
- Per-rule uniform witnessing lemmas: `witness_ax`, `witness_id`, `witness_weakL`,
  `witness_contrL`, `witness_exchL`, `witness_cut`, `witness_botL`, `witness_andL`,
  `witness_andL₁`, `witness_andL₂`, `witness_andR`, `witness_impL`, and `witness_impR`.

## Main declarations

- `FunctionalInterpretation.BaseInterp.nilTuple`, `FunctionalInterpretation.BaseInterp.tCast`,
  `FunctionalInterpretation.BaseInterp.castTuple`, `FunctionalInterpretation.BaseInterp.castFun`,
  `FunctionalInterpretation.BaseInterp.closedLams`, `FunctionalInterpretation.BaseInterp.swapMid23`
- `FunctionalInterpretation.BaseInterp.uCtxInterp_cons_mk`,
  `FunctionalInterpretation.BaseInterp.uCtxInterp_cons_elim`,
  `FunctionalInterpretation.BaseInterp.uCtxInterp_mono`,
  `FunctionalInterpretation.BaseInterp.uCtxInterp_map_weaken_heq`
- `FunctionalInterpretation.BaseInterp.witness_ax`, `witness_id`, `witness_weakL`,
  `witness_contrL`, `witness_exchL`, `witness_cut`, `witness_botL`, `witness_andL`,
  `witness_andL₁`, `witness_andL₂`, `witness_andR`, `witness_impL`, `witness_impR`
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w z a b c

namespace BaseInterp

section UniformSequentRules

variable {L : FiniteTypeLang.{u, v, w}} {M : TypeStructure.{u, v, w, z} L}
variable {W : Type a} {G : W → Type b}

/-! ### Cast-free tuple combinators and heterogeneous congruence helpers -/

/-- Canonical empty tuple value with syntactic type `TupleVal G []`. -/
def nilTuple (G : W → Type b) : TupleVal G [] := PUnit.unit

/-- Transport a `TupleVal` along a list equality `σs = τs`. -/
def tCast (G : W → Type b) {σs τs : List (StarType W)} (h : σs = τs)
    (v : TupleVal G σs) : TupleVal G τs :=
  cast (congrArg (TupleVal G) h) v

@[simp] lemma tCast_rfl {σs : List (StarType W)} (h : σs = σs) (x : TupleVal G σs) :
    tCast G h x = x := rfl

@[simp] lemma tCast_tCast {σs₁ σs₂ σs₃ : List (StarType W)}
    (h₁ : σs₁ = σs₂) (h₂ : σs₂ = σs₃) (x : TupleVal G σs₁) :
    tCast G h₂ (tCast G h₁ x) = tCast G (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma cast_eq_tCast {σs τs : List (StarType W)} (h : σs = τs) (x : TupleVal G σs) :
    cast (congrArg (TupleVal G) h) x = tCast G h x := rfl

lemma tCast_append_left {α₁ α₂ β : List (StarType W)} (h : α₂ = α₁)
    (x : TupleVal G α₁) (y : TupleVal G β) :
    tCast G (congrArg (· ++ β) h).symm (x.append y) = (tCast G h.symm x).append y := by
  subst h; rfl

lemma tCast_append_right {α β₁ β₂ : List (StarType W)} (h : β₂ = β₁)
    (x : TupleVal G α) (y : TupleVal G β₁) :
    tCast G (congrArg (α ++ ·) h).symm (x.append y) = x.append (tCast G h.symm y) := by
  subst h; rfl

lemma tCast_append_both {α₁ α₂ β₁ β₂ : List (StarType W)} (hα : α₂ = α₁) (hβ : β₂ = β₁)
    (x : TupleVal G α₁) (y : TupleVal G β₁) :
    tCast G (congrArg₂ (· ++ ·) hα hβ).symm (x.append y) =
      (tCast G hα.symm x).append (tCast G hβ.symm y) := by
  subst hα; subst hβ; rfl

lemma eq_tCast_symm_split {α β γ : List (StarType W)} (h : γ = α ++ β) (x : TupleVal G γ) :
    x = tCast G h.symm ((tCast G h x).splitLeft.append (tCast G h x).splitRight) := by
  rw [TupleVal.append_splitLeft_splitRight, tCast_tCast, tCast_rfl]

private lemma append_assoc_heq {α β γ : List (StarType W)}
    (x : TupleVal G α) (y : TupleVal G β) (z : TupleVal G γ) :
    HEq (x.append (y.append z)) ((x.append y).append z) := by
  induction α with
  | nil => cases x; exact HEq.rfl
  | cons τ α ih =>
    rcases x with ⟨a, xs⟩
    have h := ih xs
    have hEq : α ++ (β ++ γ) = α ++ β ++ γ := (List.append_assoc α β γ).symm
    have hT : ∀ {l₁ l₂ : List (StarType W)} (hl : l₁ = l₂)
        {u : TupleVal G l₁} {v : TupleVal G l₂}, HEq u v →
        HEq ((a, u) : TupleVal G (τ :: l₁)) ((a, v) : TupleVal G (τ :: l₂)) := by
      intro _ _ hl _ _ huv; subst hl; cases huv; exact HEq.rfl
    exact hT hEq h

private lemma mem_tCast_append {α β γ : List (StarType W)}
    (h : α ++ β = γ) (hstar : starTuple α ++ starTuple β = starTuple γ)
    (a : TupleVal G α) (b : TupleVal G β)
    (Sa : TupleVal G (starTuple α)) (Sb : TupleVal G (starTuple β)) :
    (tCast G h (a.append b)).mem (tCast G hstar (Sa.append Sb)) ↔ a.mem Sa ∧ b.mem Sb := by
  subst h
  change (a.append b).mem (tCast G (starTuple_append α β).symm (Sa.append Sb)) ↔ _
  exact TupleVal.mem_append a b Sa Sb

/-- First component of a four-way reverse-context variable prefix. -/
def varsRevSplit4₁ {C : StarType W → Type c} (αs βs γs δs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs ++ δs).reverseAux Γ) αs :=
  (((StarTermTuple.varsRevPrefix (C := C) (αs ++ βs ++ γs ++ δs) Γ).splitLeft).splitLeft).splitLeft

/-- Second component of a four-way reverse-context variable prefix. -/
def varsRevSplit4₂ {C : StarType W → Type c} (αs βs γs δs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs ++ δs).reverseAux Γ) βs :=
  (((StarTermTuple.varsRevPrefix (C := C) (αs ++ βs ++ γs ++ δs) Γ).splitLeft).splitLeft).splitRight

/-- Third component of a four-way reverse-context variable prefix. -/
def varsRevSplit4₃ {C : StarType W → Type c} (αs βs γs δs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs ++ δs).reverseAux Γ) γs :=
  ((StarTermTuple.varsRevPrefix (C := C) (αs ++ βs ++ γs ++ δs) Γ).splitLeft).splitRight

/-- Fourth component of a four-way reverse-context variable prefix. -/
def varsRevSplit4₄ {C : StarType W → Type c} (αs βs γs δs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs ++ δs).reverseAux Γ) δs :=
  (StarTermTuple.varsRevPrefix (C := C) (αs ++ βs ++ γs ++ δs) Γ).splitRight

@[simp] theorem eval_varsRevSplit4₁ {C : StarType W → Type c} (I : StarTargetInterp G C)
    (αs βs γs δs Γ : List (StarType W)) (x₁ : TupleVal G αs) (x₂ : TupleVal G βs)
    (x₃ : TupleVal G γs) (x₄ : TupleVal G δs) (γ : TupleVal G Γ) :
    (varsRevSplit4₁ (C := C) αs βs γs δs Γ).eval I
      (((x₁.append x₂).append x₃).append x₄ |>.appendRev γ) = x₁ := by
  simp [varsRevSplit4₁]

@[simp] theorem eval_varsRevSplit4₂ {C : StarType W → Type c} (I : StarTargetInterp G C)
    (αs βs γs δs Γ : List (StarType W)) (x₁ : TupleVal G αs) (x₂ : TupleVal G βs)
    (x₃ : TupleVal G γs) (x₄ : TupleVal G δs) (γ : TupleVal G Γ) :
    (varsRevSplit4₂ (C := C) αs βs γs δs Γ).eval I
      (((x₁.append x₂).append x₃).append x₄ |>.appendRev γ) = x₂ := by
  simp [varsRevSplit4₂]

@[simp] theorem eval_varsRevSplit4₃ {C : StarType W → Type c} (I : StarTargetInterp G C)
    (αs βs γs δs Γ : List (StarType W)) (x₁ : TupleVal G αs) (x₂ : TupleVal G βs)
    (x₃ : TupleVal G γs) (x₄ : TupleVal G δs) (γ : TupleVal G Γ) :
    (varsRevSplit4₃ (C := C) αs βs γs δs Γ).eval I
      (((x₁.append x₂).append x₃).append x₄ |>.appendRev γ) = x₃ := by
  simp [varsRevSplit4₃]

@[simp] theorem eval_varsRevSplit4₄ {C : StarType W → Type c} (I : StarTargetInterp G C)
    (αs βs γs δs Γ : List (StarType W)) (x₁ : TupleVal G αs) (x₂ : TupleVal G βs)
    (x₃ : TupleVal G γs) (x₄ : TupleVal G δs) (γ : TupleVal G Γ) :
    (varsRevSplit4₄ (C := C) αs βs γs δs Γ).eval I
      (((x₁.append x₂).append x₃).append x₄ |>.appendRev γ) = x₄ := by
  simp [varsRevSplit4₄]

/-- Transport an open `StarTermTuple` along a codomain list equality. -/
def castTuple {C : StarType W → Type c} {Γ : List (StarType W)}
    {τs₁ τs₂ : List (StarType W)} (h : τs₁ = τs₂)
    (ts : StarTermTuple C Γ τs₁) : StarTermTuple C Γ τs₂ :=
  cast (congrArg (StarTermTuple C Γ) h) ts

@[simp] lemma eval_castTuple {C : StarType W → Type c} (I : StarTargetInterp G C)
    {Γ τs₁ τs₂ : List (StarType W)} (h : τs₁ = τs₂)
    (ts : StarTermTuple C Γ τs₁) (γ : TupleVal G Γ) :
    (castTuple h ts).eval I γ = tCast G h (ts.eval I γ) := by
  subst h; rfl

/-- Transport a closed function-tuple term along domain and codomain list equalities. -/
def castFun {C : StarType W → Type c} {αs₁ αs₂ βs₁ βs₂ : List (StarType W)}
    (hα : αs₁ = αs₂) (hβ : βs₁ = βs₂)
    (f : ClosedStarTermTuple C (funTuple αs₁ βs₁)) :
    ClosedStarTermTuple C (funTuple αs₂ βs₂) :=
  cast (congrArg (ClosedStarTermTuple C) (congrArg₂ funTuple hα hβ)) f

@[simp] lemma applyTuple_eval_castFun {C : StarType W → Type c}
    (I : StarTargetInterp G C) {αs₁ αs₂ βs₁ βs₂ : List (StarType W)}
    (hα : αs₁ = αs₂) (hβ : βs₁ = βs₂)
    (f : ClosedStarTermTuple C (funTuple αs₁ βs₁)) (x : TupleVal G αs₂) :
    ((castFun hα hβ f).eval I).applyTuple x =
      tCast G hβ ((f.eval I).applyTuple (tCast G hα.symm x)) := by
  subst hα; subst hβ; rfl

/-- Close a term tuple over `σs.reverseAux []` by iterated lambda abstraction. -/
def closedLams {C : StarType W → Type c} {σs τs : List (StarType W)}
    (ts : StarTermTuple C (σs.reverseAux []) τs) : ClosedStarTermTuple C (funTuple σs τs) :=
  StarTermTuple.lamsTuple ts

@[simp] lemma applyTuple_eval_closedLams {C : StarType W → Type c} (I : StarTargetInterp G C)
    {σs τs : List (StarType W)} (ts : StarTermTuple C (σs.reverseAux []) τs)
    (x : TupleVal G σs) :
    ((closedLams ts).eval I).applyTuple x = ts.eval I (x.appendRev (nilTuple G)) :=
  StarTermTuple.eval_lamsTuple (Γ := []) I ts x (nilTuple G)

/-- Swap the middle two components in a four-part right-nested term tuple. -/
def swapMid23 {C : StarType W → Type c} {Γ αs βs γs δs : List (StarType W)}
    (ts : StarTermTuple C Γ (αs ++ (βs ++ (γs ++ δs)))) :
    StarTermTuple C Γ (αs ++ (γs ++ (βs ++ δs))) :=
  ts.splitLeft.append
    (ts.splitRight.splitRight.splitLeft.append
      (ts.splitRight.splitLeft.append ts.splitRight.splitRight.splitRight))

@[simp] lemma eval_swapMid23 {C : StarType W → Type c} (I : StarTargetInterp G C)
    {Γ αs βs γs δs : List (StarType W)}
    (ts : StarTermTuple C Γ (αs ++ (βs ++ (γs ++ δs)))) (γ : TupleVal G Γ) :
    (swapMid23 ts).eval I γ =
      let x := ts.eval I γ
      x.splitLeft.append
        (x.splitRight.splitRight.splitLeft.append
          (x.splitRight.splitLeft.append x.splitRight.splitRight.splitRight)) := by
  simp [swapMid23]

lemma cast_heq {α β : Sort _} (h : α = β) (x : α) : HEq (cast h x) x := by subst h; exact HEq.rfl

lemma append_heq {α₁ α₂ β₁ β₂ : List (StarType W)} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {x₁ : TupleVal G α₁} {x₂ : TupleVal G α₂} (hx : HEq x₁ x₂)
    {y₁ : TupleVal G β₁} {y₂ : TupleVal G β₂} (hy : HEq y₁ y₂) :
    HEq (x₁.append y₁) (x₂.append y₂) := by subst hα; subst hβ; cases hx; cases hy; exact HEq.rfl

lemma splitLeft_heq_of_heq {α₁ α₂ β₁ β₂ : List (StarType W)} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {x₁ : TupleVal G (α₁ ++ β₁)} {x₂ : TupleVal G (α₂ ++ β₂)} (hx : HEq x₁ x₂) :
    HEq x₁.splitLeft x₂.splitLeft := by subst hα; subst hβ; cases hx; exact HEq.rfl

lemma splitRight_heq_of_heq {α₁ α₂ β₁ β₂ : List (StarType W)} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {x₁ : TupleVal G (α₁ ++ β₁)} {x₂ : TupleVal G (α₂ ++ β₂)} (hx : HEq x₁ x₂) :
    HEq x₁.splitRight x₂.splitRight := by subst hα; subst hβ; cases hx; exact HEq.rfl

lemma mem_heq_of_heq {τs₁ τs₂ : List (StarType W)} (hτ : τs₁ = τs₂)
    {q₁ : TupleVal G τs₁} {q₂ : TupleVal G τs₂} (hq : HEq q₁ q₂)
    {S₁ : TupleVal G (starTuple τs₁)} {S₂ : TupleVal G (starTuple τs₂)} (hS : HEq S₁ S₂) :
    q₁.mem S₁ ↔ q₂.mem S₂ := by subst hτ; cases hq; cases hS; rfl

lemma tupleMem_cast {C : StarType W → Type c} {I : StarTargetInterp G C} {D : WitDomain I}
    {τs₁ τs₂ : List (StarType W)} (h : τs₁ = τs₂) {x : TupleVal G τs₁} (hx : D.tupleMem x) :
    D.tupleMem (tCast G h x) := by subst h; exact hx

lemma tupleMem_applyTuple_val {C : StarType W → Type c} {I : StarTargetInterp G C}
    (D : WitDomain I) {αs βs : List (StarType W)}
    {f : TupleVal G (funTuple αs βs)} (hf : D.tupleMem f)
    {x : TupleVal G αs} (hx : D.tupleMem x) :
    D.tupleMem (f.applyTuple x) := by
  have h1 :
      f.applyTuple x =
        ((StarTermTuple.varsRevSplitLeft (C := C) (funTuple αs βs) αs []).applyTermTuple
          (StarTermTuple.varsRevSplitRight (C := C) (funTuple αs βs) αs [])).eval I
          ((f.append x).appendRev (nilTuple G)) := by
    rw [StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_varsRevSplitLeft,
      StarTermTuple.eval_varsRevSplitRight]
  rw [h1]
  exact D.tupleMem_eval _
    ((TupleVal.allMem_appendRev D.mem (f.append x) (nilTuple G)).mpr
      ⟨(D.tupleMem_append f x).mpr ⟨hf, hx⟩, trivial⟩)

lemma tupleMem_applyTuple_closed {C : StarType W → Type c} {I : StarTargetInterp G C}
    (D : WitDomain I) {αs βs : List (StarType W)}
    (f : ClosedStarTermTuple C (funTuple αs βs)) {x : TupleVal G αs} (hx : D.tupleMem x) :
    D.tupleMem ((f.eval I).applyTuple x) :=
  tupleMem_applyTuple_val D (D.tupleMem_closedEval f) hx

/-! ### Explicit unfolding equations, congruence, monotonicity, and weakening helpers -/

lemma uInterp_and' (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF (.and φ ψ))) (q : TupleVal G (B.negTypesF (.and φ ψ))) :
    B.uInterp (.and φ ψ) env p q =
      (B.uInterp φ env (tCast G (B.posTypesF_and φ ψ) p).splitLeft
          (tCast G (B.negTypesF_and φ ψ) q).splitLeft ∧
        B.uInterp ψ env (tCast G (B.posTypesF_and φ ψ) p).splitRight
          (tCast G (B.negTypesF_and φ ψ) q).splitRight) :=
  rfl

lemma uInterp_imp' (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ ψ : SrcFormula L Δ) (env : SrcEnv M Δ)
    (fg : TupleVal G (B.posTypesF (.imp φ ψ))) (ad : TupleVal G (B.negTypesF (.imp φ ψ))) :
    B.uInterp (.imp φ ψ) env fg ad =
      ((∀ pb : TupleVal G (B.negTypesF φ),
        TupleVal.mem pb
          ((tCast G (B.posTypesF_imp φ ψ) fg).splitRight.applyTuple
            (tCast G (B.negTypesF_imp φ ψ) ad)) →
          B.uInterp φ env (tCast G (B.negTypesF_imp φ ψ) ad).splitLeft pb) →
        B.uInterp ψ env
          ((tCast G (B.posTypesF_imp φ ψ) fg).splitLeft.applyTuple
            (tCast G (B.negTypesF_imp φ ψ) ad).splitLeft)
          (tCast G (B.negTypesF_imp φ ψ) ad).splitRight) :=
  rfl

lemma uInterp_all' (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF (.all σ φ))) (q : TupleVal G (B.negTypesF (.all σ φ))) :
    B.uInterp (.all σ φ) env p q =
      (∀ x : M.carrier σ, B.uInterp φ (x, env)
        (tCast G (B.posTypesF_all σ φ) p) (tCast G (B.negTypesF_all σ φ) q)) :=
  rfl

lemma uInterp_ex' (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (σ : FiniteType L.Ground) (φ : SrcFormula L (σ :: Δ)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.posTypesF (.ex σ φ))) (Q : TupleVal G (B.negTypesF (.ex σ φ))) :
    B.uInterp (.ex σ φ) env p Q =
      (∃ x : M.carrier σ, ∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q (tCast G (B.negTypesF_ex σ φ) Q) →
          B.uInterp φ (x, env) (tCast G (B.posTypesF_ex σ φ) p) q) :=
  rfl

theorem uInterp_heq_iff (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {φ₁ φ₂ : SrcFormula L Δ} {env₁ env₂ : SrcEnv M Δ}
    {p₁ : TupleVal G (B.posTypesF φ₁)} {p₂ : TupleVal G (B.posTypesF φ₂)}
    {q₁ : TupleVal G (B.negTypesF φ₁)} {q₂ : TupleVal G (B.negTypesF φ₂)}
    (hφ : φ₁ = φ₂) (henv : env₁ = env₂) (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    B.uInterp φ₁ env₁ p₁ q₁ ↔ B.uInterp φ₂ env₂ p₂ q₂ := by
  subst hφ; subst henv; cases hp; cases hq; rfl

theorem uCtxInterp_heq_iff (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {Γ₁ Γ₂ : List (SrcFormula L Δ)} {env₁ env₂ : SrcEnv M Δ}
    {p₁ : TupleVal G (B.uCtxPosTypes Γ₁)} {p₂ : TupleVal G (B.uCtxPosTypes Γ₂)}
    {s₁ : TupleVal G (starTuple (B.uCtxNegTypes Γ₁))}
    {s₂ : TupleVal G (starTuple (B.uCtxNegTypes Γ₂))}
    (hΓ : Γ₁ = Γ₂) (henv : env₁ = env₂) (hp : HEq p₁ p₂) (hs : HEq s₁ s₂) :
    B.uCtxInterp Γ₁ env₁ p₁ s₁ ↔ B.uCtxInterp Γ₂ env₂ p₂ s₂ := by
  subst hΓ; subst henv; cases hp; cases hs; rfl

/-- Explicit star-type splitting equation for a cons antecedent context. -/
lemma starTuple_uCtxNegTypes_cons (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (Γ : List (SrcFormula L Δ)) :
    starTuple (B.uCtxNegTypes (φ :: Γ)) =
      starTuple (B.negTypesF φ) ++ starTuple (B.uCtxNegTypes Γ) :=
  starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ)

/-- Unfolding lemma for `uCtxInterp` on a cons context using explicit `tCast`s. -/
lemma uCtxInterp_cons' (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    (φ : SrcFormula L Δ) (Γ : List (SrcFormula L Δ)) (env : SrcEnv M Δ)
    (p : TupleVal G (B.uCtxPosTypes (φ :: Γ)))
    (s : TupleVal G (starTuple (B.uCtxNegTypes (φ :: Γ)))) :
    B.uCtxInterp (φ :: Γ) env p s =
      ((∀ q : TupleVal G (B.negTypesF φ),
        TupleVal.mem q
          (TupleVal.splitLeft (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ) s)) →
          B.uInterp φ env (TupleVal.splitLeft (tCast G (B.uCtxPosTypes_cons φ Γ) p)) q) ∧
        B.uCtxInterp Γ env (TupleVal.splitRight (tCast G (B.uCtxPosTypes_cons φ Γ) p))
          (TupleVal.splitRight (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ) s))) :=
  rfl

lemma uCtxInterp_cons_mk (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {φ : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {p : TupleVal G (B.uCtxPosTypes (φ :: Γ))}
    {Sφ : TupleVal G (starTuple (B.negTypesF φ))}
    {SΓ : TupleVal G (starTuple (B.uCtxNegTypes Γ))}
    (hφ : ∀ q : TupleVal G (B.negTypesF φ),
      q.mem Sφ → B.uInterp φ env (tCast G (B.uCtxPosTypes_cons φ Γ) p).splitLeft q)
    (hΓ : B.uCtxInterp Γ env (tCast G (B.uCtxPosTypes_cons φ Γ) p).splitRight SΓ) :
    B.uCtxInterp (φ :: Γ) env p
      (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ).symm (Sφ.append SΓ)) := by
  rw [B.uCtxInterp_cons', tCast_tCast, tCast_rfl,
    TupleVal.splitLeft_append, TupleVal.splitRight_append]
  exact ⟨hφ, hΓ⟩

lemma uCtxInterp_cons_elim (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {φ : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {p : TupleVal G (B.uCtxPosTypes (φ :: Γ))}
    {Sφ : TupleVal G (starTuple (B.negTypesF φ))}
    {SΓ : TupleVal G (starTuple (B.uCtxNegTypes Γ))}
    (h : B.uCtxInterp (φ :: Γ) env p
      (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ).symm (Sφ.append SΓ))) :
    (∀ q : TupleVal G (B.negTypesF φ),
      q.mem Sφ → B.uInterp φ env (tCast G (B.uCtxPosTypes_cons φ Γ) p).splitLeft q) ∧
      B.uCtxInterp Γ env (tCast G (B.uCtxPosTypes_cons φ Γ) p).splitRight SΓ := by
  rw [B.uCtxInterp_cons', tCast_tCast, tCast_rfl,
    TupleVal.splitLeft_append, TupleVal.splitRight_append] at h
  exact h

lemma uCtxInterp_cons_mk_append (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {φ : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {pφ : TupleVal G (B.posTypesF φ)} {pΓ : TupleVal G (B.uCtxPosTypes Γ)}
    {Sφ : TupleVal G (starTuple (B.negTypesF φ))}
    {SΓ : TupleVal G (starTuple (B.uCtxNegTypes Γ))}
    (hφ : ∀ q : TupleVal G (B.negTypesF φ), q.mem Sφ → B.uInterp φ env pφ q)
    (hΓ : B.uCtxInterp Γ env pΓ SΓ) :
    B.uCtxInterp (φ :: Γ) env
      (tCast G (B.uCtxPosTypes_cons φ Γ).symm (pφ.append pΓ))
      (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ).symm (Sφ.append SΓ)) := by
  rw [B.uCtxInterp_cons', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl,
    TupleVal.splitLeft_append, TupleVal.splitRight_append,
    TupleVal.splitLeft_append, TupleVal.splitRight_append]
  exact ⟨hφ, hΓ⟩

lemma uCtxInterp_cons_elim_append (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {φ : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {pφ : TupleVal G (B.posTypesF φ)} {pΓ : TupleVal G (B.uCtxPosTypes Γ)}
    {Sφ : TupleVal G (starTuple (B.negTypesF φ))}
    {SΓ : TupleVal G (starTuple (B.uCtxNegTypes Γ))}
    (h : B.uCtxInterp (φ :: Γ) env
      (tCast G (B.uCtxPosTypes_cons φ Γ).symm (pφ.append pΓ))
      (tCast G (B.starTuple_uCtxNegTypes_cons φ Γ).symm (Sφ.append SΓ))) :
    (∀ q : TupleVal G (B.negTypesF φ), q.mem Sφ → B.uInterp φ env pφ q) ∧
      B.uCtxInterp Γ env pΓ SΓ := by
  rw [B.uCtxInterp_cons', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl,
    TupleVal.splitLeft_append, TupleVal.splitRight_append,
    TupleVal.splitLeft_append, TupleVal.splitRight_append] at h
  exact h

private lemma mem_split_of_mem_cast {σs τs : List (StarType W)}
    {S₁ S₂ : TupleVal G (starTuple (σs ++ τs))}
    (hsub : ∀ q : TupleVal G (σs ++ τs), q.mem S₁ → q.mem S₂) :
    (∀ q₁ : TupleVal G σs,
      q₁.mem (tCast G (starTuple_append σs τs) S₁).splitLeft →
      q₁.mem (tCast G (starTuple_append σs τs) S₂).splitLeft) ∧
    (∀ q₂ : TupleVal G τs,
      q₂.mem (tCast G (starTuple_append σs τs) S₁).splitRight →
      q₂.mem (tCast G (starTuple_append σs τs) S₂).splitRight) := by
  let S₁' := tCast G (starTuple_append σs τs) S₁
  let S₂' := tCast G (starTuple_append σs τs) S₂
  have hcast₁ := (eq_tCast_symm_split (starTuple_append σs τs) S₁).symm
  have hcast₂ := eq_tCast_symm_split (starTuple_append σs τs) S₂
  refine ⟨fun q₁ hq₁ ↦ ?_, fun q₂ hq₂ ↦ ?_⟩
  · obtain ⟨q₂, hq₂⟩ := TupleVal.exists_mem S₁'.splitRight
    have happ := (TupleVal.mem_append q₁ q₂ S₁'.splitLeft S₁'.splitRight).mpr ⟨hq₁, hq₂⟩
    change (q₁.append q₂).mem
      (tCast G (starTuple_append σs τs).symm (S₁'.splitLeft.append S₁'.splitRight)) at happ
    rw [hcast₁] at happ
    have hmem₂ := hsub (q₁.append q₂) happ
    rw [hcast₂] at hmem₂
    exact ((TupleVal.mem_append q₁ q₂ S₂'.splitLeft S₂'.splitRight).mp hmem₂).1
  · obtain ⟨q₁, hq₁⟩ := TupleVal.exists_mem S₁'.splitLeft
    have happ := (TupleVal.mem_append q₁ q₂ S₁'.splitLeft S₁'.splitRight).mpr ⟨hq₁, hq₂⟩
    change (q₁.append q₂).mem
      (tCast G (starTuple_append σs τs).symm (S₁'.splitLeft.append S₁'.splitRight)) at happ
    rw [hcast₁] at happ
    have hmem₂ := hsub (q₁.append q₂) happ
    rw [hcast₂] at hmem₂
    exact ((TupleVal.mem_append q₁ q₂ S₂'.splitLeft S₂'.splitRight).mp hmem₂).2

theorem uCtxInterp_mono (B : BaseInterp L M W G) {Δ : List (FiniteType L.Ground)}
    {Γ : List (SrcFormula L Δ)} {env : SrcEnv M Δ}
    {p : TupleVal G (B.uCtxPosTypes Γ)}
    {S₁ S₂ : TupleVal G (starTuple (B.uCtxNegTypes Γ))}
    (hsub : ∀ q : TupleVal G (B.uCtxNegTypes Γ), q.mem S₁ → q.mem S₂)
    (h : B.uCtxInterp Γ env p S₂) :
    B.uCtxInterp Γ env p S₁ := by
  induction Γ with
  | nil => trivial
  | cons φ Γ ih =>
    rcases mem_split_of_mem_cast hsub with ⟨hL, hR⟩
    exact ⟨fun q hq ↦ h.1 q (hL q hq), ih (fun q hq ↦ hR q hq) h.2⟩

theorem uCtxPosTypes_map_weaken (B : BaseInterp L M W G)
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (Γ : List (SrcFormula L Δ)) :
    B.uCtxPosTypes (Γ.map (SrcFormula.weaken (σ := σ))) = B.uCtxPosTypes Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

theorem uCtxNegTypes_map_weaken (B : BaseInterp L M W G)
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground} (Γ : List (SrcFormula L Δ)) :
    B.uCtxNegTypes (Γ.map (SrcFormula.weaken (σ := σ))) = B.uCtxNegTypes Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => simp [ih]

theorem uCtxInterp_map_weaken_heq (B : BaseInterp L M W G)
    {Δ : List (FiniteType L.Ground)} {σ : FiniteType L.Ground}
    (Γ : List (SrcFormula L Δ)) (x : M.carrier σ) (env : SrcEnv M Δ)
    (p₁ : TupleVal G (B.uCtxPosTypes (Γ.map (SrcFormula.weaken (σ := σ)))))
    (p₂ : TupleVal G (B.uCtxPosTypes Γ)) (hp : HEq p₁ p₂)
    (s₁ : TupleVal G (starTuple (B.uCtxNegTypes (Γ.map (SrcFormula.weaken (σ := σ))))))
    (s₂ : TupleVal G (starTuple (B.uCtxNegTypes Γ))) (hs : HEq s₁ s₂) :
    B.uCtxInterp (Γ.map (SrcFormula.weaken (σ := σ))) ((x, env) : SrcEnv M (σ :: Δ)) p₁ s₁ ↔
      B.uCtxInterp Γ env p₂ s₂ := by
  induction Γ with
  | nil => cases p₁; cases p₂; cases s₁; cases s₂; rfl
  | cons φ Γ ih =>
    have hφp := B.posTypesF_weaken (σ := σ) φ
    have hΓp := B.uCtxPosTypes_map_weaken (σ := σ) Γ
    have hφn := B.negTypesF_weaken (σ := σ) φ
    have hΓn := B.uCtxNegTypes_map_weaken (σ := σ) Γ
    have hpL := splitLeft_heq_of_heq hφp hΓp hp
    have hpR := splitRight_heq_of_heq hφp hΓp hp
    let s₁' := tCast G
      (starTuple_append (B.negTypesF (φ.weaken (σ := σ)))
        (B.uCtxNegTypes (Γ.map (SrcFormula.weaken (σ := σ))))) s₁
    let s₂' := tCast G (starTuple_append (B.negTypesF φ) (B.uCtxNegTypes Γ)) s₂
    have hs' : HEq s₁' s₂' := (cast_heq _ s₁).trans (hs.trans (cast_heq _ s₂).symm)
    have hsL := splitLeft_heq_of_heq (congrArg starTuple hφn) (congrArg starTuple hΓn) hs'
    have hsR := splitRight_heq_of_heq (congrArg starTuple hφn) (congrArg starTuple hΓn) hs'
    refine and_congr ?_ (ih p₁.splitRight p₂.splitRight hpR s₁'.splitRight s₂'.splitRight hsR)
    constructor
    · intro h q hq
      let q' : TupleVal G (B.negTypesF (φ.weaken (σ := σ))) := tCast G hφn.symm q
      have hq'_heq : HEq q' q := cast_heq _ q
      have hw := (B.uInterp_weaken (σ := σ) φ x env p₁.splitLeft q').mp
        (h q' ((mem_heq_of_heq hφn hq'_heq hsL).mpr hq))
      exact (B.uInterp_heq_iff rfl rfl
        ((cast_heq _ _).trans hpL) ((cast_heq _ _).trans hq'_heq)).mp hw
    · intro h q' hq'
      let q : TupleVal G (B.negTypesF φ) := tCast G hφn q'
      have hq'_heq : HEq q' q := (cast_heq _ q').symm
      refine (B.uInterp_weaken (σ := σ) φ x env p₁.splitLeft q').mpr ?_
      exact (B.uInterp_heq_iff rfl rfl
        ((cast_heq _ _).trans hpL) ((cast_heq _ _).trans hq'_heq)).mpr
        (h q ((mem_heq_of_heq hφn hq'_heq hsL).mp hq'))

/-! ### Per-rule uniform witnessing lemmas (axioms, structural, cut, propositional) -/

theorem witness_ax (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Ax : ∀ {Δ : List (FiniteType L.Ground)}, SrcFormula L Δ → Prop}
    (hB : B.IsSoundBaseInterp I D Ax)
    {Δ : List (FiniteType L.Ground)} {φ : SrcFormula L Δ} (hφ : Ax φ) :
    B.IsUSequentWitnessed I D ([] : List (SrcFormula L Δ)) φ := by
  obtain ⟨t₀, ht₀⟩ := hB hφ
  let t := castFun (B.uCtxPosTypes_nil (Δ := Δ)).symm rfl (ClosedStarTermTuple.constTuple [] t₀)
  refine ⟨StarTermTuple.nil, t, fun env p d _ hd _ ↦ ?_⟩
  simp only [t, applyTuple_eval_castFun, tCast_rfl, ClosedStarTermTuple.eval_constTuple]
  exact ht₀ env d hd

theorem witness_id (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} (φ : SrcFormula L Δ) :
    B.IsUSequentWitnessed I D [φ] φ := by
  let nilT : StarTermTuple C ((B.uCtxPosTypes [φ] ++ B.negTypesF φ).reverseAux [])
      (starTuple (B.uCtxNegTypes ([] : List (SrcFormula L Δ)))) := StarTermTuple.nil
  let s₀ := closedLams
    ((StarTermTuple.varsRevSplitRight (C := C)
      (B.uCtxPosTypes [φ]) (B.negTypesF φ) []).singletonTermTuple.append nilT)
  let s := castFun rfl (B.starTuple_uCtxNegTypes_cons φ []).symm s₀
  let t := castFun (B.uCtxPosTypes_cons φ []).symm rfl
    (ClosedStarTermTuple.projLeftTuple (C := C) (B.posTypesF φ) (B.uCtxPosTypes []))
  refine ⟨s, t, fun env p d _ _ hctx ↦ ?_⟩
  let nilStar : TupleVal G (starTuple (B.uCtxNegTypes ([] : List (SrcFormula L Δ)))) := nilTuple G
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G (B.starTuple_uCtxNegTypes_cons φ []).symm (d.singletonTuple.append nilStar) := by
    simp only [s, s₀, applyTuple_eval_castFun, tCast_rfl, applyTuple_eval_closedLams,
      StarTermTuple.eval_append, StarTermTuple.eval_singletonTermTuple,
      StarTermTuple.eval_varsRevSplitRight]
    rfl
  rw [hs_eval] at hctx
  have hp_eq : (t.eval I).applyTuple p = (tCast G (B.uCtxPosTypes_cons φ []) p).splitLeft := by
    dsimp only [t]; rw [applyTuple_eval_castFun, tCast_rfl]
    conv_lhs =>
      rw [(TupleVal.append_splitLeft_splitRight (tCast G (B.uCtxPosTypes_cons φ []) p)).symm]
    exact ClosedStarTermTuple.eval_projLeftTuple I (B.posTypesF φ) (B.uCtxPosTypes []) _ _
  rw [hp_eq]
  exact (B.uCtxInterp_cons_elim hctx).1 d ((TupleVal.mem_singletonTuple d d).mpr rfl)

theorem witness_weakL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A C_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D Γ C_f) :
    B.IsUSequentWitnessed I D (A :: Γ) C_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  let vΓ := StarTermTuple.varsRevSplit3₂ (C := C)
    (B.posTypesF A) (B.uCtxPosTypes Γ) (B.negTypesF C_f) []
  let vd := StarTermTuple.varsRevSplit3₃ (C := C)
    (B.posTypesF A) (B.uCtxPosTypes Γ) (B.negTypesF C_f) []
  let s₀ := closedLams
    ((StarTermTuple.defaultTermTuple (starTuple (B.negTypesF A))).append
      ((StarTermTuple.ofClosed s₁).applyTermTuple (vΓ.append vd)))
  let s := castFun
    (congrArg (· ++ B.negTypesF C_f) (B.uCtxPosTypes_cons A Γ).symm)
    (B.starTuple_uCtxNegTypes_cons A Γ).symm s₀
  let t := castFun (B.uCtxPosTypes_cons A Γ).symm rfl
    (ClosedStarTermTuple.compTuple t₁
      (ClosedStarTermTuple.projRightTuple (B.posTypesF A) (B.uCtxPosTypes Γ)))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p_sp := tCast G (B.uCtxPosTypes_cons A Γ) p
  let pA := p_sp.splitLeft; let pΓ := p_sp.splitRight
  have hp_sp_eq : p_sp = pA.append pΓ := (TupleVal.append_splitLeft_splitRight p_sp).symm
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G (B.starTuple_uCtxNegTypes_cons A Γ).symm
        ((TupleVal.defaultTuple I.defaultGroundVal (starTuple (B.negTypesF A))).append
          ((s₁.eval I).applyTuple (pΓ.append d))) := by
    simp only [s, s₀, vΓ, vd, applyTuple_eval_castFun,
      tCast_append_left (B.uCtxPosTypes_cons A Γ).symm,
      show tCast G (B.uCtxPosTypes_cons A Γ) p = pA.append pΓ from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_defaultTermTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_varsRevSplit3₂, StarTermTuple.eval_varsRevSplit3₃]
  rw [hs_eval] at hctx
  have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple pΓ := by
    simp only [t, applyTuple_eval_castFun, tCast_rfl,
      show tCast G (B.uCtxPosTypes_cons A Γ) p = pA.append pΓ from hp_sp_eq,
      ClosedStarTermTuple.eval_compTuple, ClosedStarTermTuple.eval_projRightTuple]
  rw [ht_eval]
  exact h₁ env pΓ d (WitDomain.tupleMem_splitRight (tupleMem_cast (B.uCtxPosTypes_cons A Γ) hp))
    hd (B.uCtxInterp_cons_elim hctx).2

theorem witness_contrL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (A :: A :: Γ) B_f) :
    B.IsUSequentWitnessed I D (A :: Γ) B_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP_AA :
      B.posTypesF A ++ (B.posTypesF A ++ B.uCtxPosTypes Γ) = B.uCtxPosTypes (A :: A :: Γ) := rfl
  let uA := StarTermTuple.varsRevSplitLeft (C := C) (B.posTypesF A) (B.uCtxPosTypes Γ) []
  let uΓ := StarTermTuple.varsRevSplitRight (C := C) (B.posTypesF A) (B.uCtxPosTypes Γ) []
  let t := castFun (B.uCtxPosTypes_cons A Γ).symm rfl
    (closedLams ((StarTermTuple.ofClosed t₁).applyTermTuple
      (castTuple hP_AA (uA.append (uA.append uΓ)))))
  let vA := StarTermTuple.varsRevSplit3₁ (C := C)
    (B.posTypesF A) (B.uCtxPosTypes Γ) (B.negTypesF B_f) []
  let vΓ := StarTermTuple.varsRevSplit3₂ (C := C)
    (B.posTypesF A) (B.uCtxPosTypes Γ) (B.negTypesF B_f) []
  let vd := StarTermTuple.varsRevSplit3₃ (C := C)
    (B.posTypesF A) (B.uCtxPosTypes Γ) (B.negTypesF B_f) []
  let s₁_c1 := castTuple (B.starTuple_uCtxNegTypes_cons A (A :: Γ))
    ((StarTermTuple.ofClosed s₁).applyTermTuple
      ((castTuple hP_AA (vA.append (vA.append vΓ))).append vd))
  let s₁_c2 := castTuple (B.starTuple_uCtxNegTypes_cons A Γ) s₁_c1.splitRight
  let s := castFun (congrArg (· ++ B.negTypesF B_f) (B.uCtxPosTypes_cons A Γ).symm)
    (B.starTuple_uCtxNegTypes_cons A Γ).symm
    (closedLams ((s₁_c1.splitLeft.unionTermTuple s₁_c2.splitLeft).append s₁_c2.splitRight))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p_sp := tCast G (B.uCtxPosTypes_cons A Γ) p
  let pA := p_sp.splitLeft; let pΓ := p_sp.splitRight
  have hp_sp_eq : p_sp = pA.append pΓ := (TupleVal.append_splitLeft_splitRight p_sp).symm
  let pAAΓ : TupleVal G (B.uCtxPosTypes (A :: A :: Γ)) :=
    tCast G hP_AA (pA.append (pA.append pΓ))
  let S_all := (s₁.eval I).applyTuple (pAAΓ.append d)
  let S_c1 := tCast G (B.starTuple_uCtxNegTypes_cons A (A :: Γ)) S_all
  let S_c2 := tCast G (B.starTuple_uCtxNegTypes_cons A Γ) S_c1.splitRight
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G (B.starTuple_uCtxNegTypes_cons A Γ).symm
        ((S_c1.splitLeft.unionTuple S_c2.splitLeft).append S_c2.splitRight) := by
    simp only [s, s₁_c2, s₁_c1, S_c2, S_c1, S_all, pAAΓ, vA, vΓ, vd, applyTuple_eval_castFun,
      tCast_append_left (B.uCtxPosTypes_cons A Γ).symm,
      show tCast G (B.uCtxPosTypes_cons A Γ) p = pA.append pΓ from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_unionTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, eval_castTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_varsRevSplit3₁, StarTermTuple.eval_varsRevSplit3₂,
      StarTermTuple.eval_varsRevSplit3₃]
  rw [hs_eval] at hctx
  obtain ⟨hA_union, hΓ⟩ := B.uCtxInterp_cons_elim hctx
  have hAAΓ : B.uCtxInterp (A :: A :: Γ) env pAAΓ S_all := by
    have hS_r : S_all = tCast G (B.starTuple_uCtxNegTypes_cons A (A :: Γ)).symm
        (S_c1.splitLeft.append
          (tCast G (B.starTuple_uCtxNegTypes_cons A Γ).symm
            (S_c2.splitLeft.append S_c2.splitRight))) := by
      rw [TupleVal.append_splitLeft_splitRight, tCast_tCast, tCast_rfl,
        TupleVal.append_splitLeft_splitRight, tCast_tCast, tCast_rfl]
    have hpAAΓ_r : pAAΓ = tCast G (B.uCtxPosTypes_cons A (A :: Γ)).symm
        (pA.append (tCast G (B.uCtxPosTypes_cons A Γ).symm (pA.append pΓ))) :=
      eq_of_heq ((cast_heq _ _).trans
        ((append_heq rfl (B.uCtxPosTypes_cons A Γ).symm HEq.rfl (cast_heq _ _).symm).trans
          (cast_heq _ _).symm))
    rw [hS_r, hpAAΓ_r]
    exact B.uCtxInterp_cons_mk_append (fun q hq ↦ hA_union q (TupleVal.mem_unionTuple_left hq))
      (B.uCtxInterp_cons_mk_append (fun q hq ↦ hA_union q (TupleVal.mem_unionTuple_right hq)) hΓ)
  have hp_sp_mem : D.tupleMem p_sp := tupleMem_cast (B.uCtxPosTypes_cons A Γ) hp
  have hpAAΓ : D.tupleMem pAAΓ :=
    tupleMem_cast hP_AA ((D.tupleMem_append pA (pA.append pΓ)).mpr
      ⟨WitDomain.tupleMem_splitLeft hp_sp_mem,
        (D.tupleMem_append pA pΓ).mpr
          ⟨WitDomain.tupleMem_splitLeft hp_sp_mem, WitDomain.tupleMem_splitRight hp_sp_mem⟩⟩)
  have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple pAAΓ := by
    simp only [t, pAAΓ, uA, uΓ, applyTuple_eval_castFun, tCast_rfl,
      show tCast G (B.uCtxPosTypes_cons A Γ) p = pA.append pΓ from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      eval_castTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_varsRevSplitLeft, StarTermTuple.eval_varsRevSplitRight]
  rw [ht_eval]
  exact h₁ env pAAΓ d hpAAΓ hd hAAΓ

theorem witness_exchL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f C_f : SrcFormula L Δ}
    {Γ₁ Γ₂ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (Γ₁ ++ A :: B_f :: Γ₂) C_f) :
    B.IsUSequentWitnessed I D (Γ₁ ++ B_f :: A :: Γ₂) C_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP_BA : B.uCtxPosTypes (Γ₁ ++ B_f :: A :: Γ₂) =
      B.uCtxPosTypes Γ₁ ++ (B.posTypesF B_f ++ (B.posTypesF A ++ B.uCtxPosTypes Γ₂)) := by
    rw [B.uCtxPosTypes_append]; rfl
  have hP_AB : B.uCtxPosTypes (Γ₁ ++ A :: B_f :: Γ₂) =
      B.uCtxPosTypes Γ₁ ++ (B.posTypesF A ++ (B.posTypesF B_f ++ B.uCtxPosTypes Γ₂)) := by
    rw [B.uCtxPosTypes_append]; rfl
  have hN_BA : starTuple (B.uCtxNegTypes (Γ₁ ++ B_f :: A :: Γ₂)) =
      starTuple (B.uCtxNegTypes Γ₁) ++
        (starTuple (B.negTypesF B_f) ++
          (starTuple (B.negTypesF A) ++ starTuple (B.uCtxNegTypes Γ₂))) := by
    rw [B.uCtxNegTypes_append, starTuple_append, uCtxNegTypes_cons, starTuple_append,
      uCtxNegTypes_cons, starTuple_append]
  have hN_AB : starTuple (B.uCtxNegTypes (Γ₁ ++ A :: B_f :: Γ₂)) =
      starTuple (B.uCtxNegTypes Γ₁) ++
        (starTuple (B.negTypesF A) ++
          (starTuple (B.negTypesF B_f) ++ starTuple (B.uCtxNegTypes Γ₂))) := by
    rw [B.uCtxNegTypes_append, starTuple_append, uCtxNegTypes_cons, starTuple_append,
      uCtxNegTypes_cons, starTuple_append]
  let vp₁ := StarTermTuple.varsRevPrefix (C := C)
    (B.uCtxPosTypes Γ₁ ++ (B.posTypesF B_f ++ (B.posTypesF A ++ B.uCtxPosTypes Γ₂))) []
  let t₀ := closedLams
    ((StarTermTuple.ofClosed t₁).applyTermTuple (castTuple hP_AB.symm (swapMid23 vp₁)))
  let t := castFun hP_BA.symm rfl t₀
  let vp₂ := StarTermTuple.varsRevSplitLeft (C := C)
    (B.uCtxPosTypes Γ₁ ++ (B.posTypesF B_f ++ (B.posTypesF A ++ B.uCtxPosTypes Γ₂)))
    (B.negTypesF C_f) []
  let vd₂ := StarTermTuple.varsRevSplitRight (C := C)
    (B.uCtxPosTypes Γ₁ ++ (B.posTypesF B_f ++ (B.posTypesF A ++ B.uCtxPosTypes Γ₂)))
    (B.negTypesF C_f) []
  let s₁_app := (StarTermTuple.ofClosed s₁).applyTermTuple
    ((castTuple hP_AB.symm (swapMid23 vp₂)).append vd₂)
  let s₀ := closedLams (swapMid23 (castTuple hN_AB s₁_app))
  let s := castFun (congrArg (· ++ B.negTypesF C_f) hP_BA.symm) hN_BA.symm s₀
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p_sp := tCast G hP_BA p
  let p₁ := p_sp.splitLeft; let pB := p_sp.splitRight.splitLeft
  let pA := p_sp.splitRight.splitRight.splitLeft; let p₂ := p_sp.splitRight.splitRight.splitRight
  let p' : TupleVal G (B.uCtxPosTypes (Γ₁ ++ A :: B_f :: Γ₂)) :=
    tCast G hP_AB.symm (p₁.append (pA.append (pB.append p₂)))
  have hp'_mem : D.tupleMem p' := by
    have hp_sp : D.tupleMem p_sp := tupleMem_cast hP_BA hp
    have hr1 := WitDomain.tupleMem_splitRight hp_sp
    have hr2 := WitDomain.tupleMem_splitRight hr1
    refine tupleMem_cast hP_AB.symm
      ((D.tupleMem_append _ _).mpr ⟨WitDomain.tupleMem_splitLeft hp_sp,
        (D.tupleMem_append _ _).mpr ⟨WitDomain.tupleMem_splitLeft hr2,
          (D.tupleMem_append _ _).mpr
            ⟨WitDomain.tupleMem_splitLeft hr1, WitDomain.tupleMem_splitRight hr2⟩⟩⟩)
  let S_ab := (s₁.eval I).applyTuple (p'.append d)
  let S_ab_sp := tCast G hN_AB S_ab
  let S₁ := S_ab_sp.splitLeft; let SA := S_ab_sp.splitRight.splitLeft
  let SB := S_ab_sp.splitRight.splitRight.splitLeft
  let S₂ := S_ab_sp.splitRight.splitRight.splitRight
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G hN_BA.symm (S₁.append (SB.append (SA.append S₂))) := by
    simp only [s, s₀, s₁_app, vp₂, vd₂, S₁, SB, SA, S₂, S_ab_sp, S_ab, p', p₁, pA, pB, p₂, p_sp,
      applyTuple_eval_castFun, tCast_append_left hP_BA.symm, applyTuple_eval_closedLams,
      eval_swapMid23, eval_castTuple, StarTermTuple.eval_applyTermTuple,
        StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_append, StarTermTuple.eval_varsRevSplitLeft,
      StarTermTuple.eval_varsRevSplitRight]
  let p_BAΓ₂ : TupleVal G (B.uCtxPosTypes (B_f :: A :: Γ₂)) :=
    tCast G (B.uCtxPosTypes_cons B_f (A :: Γ₂)).symm
      (pB.append (tCast G (B.uCtxPosTypes_cons A Γ₂).symm (pA.append p₂)))
  let S_BAΓ₂ : TupleVal G (starTuple (B.uCtxNegTypes (B_f :: A :: Γ₂))) :=
    tCast G (B.starTuple_uCtxNegTypes_cons B_f (A :: Γ₂)).symm
      (SB.append (tCast G (B.starTuple_uCtxNegTypes_cons A Γ₂).symm (SA.append S₂)))
  have hN_split_BA :
      starTuple (B.uCtxNegTypes Γ₁) ++ starTuple (B.uCtxNegTypes (B_f :: A :: Γ₂)) =
        starTuple (B.uCtxNegTypes (Γ₁ ++ B_f :: A :: Γ₂)) := by
    rw [B.uCtxNegTypes_append, starTuple_append]
  have hctx_ba : B.uCtxInterp (Γ₁ ++ B_f :: A :: Γ₂) env
      (tCast G (B.uCtxPosTypes_append Γ₁ (B_f :: A :: Γ₂)).symm (p₁.append p_BAΓ₂))
      (tCast G hN_split_BA (S₁.append S_BAΓ₂)) := by
    refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hctx
    · have hp_sp_eq : p_sp = p₁.append (pB.append (pA.append p₂)) := by
        dsimp only [p₁, pB, pA, p₂]
        rw [TupleVal.append_splitLeft_splitRight, TupleVal.append_splitLeft_splitRight,
          TupleVal.append_splitLeft_splitRight]
      refine (cast_heq _ p).symm.trans
        ((heq_of_eq hp_sp_eq).trans (HEq.trans ?_ (cast_heq _ _).symm))
      exact append_heq rfl rfl HEq.rfl (HEq.trans
        (append_heq rfl (B.uCtxPosTypes_cons A Γ₂).symm HEq.rfl (cast_heq _ _).symm)
        (cast_heq _ _).symm)
    · rw [hs_eval]
      refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      refine append_heq rfl ?_ HEq.rfl ?_
      · rw [B.starTuple_uCtxNegTypes_cons, B.starTuple_uCtxNegTypes_cons]
      · exact HEq.trans
          (append_heq rfl (B.starTuple_uCtxNegTypes_cons A Γ₂).symm HEq.rfl (cast_heq _ _).symm)
          (cast_heq _ _).symm
  obtain ⟨hΓ₁, hBAΓ₂⟩ :=
    (B.uCtxInterp_append Γ₁ (B_f :: A :: Γ₂) env p₁ p_BAΓ₂ S₁ S_BAΓ₂).mp hctx_ba
  obtain ⟨hB_int, hAΓ₂⟩ := B.uCtxInterp_cons_elim_append hBAΓ₂
  obtain ⟨hA_int, hΓ₂⟩ := B.uCtxInterp_cons_elim_append hAΓ₂
  let p_ABΓ₂ : TupleVal G (B.uCtxPosTypes (A :: B_f :: Γ₂)) :=
    tCast G (B.uCtxPosTypes_cons A (B_f :: Γ₂)).symm
      (pA.append (tCast G (B.uCtxPosTypes_cons B_f Γ₂).symm (pB.append p₂)))
  let S_ABΓ₂ : TupleVal G (starTuple (B.uCtxNegTypes (A :: B_f :: Γ₂))) :=
    tCast G (B.starTuple_uCtxNegTypes_cons A (B_f :: Γ₂)).symm
      (SA.append (tCast G (B.starTuple_uCtxNegTypes_cons B_f Γ₂).symm (SB.append S₂)))
  have hN_split_AB :
      starTuple (B.uCtxNegTypes Γ₁) ++ starTuple (B.uCtxNegTypes (A :: B_f :: Γ₂)) =
        starTuple (B.uCtxNegTypes (Γ₁ ++ A :: B_f :: Γ₂)) := by
    rw [B.uCtxNegTypes_append, starTuple_append]
  have hctx_ab : B.uCtxInterp (Γ₁ ++ A :: B_f :: Γ₂) env p' S_ab := by
    have hcomb := (B.uCtxInterp_append Γ₁ (A :: B_f :: Γ₂) env p₁ p_ABΓ₂ S₁ S_ABΓ₂).mpr
      ⟨hΓ₁, B.uCtxInterp_cons_mk_append hA_int (B.uCtxInterp_cons_mk_append hB_int hΓ₂)⟩
    refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hcomb
    · refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      exact append_heq rfl rfl HEq.rfl
        ((cast_heq _ _).trans (append_heq rfl (B.uCtxPosTypes_cons B_f Γ₂) HEq.rfl (cast_heq _ _)))
    · have hs_sp_eq : S_ab_sp = S₁.append (SA.append (SB.append S₂)) := by
        dsimp only [S₁, SA, SB, S₂]
        rw [TupleVal.append_splitLeft_splitRight, TupleVal.append_splitLeft_splitRight,
          TupleVal.append_splitLeft_splitRight]
      refine (cast_heq _ _).trans
        (HEq.trans ?_ ((heq_of_eq hs_sp_eq).symm.trans (cast_heq _ S_ab)))
      refine append_heq rfl ?_ HEq.rfl ?_
      · rw [B.starTuple_uCtxNegTypes_cons, B.starTuple_uCtxNegTypes_cons]
      · exact (cast_heq _ _).trans
          (append_heq rfl (B.starTuple_uCtxNegTypes_cons B_f Γ₂) HEq.rfl (cast_heq _ _))
  have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple p' := by
    simp only [t, t₀, vp₁, p', p₁, pA, pB, p₂, p_sp, applyTuple_eval_castFun, tCast_rfl,
      applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      eval_castTuple, eval_swapMid23, StarTermTuple.eval_varsRevPrefix]
  rw [ht_eval]
  exact h₁ env p' d hp'_mem hd hctx_ab

theorem witness_cut (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {B_f C_f : SrcFormula L Δ}
    {Γ Γ' : List (SrcFormula L Δ)}
    (ih₁ : B.IsUSequentWitnessed I D Γ B_f)
    (ih₂ : B.IsUSequentWitnessed I D (B_f :: Γ') C_f) :
    B.IsUSequentWitnessed I D (Γ ++ Γ') C_f := by
  rcases ih₁ with ⟨s₁, t₁, h₁⟩
  rcases ih₂ with ⟨s₂, t₂, h₂⟩
  let uΓ := StarTermTuple.varsRevSplitLeft (C := C) (B.uCtxPosTypes Γ) (B.uCtxPosTypes Γ') []
  let uΓ' := StarTermTuple.varsRevSplitRight (C := C) (B.uCtxPosTypes Γ) (B.uCtxPosTypes Γ') []
  let t := castFun (B.uCtxPosTypes_append Γ Γ').symm rfl (closedLams
    ((StarTermTuple.ofClosed t₂).applyTermTuple (castTuple (B.uCtxPosTypes_cons B_f Γ').symm
      (((StarTermTuple.ofClosed t₁).applyTermTuple uΓ).append uΓ'))))
  let Θ₂ := ((B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ') ++ B.negTypesF C_f).reverseAux []
  let vΓ := StarTermTuple.varsRevSplit3₁ (C := C)
    (B.uCtxPosTypes Γ) (B.uCtxPosTypes Γ') (B.negTypesF C_f) []
  let vΓ' := StarTermTuple.varsRevSplit3₂ (C := C)
    (B.uCtxPosTypes Γ) (B.uCtxPosTypes Γ') (B.negTypesF C_f) []
  let vd := StarTermTuple.varsRevSplit3₃ (C := C)
    (B.uCtxPosTypes Γ) (B.uCtxPosTypes Γ') (B.negTypesF C_f) []
  let s₂_cast := castTuple (B.starTuple_uCtxNegTypes_cons B_f Γ')
    ((StarTermTuple.ofClosed s₂).applyTermTuple
      ((castTuple (B.uCtxPosTypes_cons B_f Γ').symm
        (((StarTermTuple.ofClosed t₁).applyTermTuple vΓ).append vΓ')).append vd))
  let vy := StarTermTuple.varsRevPrefix (C := C) (B.negTypesF B_f) Θ₂
  let fn_s₁ := StarTermTuple.lamsTuple
    ((StarTermTuple.ofClosed s₁).applyTermTuple ((vΓ.weakenRev (B.negTypesF B_f)).append vy))
  have hN_eq : starTuple (B.uCtxNegTypes Γ) ++ starTuple (B.uCtxNegTypes Γ') =
      starTuple (B.uCtxNegTypes (Γ ++ Γ')) := by
    rw [B.uCtxNegTypes_append, starTuple_append]
  let s := castFun (congrArg (· ++ B.negTypesF C_f) (B.uCtxPosTypes_append Γ Γ').symm) hN_eq
    (closedLams ((s₂_cast.splitLeft.biUnionTermTuple fn_s₁).append s₂_cast.splitRight))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p_sp := tCast G (B.uCtxPosTypes_append Γ Γ') p
  let pΓ := p_sp.splitLeft; let pΓ' := p_sp.splitRight
  have hp_sp_eq : p_sp = pΓ.append pΓ' := (TupleVal.append_splitLeft_splitRight p_sp).symm
  have hp_sp_mem : D.tupleMem p_sp := tupleMem_cast (B.uCtxPosTypes_append Γ Γ') hp
  have hpΓ : D.tupleMem pΓ := WitDomain.tupleMem_splitLeft hp_sp_mem
  have hpΓ' : D.tupleMem pΓ' := WitDomain.tupleMem_splitRight hp_sp_mem
  let bVal := (t₁.eval I).applyTuple pΓ
  have hbVal : D.tupleMem bVal := tupleMem_applyTuple_closed D t₁ hpΓ
  let pBΓ' : TupleVal G (B.uCtxPosTypes (B_f :: Γ')) :=
    tCast G (B.uCtxPosTypes_cons B_f Γ').symm (bVal.append pΓ')
  let S₂_all := (s₂.eval I).applyTuple (pBΓ'.append d)
  let S₂_sp := tCast G (B.starTuple_uCtxNegTypes_cons B_f Γ') S₂_all
  let SB := S₂_sp.splitLeft; let SΓ' := S₂_sp.splitRight
  let env₂ := ((pΓ.append pΓ').append d).appendRev (nilTuple G)
  let fnVal := fn_s₁.eval I env₂
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G hN_eq ((SB.biUnionTuple fnVal).append SΓ') := by
    simp only [s, s₂_cast, S₂_all, S₂_sp, SB, SΓ', pBΓ', bVal, fnVal, env₂, vΓ, vΓ', vd,
      applyTuple_eval_castFun, tCast_append_left (B.uCtxPosTypes_append Γ Γ').symm,
      show tCast G (B.uCtxPosTypes_append Γ Γ') p = pΓ.append pΓ' from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_biUnionTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, eval_castTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_varsRevSplit3₁, StarTermTuple.eval_varsRevSplit3₂,
      StarTermTuple.eval_varsRevSplit3₃]
  rw [hs_eval, eq_tCast_symm_split (B.uCtxPosTypes_append Γ Γ') p] at hctx
  obtain ⟨hΓ, hΓ'⟩ := (B.uCtxInterp_append Γ Γ' env pΓ pΓ' (SB.biUnionTuple fnVal) SΓ').mp hctx
  have hpBΓ' : D.tupleMem pBΓ' :=
    tupleMem_cast (B.uCtxPosTypes_cons B_f Γ').symm ((D.tupleMem_append bVal pΓ').mpr ⟨hbVal, hpΓ'⟩)
  have hSB_mem : D.tupleMem SB :=
    WitDomain.tupleMem_splitLeft (tupleMem_cast (B.starTuple_uCtxNegTypes_cons B_f Γ')
      (tupleMem_applyTuple_closed D s₂ ((D.tupleMem_append pBΓ' d).mpr ⟨hpBΓ', hd⟩)))
  have hBΓ' : B.uCtxInterp (B_f :: Γ') env pBΓ' S₂_all := by
    rw [eq_tCast_symm_split (B.starTuple_uCtxNegTypes_cons B_f Γ') S₂_all]
    refine B.uCtxInterp_cons_mk_append (fun y hy ↦ ?_) hΓ'
    have hfn_y : fnVal.applyTuple y = (s₁.eval I).applyTuple (pΓ.append y) := by
      simp only [fnVal, fn_s₁, env₂, vy, vΓ, Θ₂, StarTermTuple.eval_lamsTuple,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed, StarTermTuple.eval_append,
        StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix,
        StarTermTuple.eval_varsRevSplit3₁]
    have hΓ_y : B.uCtxInterp Γ env pΓ ((s₁.eval I).applyTuple (pΓ.append y)) := by
      refine B.uCtxInterp_mono (fun q hq ↦ ?_) hΓ
      rw [← hfn_y] at hq
      exact TupleVal.mem_biUnionTuple_of_mem hy hq
    exact h₁ env pΓ y hpΓ (WitDomain.tupleMem_of_mem hSB_mem hy) hΓ_y
  have ht_eval : (t.eval I).applyTuple p = (t₂.eval I).applyTuple pBΓ' := by
    simp only [t, pBΓ', bVal, uΓ, uΓ', applyTuple_eval_castFun, tCast_rfl,
      show tCast G (B.uCtxPosTypes_append Γ Γ') p = pΓ.append pΓ' from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      eval_castTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_varsRevSplitLeft, StarTermTuple.eval_varsRevSplitRight]
  rw [ht_eval]
  exact h₂ env pBΓ' d hpBΓ' hd hBΓ'

theorem witness_botL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} (C_f : SrcFormula L Δ) :
    B.IsUSequentWitnessed I D [.bot] C_f := by
  have hP : ([] : List (StarType W)) = B.uCtxPosTypes ([.bot] : List (SrcFormula L Δ)) := rfl
  let t : ClosedStarTermTuple C (funTuple (B.uCtxPosTypes [.bot]) (B.posTypesF C_f)) :=
    castFun hP rfl
      (ClosedStarTermTuple.constTuple [] (StarTermTuple.defaultTermTuple (B.posTypesF C_f)))
  refine ⟨StarTermTuple.nil, t, fun _ _ _ _ _ hctx ↦ ?_⟩
  rw [B.uCtxInterp_cons'] at hctx
  exact False.elim (hctx.1 (nilTuple G) trivial)

theorem witness_andL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f C_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (isLeft : Bool)
    (ih : B.IsUSequentWitnessed I D (cond isLeft A B_f :: Γ) C_f) :
    B.IsUSequentWitnessed I D (.and A B_f :: Γ) C_f := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  let u₁ := StarTermTuple.varsRevSplit3₁ (C := C)
    (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ) []
  let u₂ := StarTermTuple.varsRevSplit3₂ (C := C)
    (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ) []
  let uΓ := StarTermTuple.varsRevSplit3₃ (C := C)
    (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ) []
  let v₁ := varsRevSplit4₁ (C := C) (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ)
    (B.negTypesF C_f) []
  let v₂ := varsRevSplit4₂ (C := C) (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ)
    (B.negTypesF C_f) []
  let vΓ := varsRevSplit4₃ (C := C) (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ)
    (B.negTypesF C_f) []
  let vd := varsRevSplit4₄ (C := C) (B.posTypesF A) (B.posTypesF B_f) (B.uCtxPosTypes Γ)
    (B.negTypesF C_f) []
  have hP_and : (B.posTypesF A ++ B.posTypesF B_f) ++ B.uCtxPosTypes Γ =
      B.uCtxPosTypes (.and A B_f :: Γ) := by rw [B.uCtxPosTypes_cons, B.posTypesF_and]
  have hN_and : starTuple (B.negTypesF A) ++ starTuple (B.negTypesF B_f) =
      starTuple (B.negTypesF (.and A B_f)) := by rw [B.negTypesF_and, starTuple_append]
  have hN_eq : (starTuple (B.negTypesF A) ++ starTuple (B.negTypesF B_f)) ++
      starTuple (B.uCtxNegTypes Γ) = starTuple (B.uCtxNegTypes (.and A B_f :: Γ)) := by
    rw [B.starTuple_uCtxNegTypes_cons, hN_and]
  cases isLeft with
  | true =>
    let t := castFun hP_and rfl (closedLams ((StarTermTuple.ofClosed t₁).applyTermTuple
      (castTuple (B.uCtxPosTypes_cons A Γ).symm (u₁.append uΓ))))
    let s₁_c := castTuple (B.starTuple_uCtxNegTypes_cons A Γ)
      ((StarTermTuple.ofClosed s₁).applyTermTuple
        ((castTuple (B.uCtxPosTypes_cons A Γ).symm (v₁.append vΓ)).append vd))
    let s := castFun (congrArg (· ++ B.negTypesF C_f) hP_and) hN_eq (closedLams
      ((s₁_c.splitLeft.append (StarTermTuple.defaultTermTuple (starTuple (B.negTypesF B_f)))).append
        s₁_c.splitRight))
    refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
    let p_sp := tCast G hP_and.symm p
    let pA := p_sp.splitLeft.splitLeft; let pB := p_sp.splitLeft.splitRight
    let pΓ := p_sp.splitRight
    have hp_sp_eq : p_sp = (pA.append pB).append pΓ := by
      dsimp only [pA, pB, pΓ]
      rw [TupleVal.append_splitLeft_splitRight, TupleVal.append_splitLeft_splitRight]
    let pAΓ : TupleVal G (B.uCtxPosTypes (A :: Γ)) :=
      tCast G (B.uCtxPosTypes_cons A Γ).symm (pA.append pΓ)
    let S₁_all := (s₁.eval I).applyTuple (pAΓ.append d)
    let S₁_c := tCast G (B.starTuple_uCtxNegTypes_cons A Γ) S₁_all
    let S_def := TupleVal.defaultTuple I.defaultGroundVal (starTuple (B.negTypesF B_f))
    have hs_eval : ((s.eval I).applyTuple (p.append d)) =
        tCast G hN_eq ((S₁_c.splitLeft.append S_def).append S₁_c.splitRight) := by
      simp only [s, s₁_c, S₁_all, S₁_c, S_def, pAΓ, v₁, vΓ, vd, applyTuple_eval_castFun,
        tCast_append_left hP_and, show tCast G hP_and.symm p =
          (pA.append pB).append pΓ from hp_sp_eq,
        applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_splitLeft,
        StarTermTuple.eval_splitRight, eval_castTuple, StarTermTuple.eval_defaultTermTuple,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
        eval_varsRevSplit4₁, eval_varsRevSplit4₃, eval_varsRevSplit4₄]
    have hctx' : B.uCtxInterp (.and A B_f :: Γ) env
        (tCast G (B.uCtxPosTypes_cons (.and A B_f) Γ).symm
          ((tCast G (B.posTypesF_and A B_f).symm (pA.append pB)).append pΓ))
        (tCast G (B.starTuple_uCtxNegTypes_cons (.and A B_f) Γ).symm
          ((tCast G hN_and (S₁_c.splitLeft.append S_def)).append S₁_c.splitRight)) := by
      refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hctx
      · refine (cast_heq _ p).symm.trans ((heq_of_eq hp_sp_eq).trans ?_)
        exact (append_heq (B.posTypesF_and A B_f).symm rfl (cast_heq _ _).symm HEq.rfl).trans
          (cast_heq _ _).symm
      · rw [hs_eval]
        exact (cast_heq _ _).trans
          ((append_heq hN_and rfl (cast_heq _ _).symm HEq.rfl).trans (cast_heq _ _).symm)
    obtain ⟨h_and, hΓ⟩ := B.uCtxInterp_cons_elim_append hctx'
    have hAΓ : B.uCtxInterp (A :: Γ) env pAΓ S₁_all := by
      rw [eq_tCast_symm_split (B.starTuple_uCtxNegTypes_cons A Γ) S₁_all]
      refine B.uCtxInterp_cons_mk_append (fun qA hqA ↦ ?_) hΓ
      obtain ⟨qB, hqB⟩ := TupleVal.exists_mem S_def
      have hand := h_and (tCast G (B.negTypesF_and A B_f).symm (qA.append qB))
        ((mem_tCast_append (B.negTypesF_and A B_f).symm hN_and qA qB _ _).mpr ⟨hqA, hqB⟩)
      rw [B.uInterp_and', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl,
        TupleVal.splitLeft_append, TupleVal.splitLeft_append] at hand
      exact hand.1
    have hp_sp_mem : D.tupleMem p_sp := tupleMem_cast hP_and.symm hp
    have hpAΓ : D.tupleMem pAΓ :=
      tupleMem_cast (B.uCtxPosTypes_cons A Γ).symm ((D.tupleMem_append pA pΓ).mpr
        ⟨WitDomain.tupleMem_splitLeft (WitDomain.tupleMem_splitLeft hp_sp_mem),
          WitDomain.tupleMem_splitRight hp_sp_mem⟩)
    have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple pAΓ := by
      simp only [t, pAΓ, u₁, uΓ, applyTuple_eval_castFun, tCast_rfl,
        show tCast G hP_and.symm p = (pA.append pB).append pΓ from hp_sp_eq,
        applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
        eval_castTuple, StarTermTuple.eval_append,
        StarTermTuple.eval_varsRevSplit3₁, StarTermTuple.eval_varsRevSplit3₃]
    rw [ht_eval]; exact h₁ env pAΓ d hpAΓ hd hAΓ
  | false =>
    let t := castFun hP_and rfl (closedLams ((StarTermTuple.ofClosed t₁).applyTermTuple
      (castTuple (B.uCtxPosTypes_cons B_f Γ).symm (u₂.append uΓ))))
    let s₁_c := castTuple (B.starTuple_uCtxNegTypes_cons B_f Γ)
      ((StarTermTuple.ofClosed s₁).applyTermTuple
        ((castTuple (B.uCtxPosTypes_cons B_f Γ).symm (v₂.append vΓ)).append vd))
    let s := castFun (congrArg (· ++ B.negTypesF C_f) hP_and) hN_eq (closedLams
      (((StarTermTuple.defaultTermTuple (starTuple (B.negTypesF A))).append s₁_c.splitLeft).append
        s₁_c.splitRight))
    refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
    let p_sp := tCast G hP_and.symm p
    let pA := p_sp.splitLeft.splitLeft; let pB := p_sp.splitLeft.splitRight
    let pΓ := p_sp.splitRight
    have hp_sp_eq : p_sp = (pA.append pB).append pΓ := by
      dsimp only [pA, pB, pΓ]
      rw [TupleVal.append_splitLeft_splitRight, TupleVal.append_splitLeft_splitRight]
    let pBΓ : TupleVal G (B.uCtxPosTypes (B_f :: Γ)) :=
      tCast G (B.uCtxPosTypes_cons B_f Γ).symm (pB.append pΓ)
    let S₁_all := (s₁.eval I).applyTuple (pBΓ.append d)
    let S₁_c := tCast G (B.starTuple_uCtxNegTypes_cons B_f Γ) S₁_all
    let S_def := TupleVal.defaultTuple I.defaultGroundVal (starTuple (B.negTypesF A))
    have hs_eval : ((s.eval I).applyTuple (p.append d)) =
        tCast G hN_eq ((S_def.append S₁_c.splitLeft).append S₁_c.splitRight) := by
      simp only [s, s₁_c, S₁_all, S₁_c, S_def, pBΓ, v₂, vΓ, vd, applyTuple_eval_castFun,
        tCast_append_left hP_and, show tCast G hP_and.symm p =
          (pA.append pB).append pΓ from hp_sp_eq,
        applyTuple_eval_closedLams, StarTermTuple.eval_append, StarTermTuple.eval_splitLeft,
        StarTermTuple.eval_splitRight, eval_castTuple, StarTermTuple.eval_defaultTermTuple,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
        eval_varsRevSplit4₂, eval_varsRevSplit4₃, eval_varsRevSplit4₄]
    have hctx' : B.uCtxInterp (.and A B_f :: Γ) env
        (tCast G (B.uCtxPosTypes_cons (.and A B_f) Γ).symm
          ((tCast G (B.posTypesF_and A B_f).symm (pA.append pB)).append pΓ))
        (tCast G (B.starTuple_uCtxNegTypes_cons (.and A B_f) Γ).symm
          ((tCast G hN_and (S_def.append S₁_c.splitLeft)).append S₁_c.splitRight)) := by
      refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hctx
      · refine (cast_heq _ p).symm.trans ((heq_of_eq hp_sp_eq).trans ?_)
        exact (append_heq (B.posTypesF_and A B_f).symm rfl (cast_heq _ _).symm HEq.rfl).trans
          (cast_heq _ _).symm
      · rw [hs_eval]
        exact (cast_heq _ _).trans
          ((append_heq hN_and rfl (cast_heq _ _).symm HEq.rfl).trans (cast_heq _ _).symm)
    obtain ⟨h_and, hΓ⟩ := B.uCtxInterp_cons_elim_append hctx'
    have hBΓ : B.uCtxInterp (B_f :: Γ) env pBΓ S₁_all := by
      rw [eq_tCast_symm_split (B.starTuple_uCtxNegTypes_cons B_f Γ) S₁_all]
      refine B.uCtxInterp_cons_mk_append (fun qB hqB ↦ ?_) hΓ
      obtain ⟨qA, hqA⟩ := TupleVal.exists_mem S_def
      have hand := h_and (tCast G (B.negTypesF_and A B_f).symm (qA.append qB))
        ((mem_tCast_append (B.negTypesF_and A B_f).symm hN_and qA qB _ _).mpr ⟨hqA, hqB⟩)
      rw [B.uInterp_and', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl,
        TupleVal.splitRight_append, TupleVal.splitRight_append] at hand
      exact hand.2
    have hp_sp_mem : D.tupleMem p_sp := tupleMem_cast hP_and.symm hp
    have hpBΓ : D.tupleMem pBΓ :=
      tupleMem_cast (B.uCtxPosTypes_cons B_f Γ).symm ((D.tupleMem_append pB pΓ).mpr
        ⟨WitDomain.tupleMem_splitRight (WitDomain.tupleMem_splitLeft hp_sp_mem),
          WitDomain.tupleMem_splitRight hp_sp_mem⟩)
    have ht_eval : (t.eval I).applyTuple p = (t₁.eval I).applyTuple pBΓ := by
      simp only [t, pBΓ, u₂, uΓ, applyTuple_eval_castFun, tCast_rfl,
        show tCast G hP_and.symm p = (pA.append pB).append pΓ from hp_sp_eq,
        applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
        eval_castTuple, StarTermTuple.eval_append,
        StarTermTuple.eval_varsRevSplit3₂, StarTermTuple.eval_varsRevSplit3₃]
    rw [ht_eval]; exact h₁ env pBΓ d hpBΓ hd hBΓ

/-- First left conjunction witnessing rule. -/
theorem witness_andL₁ (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f C_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (A :: Γ) C_f) :
    B.IsUSequentWitnessed I D (.and A B_f :: Γ) C_f :=
  B.witness_andL true ih

/-- Second left conjunction witnessing rule. -/
theorem witness_andL₂ (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f C_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (B_f :: Γ) C_f) :
    B.IsUSequentWitnessed I D (.and A B_f :: Γ) C_f :=
  B.witness_andL false ih

theorem witness_andR (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih₁ : B.IsUSequentWitnessed I D Γ A)
    (ih₂ : B.IsUSequentWitnessed I D Γ B_f) :
    B.IsUSequentWitnessed I D Γ (.and A B_f) := by
  rcases ih₁ with ⟨s₁, t₁, h₁⟩
  rcases ih₂ with ⟨s₂, t₂, h₂⟩
  have hdom_eq : (B.uCtxPosTypes Γ ++ B.negTypesF A) ++ B.negTypesF B_f =
      B.uCtxPosTypes Γ ++ B.negTypesF (.and A B_f) := by rw [List.append_assoc, B.negTypesF_and]
  let vp := StarTermTuple.varsRevPrefix (C := C) (B.uCtxPosTypes Γ) []
  let t := castFun rfl (B.posTypesF_and A B_f).symm (closedLams
    (((StarTermTuple.ofClosed t₁).applyTermTuple vp).append
      ((StarTermTuple.ofClosed t₂).applyTermTuple vp)))
  let wp := StarTermTuple.varsRevSplit3₁ (C := C)
    (B.uCtxPosTypes Γ) (B.negTypesF A) (B.negTypesF B_f) []
  let wdA := StarTermTuple.varsRevSplit3₂ (C := C)
    (B.uCtxPosTypes Γ) (B.negTypesF A) (B.negTypesF B_f) []
  let wdB := StarTermTuple.varsRevSplit3₃ (C := C)
    (B.uCtxPosTypes Γ) (B.negTypesF A) (B.negTypesF B_f) []
  let s := castFun hdom_eq rfl (closedLams
    (((StarTermTuple.ofClosed s₁).applyTermTuple (wp.append wdA)).unionTermTuple
      ((StarTermTuple.ofClosed s₂).applyTermTuple (wp.append wdB))))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let d_sp := tCast G (B.negTypesF_and A B_f) d
  let dA := d_sp.splitLeft; let dB := d_sp.splitRight
  let S₁ := (s₁.eval I).applyTuple (p.append dA)
  let S₂ := (s₂.eval I).applyTuple (p.append dB)
  have hs_eval : ((s.eval I).applyTuple (p.append d)) = S₁.unionTuple S₂ := by
    have hdom_val : tCast G hdom_eq.symm (p.append d) = (p.append dA).append dB := by
      have hd_sp_eq : d_sp = dA.append dB := (TupleVal.append_splitLeft_splitRight d_sp).symm
      exact eq_of_heq ((cast_heq _ _).trans ((append_heq rfl (B.negTypesF_and A B_f) HEq.rfl
        ((cast_heq _ d).symm.trans (heq_of_eq hd_sp_eq))).trans (append_assoc_heq p dA dB)))
    simp only [s, S₁, S₂, wp, wdA, wdB, applyTuple_eval_castFun, tCast_rfl, hdom_val,
      applyTuple_eval_closedLams, StarTermTuple.eval_unionTermTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed, StarTermTuple.eval_append,
      StarTermTuple.eval_varsRevSplit3₁, StarTermTuple.eval_varsRevSplit3₂,
      StarTermTuple.eval_varsRevSplit3₃]
  rw [hs_eval] at hctx
  have ht_eval : (t.eval I).applyTuple p = tCast G (B.posTypesF_and A B_f).symm
      (((t₁.eval I).applyTuple p).append ((t₂.eval I).applyTuple p)) := by
    simp only [t, vp, applyTuple_eval_castFun, tCast_rfl, applyTuple_eval_closedLams,
      StarTermTuple.eval_append, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_varsRevPrefix]
  rw [B.uInterp_and', ht_eval, tCast_tCast, tCast_rfl,
    TupleVal.splitLeft_append, TupleVal.splitRight_append]
  have hd_sp_mem : D.tupleMem d_sp := tupleMem_cast (B.negTypesF_and A B_f) hd
  exact ⟨h₁ env p dA hp (WitDomain.tupleMem_splitLeft hd_sp_mem)
      (B.uCtxInterp_mono (fun _ hq ↦ TupleVal.mem_unionTuple_left hq) hctx),
    h₂ env p dB hp (WitDomain.tupleMem_splitRight hd_sp_mem)
      (B.uCtxInterp_mono (fun _ hq ↦ TupleVal.mem_unionTuple_right hq) hctx)⟩

theorem witness_impL (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f C_f : SrcFormula L Δ}
    {Γ Γ' : List (SrcFormula L Δ)}
    (ih₁ : B.IsUSequentWitnessed I D Γ A)
    (ih₂ : B.IsUSequentWitnessed I D (B_f :: Γ') C_f) :
    B.IsUSequentWitnessed I D (.imp A B_f :: (Γ ++ Γ')) C_f := by
  rcases ih₁ with ⟨s₁, t₁, h₁⟩
  rcases ih₂ with ⟨s₂, t₂, h₂⟩
  let P_imp := funTuple (B.posTypesF A) (B.posTypesF B_f) ++
    funTuple (B.posTypesF A ++ B.negTypesF B_f) (starTuple (B.negTypesF A))
  have hP_imp : B.posTypesF (.imp A B_f) = P_imp := B.posTypesF_imp A B_f
  have hP_ctx : B.uCtxPosTypes (.imp A B_f :: (Γ ++ Γ')) =
      P_imp ++ (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ') := by
    rw [B.uCtxPosTypes_cons, hP_imp, B.uCtxPosTypes_append]
  have hN_imp_star : starTuple (B.posTypesF A) ++ starTuple (B.negTypesF B_f) =
      starTuple (B.negTypesF (.imp A B_f)) := by rw [B.negTypesF_imp, starTuple_append]
  have hN_ctx : starTuple (B.uCtxNegTypes (.imp A B_f :: (Γ ++ Γ'))) =
      (starTuple (B.posTypesF A) ++ starTuple (B.negTypesF B_f)) ++
        (starTuple (B.uCtxNegTypes Γ) ++ starTuple (B.uCtxNegTypes Γ')) := by
    rw [B.starTuple_uCtxNegTypes_cons, hN_imp_star, B.uCtxNegTypes_append, starTuple_append]
  let uf := (StarTermTuple.varsRevSplitLeft (C := C)
    P_imp (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ') []).splitLeft
  let uΓ := (StarTermTuple.varsRevSplitRight (C := C)
    P_imp (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ') []).splitLeft
  let uΓ' := (StarTermTuple.varsRevSplitRight (C := C)
    P_imp (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ') []).splitRight
  let ubTerm := uf.applyTermTuple ((StarTermTuple.ofClosed t₁).applyTermTuple uΓ)
  let t := castFun hP_ctx.symm rfl (closedLams ((StarTermTuple.ofClosed t₂).applyTermTuple
    (castTuple (B.uCtxPosTypes_cons B_f Γ').symm (ubTerm.append uΓ'))))
  let Θ₂ := ((P_imp ++ (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ')) ++ B.negTypesF C_f).reverseAux []
  let vp₂ := StarTermTuple.varsRevSplitLeft (C := C)
    (P_imp ++ (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ')) (B.negTypesF C_f) []
  let vd₂ := StarTermTuple.varsRevSplitRight (C := C)
    (P_imp ++ (B.uCtxPosTypes Γ ++ B.uCtxPosTypes Γ')) (B.negTypesF C_f) []
  let vaTerm := (StarTermTuple.ofClosed t₁).applyTermTuple vp₂.splitRight.splitLeft
  let vbTerm := vp₂.splitLeft.splitLeft.applyTermTuple vaTerm
  let s₂_c := castTuple (B.starTuple_uCtxNegTypes_cons B_f Γ')
    ((StarTermTuple.ofClosed s₂).applyTermTuple
      ((castTuple (B.uCtxPosTypes_cons B_f Γ').symm
        (vbTerm.append vp₂.splitRight.splitRight)).append vd₂))
  let Θ₃ := (B.negTypesF B_f).reverseAux Θ₂
  let vdB := StarTermTuple.varsRevPrefix (C := C) (B.negTypesF B_f) Θ₂
  let vpb := StarTermTuple.varsRevPrefix (C := C) (B.negTypesF A) Θ₃
  let inner_fn := StarTermTuple.lamsTuple ((StarTermTuple.ofClosed s₁).applyTermTuple
    (((vp₂.splitRight.splitLeft.weakenRev (B.negTypesF B_f)).weakenRev (B.negTypesF A)).append vpb))
  let g_dB := (vp₂.splitLeft.splitRight.weakenRev (B.negTypesF B_f)).applyTermTuple
    ((vaTerm.weakenRev (B.negTypesF B_f)).append vdB)
  let outer_fn := StarTermTuple.lamsTuple (g_dB.biUnionTermTuple inner_fn)
  let s := castFun (congrArg (· ++ B.negTypesF C_f) hP_ctx.symm) hN_ctx.symm (closedLams
    (((vaTerm.singletonTermTuple).append s₂_c.splitLeft).append
      ((s₂_c.splitLeft.biUnionTermTuple outer_fn).append s₂_c.splitRight)))
  refine ⟨s, t, fun env p d hp hd hctx ↦ ?_⟩
  let p_sp := tCast G hP_ctx p
  let fVal := p_sp.splitLeft.splitLeft; let gVal := p_sp.splitLeft.splitRight
  let pΓ := p_sp.splitRight.splitLeft; let pΓ' := p_sp.splitRight.splitRight
  have hp_sp_mem : D.tupleMem p_sp := tupleMem_cast hP_ctx hp
  have hfVal : D.tupleMem fVal :=
    WitDomain.tupleMem_splitLeft (WitDomain.tupleMem_splitLeft hp_sp_mem)
  have hgVal : D.tupleMem gVal :=
    WitDomain.tupleMem_splitRight (WitDomain.tupleMem_splitLeft hp_sp_mem)
  have hpΓ : D.tupleMem pΓ :=
    WitDomain.tupleMem_splitLeft (WitDomain.tupleMem_splitRight hp_sp_mem)
  have hpΓ' : D.tupleMem pΓ' :=
    WitDomain.tupleMem_splitRight (WitDomain.tupleMem_splitRight hp_sp_mem)
  let aVal := (t₁.eval I).applyTuple pΓ
  have haVal : D.tupleMem aVal := tupleMem_applyTuple_closed D t₁ hpΓ
  let bVal := fVal.applyTuple aVal
  have hbVal : D.tupleMem bVal := tupleMem_applyTuple_val (C := C) D hfVal haVal
  let pBΓ' : TupleVal G (B.uCtxPosTypes (B_f :: Γ')) :=
    tCast G (B.uCtxPosTypes_cons B_f Γ').symm (bVal.append pΓ')
  let S₂_all := (s₂.eval I).applyTuple (pBΓ'.append d)
  let S₂_sp := tCast G (B.starTuple_uCtxNegTypes_cons B_f Γ') S₂_all
  let SB := S₂_sp.splitLeft; let SΓ' := S₂_sp.splitRight
  let env₂ := (p_sp.append d).appendRev (nilTuple G)
  let outerVal := outer_fn.eval I env₂; let SΓ := SB.biUnionTuple outerVal
  have hs_eval : ((s.eval I).applyTuple (p.append d)) =
      tCast G hN_ctx.symm ((aVal.singletonTuple.append SB).append (SΓ.append SΓ')) := by
    simp only [s, s₂_c, vbTerm, vaTerm, S₂_all, S₂_sp, SB, SΓ', pBΓ', bVal, aVal, fVal, pΓ, pΓ',
      p_sp, SΓ, outerVal, env₂, vp₂, vd₂, P_imp, applyTuple_eval_castFun,
      tCast_append_left hP_ctx.symm, applyTuple_eval_closedLams, StarTermTuple.eval_append,
      StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_biUnionTermTuple,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, eval_castTuple,
      StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_varsRevSplitLeft, StarTermTuple.eval_varsRevSplitRight]
  have hN_ΓΓ' : starTuple (B.uCtxNegTypes Γ) ++ starTuple (B.uCtxNegTypes Γ') =
      starTuple (B.uCtxNegTypes (Γ ++ Γ')) := by rw [B.uCtxNegTypes_append, starTuple_append]
  have hctx' : B.uCtxInterp (.imp A B_f :: (Γ ++ Γ')) env
      (tCast G (B.uCtxPosTypes_cons (.imp A B_f) (Γ ++ Γ')).symm
        ((tCast G hP_imp.symm (fVal.append gVal)).append
          (tCast G (B.uCtxPosTypes_append Γ Γ').symm (pΓ.append pΓ'))))
      (tCast G (B.starTuple_uCtxNegTypes_cons (.imp A B_f) (Γ ++ Γ')).symm
        ((tCast G hN_imp_star (aVal.singletonTuple.append SB)).append
          (tCast G hN_ΓΓ' (SΓ.append SΓ')))) := by
    refine (B.uCtxInterp_heq_iff rfl rfl ?_ ?_).mp hctx
    · have hp_sp_eq : p_sp = (fVal.append gVal).append (pΓ.append pΓ') := by
        dsimp only [fVal, gVal, pΓ, pΓ']
        rw [TupleVal.append_splitLeft_splitRight, TupleVal.append_splitLeft_splitRight,
          TupleVal.append_splitLeft_splitRight]
      refine (cast_heq _ p).symm.trans
        ((heq_of_eq hp_sp_eq).trans (HEq.trans ?_ (cast_heq _ _).symm))
      exact append_heq hP_imp.symm (B.uCtxPosTypes_append Γ Γ').symm
        (cast_heq _ _).symm (cast_heq _ _).symm
    · rw [hs_eval]
      exact (cast_heq _ _).trans
        ((append_heq hN_imp_star hN_ΓΓ' (cast_heq _ _).symm (cast_heq _ _).symm).trans
          (cast_heq _ _).symm)
  obtain ⟨h_imp, hΓΓ'⟩ := B.uCtxInterp_cons_elim_append hctx'
  obtain ⟨hΓ, hΓ'⟩ := (B.uCtxInterp_append Γ Γ' env pΓ pΓ' SΓ SΓ').mp hΓΓ'
  have hpBΓ' : D.tupleMem pBΓ' :=
    tupleMem_cast (B.uCtxPosTypes_cons B_f Γ').symm ((D.tupleMem_append bVal pΓ').mpr ⟨hbVal, hpΓ'⟩)
  have hSB_mem : D.tupleMem SB :=
    WitDomain.tupleMem_splitLeft (tupleMem_cast (B.starTuple_uCtxNegTypes_cons B_f Γ')
      (tupleMem_applyTuple_closed D s₂ ((D.tupleMem_append pBΓ' d).mpr ⟨hpBΓ', hd⟩)))
  have hBΓ' : B.uCtxInterp (B_f :: Γ') env pBΓ' S₂_all := by
    rw [eq_tCast_symm_split (B.starTuple_uCtxNegTypes_cons B_f Γ') S₂_all]
    refine B.uCtxInterp_cons_mk_append (fun dB hdB ↦ ?_) hΓ'
    have hdB_mem : D.tupleMem dB := WitDomain.tupleMem_of_mem hSB_mem hdB
    have himp_app := h_imp (tCast G (B.negTypesF_imp A B_f).symm (aVal.append dB))
      ((mem_tCast_append (B.negTypesF_imp A B_f).symm hN_imp_star aVal dB _ _).mpr
        ⟨(TupleVal.mem_singletonTuple aVal aVal).mpr rfl, hdB⟩)
    rw [B.uInterp_imp', tCast_tCast, tCast_rfl, tCast_tCast, tCast_rfl,
      TupleVal.splitLeft_append, TupleVal.splitRight_append,
      TupleVal.splitLeft_append, TupleVal.splitRight_append] at himp_app
    apply himp_app
    intro pb hpb
    have hg_dB_mem : D.tupleMem (gVal.applyTuple (aVal.append dB)) :=
      tupleMem_applyTuple_val (C := C) D hgVal ((D.tupleMem_append aVal dB).mpr ⟨haVal, hdB_mem⟩)
    have houter_eval : outerVal.applyTuple dB =
        (gVal.applyTuple (aVal.append dB)).biUnionTuple (inner_fn.eval I (dB.appendRev env₂)) := by
      simp only [outerVal, outer_fn, g_dB, vaTerm, vdB, vp₂, Θ₂, env₂, P_imp, gVal, aVal, pΓ,
        StarTermTuple.eval_lamsTuple, StarTermTuple.eval_biUnionTermTuple,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_weakenRev, StarTermTuple.eval_append,
        StarTermTuple.eval_ofClosed, StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight,
        StarTermTuple.eval_varsRevPrefix, StarTermTuple.eval_varsRevSplitLeft]
    have hinner_eval : (inner_fn.eval I (dB.appendRev env₂)).applyTuple pb =
        (s₁.eval I).applyTuple (pΓ.append pb) := by
      simp only [inner_fn, vpb, vp₂, Θ₃, Θ₂, env₂, P_imp, pΓ, StarTermTuple.eval_lamsTuple,
        StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed, StarTermTuple.eval_append,
        StarTermTuple.eval_weakenRev, StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight,
        StarTermTuple.eval_varsRevPrefix, StarTermTuple.eval_varsRevSplitLeft]
    have hΓ_pb : B.uCtxInterp Γ env pΓ ((s₁.eval I).applyTuple (pΓ.append pb)) := by
      refine B.uCtxInterp_mono (fun q hq ↦ ?_) hΓ
      rw [← hinner_eval] at hq
      have h1 : q.mem (outerVal.applyTuple dB) := by
        rw [houter_eval]; exact TupleVal.mem_biUnionTuple_of_mem hpb hq
      exact TupleVal.mem_biUnionTuple_of_mem hdB h1
    exact h₁ env pΓ pb hpΓ (WitDomain.tupleMem_of_mem hg_dB_mem hpb) hΓ_pb
  have ht_eval : (t.eval I).applyTuple p = (t₂.eval I).applyTuple pBΓ' := by
    have hp_sp_eq : p_sp = p_sp.splitLeft.append p_sp.splitRight :=
      (TupleVal.append_splitLeft_splitRight p_sp).symm
    simp only [t, ubTerm, uf, uΓ, uΓ', pBΓ', bVal, aVal, fVal, pΓ, pΓ', P_imp,
      applyTuple_eval_castFun, tCast_rfl,
      show tCast G hP_ctx p = p_sp.splitLeft.append p_sp.splitRight from hp_sp_eq,
      applyTuple_eval_closedLams, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      eval_castTuple, StarTermTuple.eval_append, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_varsRevSplitLeft,
      StarTermTuple.eval_varsRevSplitRight]
  rw [ht_eval]
  exact h₂ env pBΓ' d hpBΓ' hd hBΓ'

theorem witness_impR (B : BaseInterp L M W G) {C : StarType W → Type c}
    {I : StarTargetInterp G C} {D : WitDomain I}
    {Δ : List (FiniteType L.Ground)} {A B_f : SrcFormula L Δ} {Γ : List (SrcFormula L Δ)}
    (ih : B.IsUSequentWitnessed I D (A :: Γ) B_f) :
    B.IsUSequentWitnessed I D Γ (.imp A B_f) := by
  rcases ih with ⟨s₁, t₁, h₁⟩
  have hP_AΓ : B.posTypesF A ++ B.uCtxPosTypes Γ = B.uCtxPosTypes (A :: Γ) :=
    (B.uCtxPosTypes_cons A Γ).symm
  let N_imp := B.posTypesF A ++ B.negTypesF B_f
  have hN_imp : N_imp = B.negTypesF (.imp A B_f) := (B.negTypesF_imp A B_f).symm
  let P_imp := funTuple (B.posTypesF A) (B.posTypesF B_f) ++
    funTuple N_imp (starTuple (B.negTypesF A))
  have hP_imp : P_imp = B.posTypesF (.imp A B_f) := (B.posTypesF_imp A B_f).symm
  let Θ₁ := (B.uCtxPosTypes Γ).reverseAux []
  let up := StarTermTuple.varsRevPrefix (C := C) (B.uCtxPosTypes Γ) []
  let upa := StarTermTuple.varsRevPrefix (C := C) (B.posTypesF A) Θ₁
  let fTerm := StarTermTuple.lamsTuple ((StarTermTuple.ofClosed t₁).applyTermTuple
    (castTuple hP_AΓ (upa.append (up.weakenRev (B.posTypesF A)))))
  let uad := StarTermTuple.varsRevPrefix (C := C) N_imp Θ₁
  let s₁_c₁ := castTuple (B.starTuple_uCtxNegTypes_cons A Γ)
    ((StarTermTuple.ofClosed s₁).applyTermTuple
      ((castTuple hP_AΓ (uad.splitLeft.append (up.weakenRev N_imp))).append uad.splitRight))
  let gTerm := StarTermTuple.lamsTuple s₁_c₁.splitLeft
  let t := castFun rfl hP_imp (closedLams (fTerm.append gTerm))
  let vp := StarTermTuple.varsRevSplitLeft (C := C) (B.uCtxPosTypes Γ) N_imp []
  let vad := StarTermTuple.varsRevSplitRight (C := C) (B.uCtxPosTypes Γ) N_imp []
  let s₁_c₂ := castTuple (B.starTuple_uCtxNegTypes_cons A Γ)
    ((StarTermTuple.ofClosed s₁).applyTermTuple
      ((castTuple hP_AΓ (vad.splitLeft.append vp)).append vad.splitRight))
  let s := castFun (congrArg (B.uCtxPosTypes Γ ++ ·) hN_imp) rfl (closedLams s₁_c₂.splitRight)
  refine ⟨s, t, fun env p ad hp had hctx ↦ ?_⟩
  let ad_sp := tCast G hN_imp.symm ad
  let pa := ad_sp.splitLeft; let pd := ad_sp.splitRight
  let pAΓ : TupleVal G (B.uCtxPosTypes (A :: Γ)) := tCast G hP_AΓ (pa.append p)
  let S₁_all := (s₁.eval I).applyTuple (pAΓ.append pd)
  let S₁_c := tCast G (B.starTuple_uCtxNegTypes_cons A Γ) S₁_all
  have hs_eval : ((s.eval I).applyTuple (p.append ad)) = S₁_c.splitRight := by
    simp only [s, s₁_c₂, S₁_all, S₁_c, pAΓ, pa, pd, vp, vad, ad_sp, N_imp, applyTuple_eval_castFun,
      tCast_rfl, tCast_append_right hN_imp, applyTuple_eval_closedLams,
      StarTermTuple.eval_splitRight, eval_castTuple, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_ofClosed, StarTermTuple.eval_append, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_varsRevSplitLeft, StarTermTuple.eval_varsRevSplitRight]
  have hf_eval :
      (tCast G (B.posTypesF_imp A B_f) ((t.eval I).applyTuple p)).splitLeft.applyTuple pa =
        (t₁.eval I).applyTuple pAΓ := by
    simp only [t, fTerm, pAΓ, upa, up, Θ₁, pa, applyTuple_eval_castFun, tCast_rfl, tCast_tCast,
      applyTuple_eval_closedLams, StarTermTuple.eval_append, TupleVal.splitLeft_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      eval_castTuple, StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]
  have hg_eval :
      (tCast G (B.posTypesF_imp A B_f) ((t.eval I).applyTuple p)).splitRight.applyTuple ad_sp =
        S₁_c.splitLeft := by
    simp only [t, gTerm, s₁_c₁, uad, up, Θ₁, N_imp, S₁_all, S₁_c, pAΓ, pa, pd,
      applyTuple_eval_castFun, tCast_rfl, tCast_tCast, applyTuple_eval_closedLams,
      StarTermTuple.eval_append, TupleVal.splitRight_append, StarTermTuple.eval_lamsTuple,
      StarTermTuple.eval_splitLeft, eval_castTuple, StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_ofClosed, StarTermTuple.eval_splitRight, StarTermTuple.eval_weakenRev,
      StarTermTuple.eval_varsRevPrefix]
  rw [B.uInterp_imp']
  change (∀ pb : TupleVal G (B.negTypesF A),
    TupleVal.mem pb
      ((tCast G (B.posTypesF_imp A B_f) ((t.eval I).applyTuple p)).splitRight.applyTuple ad_sp) →
      B.uInterp A env pa pb) →
    B.uInterp B_f env
      ((tCast G (B.posTypesF_imp A B_f) ((t.eval I).applyTuple p)).splitLeft.applyTuple pa) pd
  rw [hf_eval, hg_eval]
  intro h_ante
  have hAΓ : B.uCtxInterp (A :: Γ) env pAΓ S₁_all := by
    rw [eq_tCast_symm_split (B.starTuple_uCtxNegTypes_cons A Γ) S₁_all]
    refine B.uCtxInterp_cons_mk_append h_ante ?_
    rwa [hs_eval] at hctx
  have had_sp_mem : D.tupleMem ad_sp := tupleMem_cast hN_imp.symm had
  exact h₁ env pAΓ pd
    (tupleMem_cast hP_AΓ ((D.tupleMem_append pa p).mpr ⟨WitDomain.tupleMem_splitLeft had_sp_mem,
      hp⟩))
    (WitDomain.tupleMem_splitRight had_sp_mem) hAΓ

end UniformSequentRules

end BaseInterp

end FunctionalInterpretation
