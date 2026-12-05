module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.ArithmeticStructures
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.TypeInformativeSoundness
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.BooleanDisjunction

/-!
# Target Star-Calculus and Precise Interpretations for $\mathbf{HA}^\omega$

This module constructs the target star-calculus for $\mathbf{HA}^\omega$, reusable finite-set
and simultaneous primitive-recursion combinators, the general soundness reduction for
$\mathbf{HA}^\omega$ axioms under base interpretations precise at $\mathbb{N}$ and $\mathbb{B}$,
and the all-precise base interpretation $\mathcal{I}^{\mathrm{pp}}$:

- `FunctionalInterpretation.ArithTargetConst`, `FunctionalInterpretation.arithTargetInterp`, and
  `FunctionalInterpretation.arithWitDomain`: target constants `zero`, `succ`, `natMax`,
  `recConst`, `boolZero`, `boolOne`, and `condConst`, together with their full set-theoretic
  interpretation over $\mathbb{N}$ and $\mathrm{Bool}$.
- Reusable closed star-calculus combinators over `ArithTargetConst`, including truncated
  predecessor and subtraction, finite prefix sets $\{0, \dots, n\}$, tuple conditionals,
  continuation-passing simultaneous primitive recursion `iterTermTuple`, prefix image and union
  tuples, and the backward-indexed recursion bundle `backwardIterWitness` with its induction
  specification `backwardIter_spec`.
- `FunctionalInterpretation.haOmegaAxioms_isIInterpretable_of_preciseGround`: every axiom of
  $\mathbf{HA}^\omega$ (including full mathematical induction over $\mathbb{N}$ and Boolean case
  distinction) is $\mathcal{I}$-interpretable under any base interpretation interpreting
  $\mathbb{N}$ and $\mathbb{B}$ precisely.
- `FunctionalInterpretation.ippBaseInterp` and `FunctionalInterpretation.ipp_isISoundBaseInterp`:
  the all-precise base interpretation $\mathcal{I}^{\mathrm{pp}}$ and its type-informativeness and
  soundness for $\mathbf{HA}^\omega$.

## Main declarations

- `FunctionalInterpretation.ArithTargetConst`, `FunctionalInterpretation.arithTargetInterp`,
  `FunctionalInterpretation.arithWitDomain`.
- `FunctionalInterpretation.natPredTerm`, `FunctionalInterpretation.natSubTerm`,
  `FunctionalInterpretation.prefixNatTerm`, `FunctionalInterpretation.condTermTuple`,
  `FunctionalInterpretation.iterTuple`, `FunctionalInterpretation.iterTermTuple`,
  `FunctionalInterpretation.backwardIterWitness`, `FunctionalInterpretation.backwardIter_spec`.
- `FunctionalInterpretation.isUInterpretable_iClosure_of_uInterp`,
  `FunctionalInterpretation.haOmegaAxioms_isIInterpretable_of_preciseGround`.
- `FunctionalInterpretation.ippBaseInterp`,
  `FunctionalInterpretation.ipp_isTypeInformativeBaseInterp`,
  `FunctionalInterpretation.ipp_isISoundBaseInterp`.
-/

public section

namespace FunctionalInterpretation

universe u v

/-! ### Target star-calculus for arithmetic -/

/-- Typed target star-calculus constants over `ArithGround`: zero, successor, the maximum
functional $\mathrm{m} : \mathbb{N}^* \to \mathbb{N}$, primitive recursors $\mathrm{Rec}_\sigma$
at all star types, Boolean constants $0_{\mathbb{B}}$ and $1_{\mathbb{B}}$, and conditional
constants $\mathrm{Cond}_\sigma$ at all star types. -/
inductive ArithTargetConst : StarType ArithGround → Type
  /-- Arithmetical zero $0 : \mathbb{N}$. -/
  | zero : ArithTargetConst (.ground .nat)
  /-- Arithmetical successor $\mathrm{Succ} : \mathbb{N} \to \mathbb{N}$. -/
  | succ : ArithTargetConst (.arrow (.ground .nat) (.ground .nat))
  /-- Maximum functional $\mathrm{m} : \mathbb{N}^* \to \mathbb{N}$. -/
  | natMax : ArithTargetConst (.arrow (.star (.ground .nat)) (.ground .nat))
  /-- Primitive recursor $\mathrm{Rec}_\sigma :
  \mathbb{N} \to \sigma \to (\mathbb{N} \to \sigma \to \sigma) \to \sigma$. -/
  | recConst (σ : StarType ArithGround) :
      ArithTargetConst
        (.arrow (.ground .nat) (.arrow σ (.arrow (.arrow (.ground .nat) (.arrow σ σ)) σ)))
  /-- Boolean truth constant $0_{\mathbb{B}} : \mathbb{B}$. -/
  | boolZero : ArithTargetConst (.ground .bool)
  /-- Boolean falsity constant $1_{\mathbb{B}} : \mathbb{B}$. -/
  | boolOne : ArithTargetConst (.ground .bool)
  /-- Conditional constant $\mathrm{Cond}_\sigma : \mathbb{B} \to \sigma \to \sigma \to \sigma$. -/
  | condConst (σ : StarType ArithGround) :
      ArithTargetConst (.arrow (.ground .bool) (.arrow σ (.arrow σ σ)))

/-- Full set-theoretic interpretation of `ArithTargetConst` over `arithGroundCarrier`. -/
@[expose]
noncomputable def arithTargetInterp : StarTargetInterp arithGroundCarrier ArithTargetConst where
  defaultGroundVal := arithGroundDefault
  constVal
    | .zero => (0 : ℕ)
    | .succ => Nat.succ
    | .natMax => NonemptyFinSet.natMax
    | .recConst σ =>
        fun (n : ℕ) (w : σ.eval arithGroundCarrier)
          (f : ℕ → σ.eval arithGroundCarrier → σ.eval arithGroundCarrier) ↦
          Nat.rec (motive := fun _ ↦ σ.eval arithGroundCarrier) w f n
    | .boolZero => true
    | .boolOne => false
    | .condConst _ => fun (b : Bool) x y ↦ if b then x else y

@[simp] lemma arithTargetInterp_defaultGroundVal_nat :
    arithTargetInterp.defaultGroundVal .nat = (0 : ℕ) := rfl

@[simp] lemma arithTargetInterp_defaultGroundVal_bool :
    arithTargetInterp.defaultGroundVal .bool = true := rfl

@[simp] lemma arithTargetInterp_constVal_zero : arithTargetInterp.constVal .zero = (0 : ℕ) := rfl

@[simp] lemma arithTargetInterp_constVal_succ : arithTargetInterp.constVal .succ = Nat.succ := rfl

@[simp] lemma arithTargetInterp_constVal_natMax :
    arithTargetInterp.constVal .natMax = NonemptyFinSet.natMax := rfl

@[simp] lemma arithTargetInterp_constVal_recConst (σ : StarType ArithGround) :
    arithTargetInterp.constVal (.recConst σ) = fun (n : ℕ) (w : σ.eval arithGroundCarrier)
      (f : ℕ → σ.eval arithGroundCarrier → σ.eval arithGroundCarrier) ↦
      Nat.rec (motive := fun _ ↦ σ.eval arithGroundCarrier) w f n := rfl

@[simp] lemma arithTargetInterp_constVal_boolZero :
    arithTargetInterp.constVal .boolZero = true := rfl

@[simp] lemma arithTargetInterp_constVal_boolOne :
    arithTargetInterp.constVal .boolOne = false := rfl

@[simp] lemma arithTargetInterp_constVal_condConst (σ : StarType ArithGround) :
    arithTargetInterp.constVal (.condConst σ) = fun (b : Bool) (x y : σ.eval arithGroundCarrier) ↦
      if b then x else y := rfl

/-- Full witnessing domain $\mathcal{S}^\omega_*$ for `arithTargetInterp`. -/
@[expose] noncomputable def arithWitDomain : WitDomain arithTargetInterp :=
  WitDomain.full arithTargetInterp

@[simp] lemma arithWitDomain_mem (τ : StarType ArithGround) (x : τ.eval arithGroundCarrier) :
    arithWitDomain.mem τ x = True := rfl

@[simp] lemma arithWitDomain_tupleMem {τs : List (StarType ArithGround)}
    (a : TupleVal arithGroundCarrier τs) : arithWitDomain.tupleMem a ↔ True := by
  induction τs with
  | nil => simp [WitDomain.tupleMem_nil]
  | cons _ _ ih => rcases a with ⟨_, a⟩; simp [WitDomain.tupleMem_cons, ih]

/-! ### Reusable star-calculus combinators over `ArithTargetConst` -/

section ArithStarCombinators

variable {Γ : List (StarType ArithGround)}

/-- Target star-calculus predecessor term $\mathrm{pred} : \mathbb{N} \to \mathbb{N}$ defined via
$\mathrm{Rec}_{\mathbb{N}}$. -/
@[expose]
def natPredTerm : StarTerm ArithTargetConst Γ (.arrow (.ground .nat) (.ground .nat)) :=
  .lam (.app (.app (.app (.const (.recConst (.ground .nat))) (.var .here)) (.const .zero))
    (.lam (.lam (.var (.there .here)))))

@[simp]
theorem eval_natPredTerm (γ : TupleVal arithGroundCarrier Γ) (n : ℕ) :
    (natPredTerm (Γ := Γ)).eval arithTargetInterp γ n = Nat.pred n := by cases n <;> rfl

/-- Target star-calculus truncated subtraction term
$\mathrm{sub} : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ defined via $\mathrm{Rec}_{\mathbb{N}}$
and `natPredTerm`. -/
@[expose]
def natSubTerm :
    StarTerm ArithTargetConst Γ (.arrow (.ground .nat) (.arrow (.ground .nat) (.ground .nat))) :=
  .lam (.lam (.app (.app (.app (.const (.recConst (.ground .nat))) (.var .here))
    (.var (.there .here))) (.lam (.lam (.app natPredTerm (.var .here))))))

@[simp]
theorem eval_natSubTerm (γ : TupleVal arithGroundCarrier Γ) (n m : ℕ) :
    (natSubTerm (Γ := Γ)).eval arithTargetInterp γ n m = n - m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hrec : (natSubTerm (Γ := Γ)).eval arithTargetInterp γ n (m + 1) =
        Nat.pred ((natSubTerm (Γ := Γ)).eval arithTargetInterp γ n m) :=
      eval_natPredTerm (Γ := .ground .nat :: .ground .nat :: .ground .nat :: .ground .nat :: Γ)
        ((natSubTerm (Γ := Γ)).eval arithTargetInterp γ n m, m, m, n, γ) _
    rw [hrec, ih, Nat.sub_succ]

/-- Target star-calculus finite prefix set $\{0, 1, \dots, n\} : \mathbb{N}^*$ built via
$\mathrm{Rec}_{\mathbb{N}^*}$. -/
@[expose]
def prefixNatTerm (n : StarTerm ArithTargetConst Γ (.ground .nat)) :
    StarTerm ArithTargetConst Γ (.star (.ground .nat)) :=
  .app (.app (.app (.const (.recConst (.star (.ground .nat)))) n) (.singleton (.const .zero)))
    (.lam (.lam (.union (.var .here) (.singleton (.app (.const .succ) (.var (.there .here)))))))

theorem mem_eval_prefixNatTerm (n : StarTerm ArithTargetConst Γ (.ground .nat))
    (γ : TupleVal arithGroundCarrier Γ) (k : ℕ) :
    @Membership.mem ℕ (NonemptyFinSet ℕ) NonemptyFinSet.instMembership
      ((prefixNatTerm n).eval arithTargetInterp γ) k ↔ k ≤ (n.eval arithTargetInterp γ : ℕ) := by
  have hgen : ∀ m : ℕ, k ∈ Nat.rec (motive := fun _ ↦ NonemptyFinSet ℕ)
      (NonemptyFinSet.singleton 0) (fun i s ↦ NonemptyFinSet.union s
        (NonemptyFinSet.singleton (Nat.succ i))) m ↔ k ≤ m := fun m ↦ by
    induction m with
    | zero =>
      change k ∈ NonemptyFinSet.singleton 0 ↔ k ≤ 0; rw [NonemptyFinSet.mem_singleton]; omega
    | succ m ih =>
      change k ∈ NonemptyFinSet.union _ (NonemptyFinSet.singleton (Nat.succ m)) ↔ k ≤ m + 1
      rw [NonemptyFinSet.mem_union, NonemptyFinSet.mem_singleton, ih]; omega
  exact hgen (n.eval arithTargetInterp γ)

/-- Component-wise conditional term tuple over `ArithTargetConst`. -/
@[expose]
def condTermTuple : {τs : List (StarType ArithGround)} →
    StarTerm ArithTargetConst Γ (.ground .bool) →
    StarTermTuple ArithTargetConst Γ τs → StarTermTuple ArithTargetConst Γ τs →
    StarTermTuple ArithTargetConst Γ τs
  | [], _, .nil, .nil => .nil
  | τ :: _, b, .cons x xs, .cons y ys =>
      .cons (.app (.app (.app (.const (.condConst τ)) b) x) y) (condTermTuple b xs ys)

@[simp]
theorem eval_condTermTuple {τs : List (StarType ArithGround)}
    (b : StarTerm ArithTargetConst Γ (.ground .bool))
    (xs ys : StarTermTuple ArithTargetConst Γ τs) (γ : TupleVal arithGroundCarrier Γ) :
    (condTermTuple b xs ys).eval arithTargetInterp γ =
      cond (b.eval arithTargetInterp γ : Bool)
        (xs.eval arithTargetInterp γ) (ys.eval arithTargetInterp γ) := by
  induction τs with
  | nil => cases xs; cases ys; cases (b.eval arithTargetInterp γ : Bool) <;> rfl
  | cons _ _ ih =>
    rcases xs with _ | ⟨x, xs⟩; rcases ys with _ | ⟨y, ys⟩
    simp only [condTermTuple, StarTermTuple.eval_cons, StarTerm.eval_app, StarTerm.eval_const,
      arithTargetInterp_constVal_condConst]
    cases hb : (b.eval arithTargetInterp γ : Bool) <;>
    · have ih' := ih xs ys; simp only [hb] at ih'; simp [ih']

/-- Semantic tuple iteration $\mathrm{iterTuple}(a, \varphi, k)$ defined by
$a_0 = a$ and $a_{k+1} = \varphi(k, a_k)$. -/
@[expose]
def iterTuple {αs : List (StarType ArithGround)} (a : TupleVal arithGroundCarrier αs)
    (φ : TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs)) :
    ℕ → TupleVal arithGroundCarrier αs
  | 0 => a
  | k + 1 => TupleVal.applyTuple φ (k, iterTuple a φ k)

@[simp] lemma iterTuple_zero {αs : List (StarType ArithGround)}
    (a : TupleVal arithGroundCarrier αs)
    (φ : TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs)) :
    iterTuple a φ 0 = a := rfl

@[simp] lemma iterTuple_succ {αs : List (StarType ArithGround)}
    (a : TupleVal arithGroundCarrier αs)
    (φ : TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs)) (k : ℕ) :
    iterTuple a φ (k + 1) = TupleVal.applyTuple φ (k, iterTuple a φ k) := rfl

private theorem curryArrowList_eq_of_applyArrowList {τs : List (StarType ArithGround)}
    {ρ : StarType ArithGround} (g : (arrowList τs ρ).eval arithGroundCarrier)
    (f : TupleVal arithGroundCarrier τs → ρ.eval arithGroundCarrier)
    (hfg : ∀ x, TupleVal.applyArrowList g x = f x) : TupleVal.curryArrowList f = g := by
  induction τs with
  | nil => rw [TupleVal.curryArrowList_nil]; exact (hfg PUnit.unit).symm
  | cons _ _ ih => funext y; exact ih (g y) (fun z ↦ f (y, z)) (fun z ↦ hfg (y, z))

/-- Continuation-passing encoding of simultaneous primitive recursion on a tuple `αs` into a
single target star type `ρ` via `recConst ((arrowList αs ρ) → ρ)`. -/
@[expose]
def cpsIterTerm (αs : List (StarType ArithGround)) (ρ : StarType ArithGround)
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs)) :
    StarTerm ArithTargetConst Γ (.arrow (arrowList αs ρ) ρ) :=
  let P : StarType ArithGround := .arrow (arrowList αs ρ) ρ
  let p0 : StarTerm ArithTargetConst Γ P := .lam (.apps (.var .here) a.weaken)
  let Γ' : List (StarType ArithGround) := arrowList αs ρ :: P :: .ground .nat :: Γ
  let c' : StarTerm ArithTargetConst (αs.reverseAux Γ') (arrowList αs ρ) :=
    (StarTerm.var (C := ArithTargetConst) (Γ := Γ') .here).weakenRev αs
  let p' : StarTerm ArithTargetConst Γ' P := .var (.there .here)
  let k' : StarTerm ArithTargetConst (αs.reverseAux Γ') (.ground .nat) :=
    (StarTerm.var (C := ArithTargetConst) (Γ := Γ') (.there (.there .here))).weakenRev αs
  let φ' : StarTermTuple ArithTargetConst (αs.reverseAux Γ') (funTuple (.ground .nat :: αs) αs) :=
    φ.weaken.weaken.weaken.weakenRev αs
  let inner : StarTerm ArithTargetConst Γ' (arrowList αs ρ) := StarTerm.lams (StarTerm.apps c'
    (StarTermTuple.applyTermTuple φ' (.cons k' (StarTermTuple.varsRevPrefix αs Γ'))))
  .app (.app (.app (.const (.recConst P)) n) p0) (.lam (.lam (.lam (.app p' inner))))

theorem eval_cpsIterTerm (αs : List (StarType ArithGround)) (ρ : StarType ArithGround)
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    (γ : TupleVal arithGroundCarrier Γ) (c : (arrowList αs ρ).eval arithGroundCarrier) :
    (cpsIterTerm αs ρ n a φ).eval arithTargetInterp γ c =
      TupleVal.applyArrowList c (iterTuple (a.eval arithTargetInterp γ)
        (φ.eval arithTargetInterp γ) (n.eval arithTargetInterp γ)) := by
  let aVal := a.eval arithTargetInterp γ; let φVal := φ.eval arithTargetInterp γ
  let P : StarType ArithGround := .arrow (arrowList αs ρ) ρ
  let p0Val : P.eval arithGroundCarrier := fun c₀ ↦ TupleVal.applyArrowList c₀ aVal
  let stepVal : ℕ → P.eval arithGroundCarrier → P.eval arithGroundCarrier := fun k p₀ c₀ ↦
    p₀ (TupleVal.curryArrowList fun x ↦
      TupleVal.applyArrowList c₀ (TupleVal.applyTuple φVal (k, x)))
  let Γ' := arrowList αs ρ :: P :: .ground .nat :: Γ
  let inner : StarTerm ArithTargetConst Γ' (arrowList αs ρ) := StarTerm.lams (StarTerm.apps
    ((StarTerm.var (C := ArithTargetConst) (Γ := Γ') .here).weakenRev αs)
    (StarTermTuple.applyTermTuple (φ.weaken.weaken.weaken.weakenRev αs)
      (.cons ((StarTerm.var (C := ArithTargetConst) (Γ := Γ') (.there (.there .here))).weakenRev
        αs) (StarTermTuple.varsRevPrefix αs Γ'))))
  have hinner : ∀ (c₀ : (arrowList αs ρ).eval arithGroundCarrier) (p₀ : P.eval arithGroundCarrier)
      (k : ℕ), inner.eval arithTargetInterp (c₀, p₀,
        (k : (StarType.ground ArithGround.nat).eval arithGroundCarrier), γ) =
      TupleVal.curryArrowList fun x ↦
        TupleVal.applyArrowList c₀ (TupleVal.applyTuple φVal (k, x)) := fun c₀ p₀ k ↦ by
    refine (curryArrowList_eq_of_applyArrowList _ _ fun x ↦ ?_).symm
    let env' : TupleVal arithGroundCarrier Γ' :=
      (c₀, p₀, (k : (StarType.ground ArithGround.nat).eval arithGroundCarrier), γ)
    dsimp only [inner]; erw [StarTerm.eval_lams arithTargetInterp _ x env']
    rw [StarTerm.eval_apps, StarTerm.eval_weakenRev arithTargetInterp αs (.var .here) x env',
      StarTermTuple.eval_applyTermTuple,
      StarTermTuple.eval_weakenRev arithTargetInterp αs φ.weaken.weaken.weaken x env',
      StarTermTuple.eval_cons,
      StarTerm.eval_weakenRev arithTargetInterp αs (.var (.there (.there .here))) x env',
      StarTermTuple.eval_varsRevPrefix]
    erw [StarTermTuple.eval_weaken, StarTermTuple.eval_weaken, StarTermTuple.eval_weaken]; rfl
  have hrec : (cpsIterTerm αs ρ n a φ).eval arithTargetInterp γ c =
      Nat.rec (motive := fun _ ↦ P.eval arithGroundCarrier) p0Val stepVal
        (n.eval arithTargetInterp γ) c := by
    dsimp only [cpsIterTerm]; rw [StarTerm.eval_app, StarTerm.eval_app, StarTerm.eval_app,
      StarTerm.eval_const, arithTargetInterp_constVal_recConst]
    rw [show (StarTerm.lam (.apps (.var (C := ArithTargetConst) (Γ := arrowList αs ρ :: Γ) .here)
        a.weaken)).eval arithTargetInterp γ = p0Val from by
      funext c₀; let env₀ : TupleVal arithGroundCarrier (arrowList αs ρ :: Γ) := (c₀, γ)
      change ((StarTerm.var (C := ArithTargetConst) (Γ := arrowList αs ρ :: Γ) .here).apps
        a.weaken).eval arithTargetInterp env₀ = p0Val c₀
      rw [StarTerm.eval_apps, StarTermTuple.eval_weaken]; rfl]
    rw [show (StarTerm.lam (.lam (.lam (.app (.var (C := ArithTargetConst) (Γ := Γ')
        (.there .here)) inner)))).eval arithTargetInterp γ = stepVal from by
      funext k p₀ c₀; exact congrArg p₀ (hinner c₀ p₀ k)]
  rw [hrec]
  have hind : ∀ (m : ℕ) (c₀ : (arrowList αs ρ).eval arithGroundCarrier),
      Nat.rec (motive := fun _ ↦ P.eval arithGroundCarrier) p0Val stepVal m c₀ =
        TupleVal.applyArrowList c₀ (iterTuple aVal φVal m) := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro c₀; dsimp only [stepVal]; rw [ih, TupleVal.applyArrowList_curryArrowList]; rfl
  exact hind (n.eval arithTargetInterp γ) c

/-- Apply the continuation-passing iterator `cpsIterTerm` to each projection in a tuple of
projections, recovering the iterated tuple components. -/
@[expose]
def applyCpsToProjs {Γ : List (StarType ArithGround)} (αs : List (StarType ArithGround))
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs)) :
    {τs : List (StarType ArithGround)} →
    StarTermTuple ArithTargetConst Γ (funTuple αs τs) → StarTermTuple ArithTargetConst Γ τs
  | [], .nil => .nil
  | τ :: _, .cons proj projs =>
      .cons (.app (cpsIterTerm αs τ n a φ) proj) (applyCpsToProjs αs n a φ projs)

theorem eval_applyCpsToProjs {Γ : List (StarType ArithGround)} (αs : List (StarType ArithGround))
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    {τs : List (StarType ArithGround)} (projs : StarTermTuple ArithTargetConst Γ (funTuple αs τs))
    (γ : TupleVal arithGroundCarrier Γ) :
    (applyCpsToProjs αs n a φ projs).eval arithTargetInterp γ =
      TupleVal.applyTuple (projs.eval arithTargetInterp γ)
        (iterTuple (a.eval arithTargetInterp γ) (φ.eval arithTargetInterp γ)
          (n.eval arithTargetInterp γ)) := by
  induction τs with
  | nil => cases projs; rfl
  | cons τ _ ih =>
    rcases projs with _ | ⟨proj, projs'⟩
    exact Prod.ext (eval_cpsIterTerm αs τ n a φ γ (proj.eval arithTargetInterp γ)) (ih projs')

/-- Simultaneous primitive recursion term tuple computing `iterTuple a φ n` for any tuple `αs`
using only single-type `recConst`. -/
@[expose]
def iterTermTuple {αs : List (StarType ArithGround)}
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs)) :
    StarTermTuple ArithTargetConst Γ αs :=
  applyCpsToProjs αs n a φ (StarTermTuple.ofClosed (ClosedStarTermTuple.idTuple αs))

@[simp]
theorem eval_iterTermTuple {αs : List (StarType ArithGround)}
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    (γ : TupleVal arithGroundCarrier Γ) :
    (iterTermTuple n a φ).eval arithTargetInterp γ = iterTuple
      (a.eval arithTargetInterp γ) (φ.eval arithTargetInterp γ) (n.eval arithTargetInterp γ) := by
  rw [iterTermTuple, eval_applyCpsToProjs, StarTermTuple.eval_ofClosed,
    ClosedStarTermTuple.eval_idTuple]

private lemma mem_natRec_union {α : Type} (f : ℕ → NonemptyFinSet α) (k n : ℕ) (hk : k ≤ n)
    {x : α} (hx : x ∈ f k) : x ∈ Nat.rec (motive := fun _ ↦ NonemptyFinSet α) (f 0)
      (fun i s ↦ NonemptyFinSet.union s (f (i + 1))) n := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp hk; exact hx
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hk with h | rfl
    · exact NonemptyFinSet.mem_union_left (ih h)
    · exact NonemptyFinSet.mem_union_right hx

/-- Component-wise finite prefix image `{g 0, g 1, ..., g n} : starTuple αs`. -/
@[expose]
def prefixImageTermTuple : {αs : List (StarType ArithGround)} →
    StarTerm ArithTargetConst Γ (.ground .nat) →
    StarTermTuple ArithTargetConst Γ (funTuple [.ground .nat] αs) →
    StarTermTuple ArithTargetConst Γ (starTuple αs)
  | [], _, .nil => .nil
  | τ :: _, n, .cons g gs =>
      let step : StarTerm ArithTargetConst Γ (.arrow (.ground .nat) (.arrow (.star τ) (.star τ))) :=
        .lam (.lam (.union (.var .here)
          (.singleton (.app g.weaken.weaken (.app (.const .succ) (.var (.there .here)))))))
      .cons (.app (.app (.app (.const (.recConst (.star τ))) n)
        (StarTerm.singleton (.app g (.const .zero)))) step) (prefixImageTermTuple n gs)

theorem mem_eval_prefixImageTermTuple {αs : List (StarType ArithGround)}
    (n : StarTerm ArithTargetConst Γ (.ground .nat))
    (gs : StarTermTuple ArithTargetConst Γ (funTuple [.ground .nat] αs))
    (γ : TupleVal arithGroundCarrier Γ) (k : ℕ) (hk : k ≤ (n.eval arithTargetInterp γ : ℕ)) :
    TupleVal.mem (TupleVal.applyTuple (gs.eval arithTargetInterp γ) (k, PUnit.unit))
      ((prefixImageTermTuple n gs).eval arithTargetInterp γ) := by
  induction αs with
  | nil => trivial
  | cons τ αs ih =>
    rcases gs with _ | ⟨g, gs'⟩
    let gVal : ℕ → τ.eval arithGroundCarrier := g.eval arithTargetInterp γ
    have hrec := mem_natRec_union (fun i ↦ NonemptyFinSet.singleton (gVal i)) k
      (n.eval arithTargetInterp γ) hk (NonemptyFinSet.mem_singleton.mpr rfl)
    have hSeq : (((prefixImageTermTuple (αs := τ :: αs) n (.cons g gs')).eval
          arithTargetInterp γ).1 : NonemptyFinSet (τ.eval arithGroundCarrier)) =
        Nat.rec (motive := fun _ ↦ NonemptyFinSet (τ.eval arithGroundCarrier))
          (NonemptyFinSet.singleton (gVal 0)) (fun i s ↦ NonemptyFinSet.union s
            (NonemptyFinSet.singleton (gVal (i + 1)))) (n.eval arithTargetInterp γ) := by
      change Nat.rec (motive := fun _ ↦ NonemptyFinSet (τ.eval arithGroundCarrier))
          (NonemptyFinSet.singleton (gVal 0)) _ (n.eval arithTargetInterp γ) = _
      congr 1; funext i s; erw [StarTerm.eval_lam]; dsimp only; erw [StarTerm.eval_lam]; dsimp only
      erw [StarTerm.eval_union, StarTerm.eval_var, StarVar.eval_here, StarTerm.eval_singleton,
        StarTerm.eval_app, StarTerm.eval_weaken, StarTerm.eval_weaken, StarTerm.eval_app,
        StarTerm.eval_const, arithTargetInterp_constVal_succ, StarTerm.eval_var,
        StarVar.eval_there, StarVar.eval_here]; rfl
    have hhead : @Membership.mem (τ.eval arithGroundCarrier)
        (NonemptyFinSet (τ.eval arithGroundCarrier)) NonemptyFinSet.instMembership
        ((prefixImageTermTuple (αs := τ :: αs) n (.cons g gs')).eval arithTargetInterp γ).1
        (gVal k) := hSeq ▸ hrec
    exact ⟨hhead, ih gs'⟩

/-- Component-wise finite prefix union `⋃_{j ≤ n} h j : starTuple βs`. -/
@[expose]
def prefixUnionTermTuple : {βs : List (StarType ArithGround)} →
    StarTerm ArithTargetConst Γ (.ground .nat) →
    StarTermTuple ArithTargetConst Γ (funTuple [.ground .nat] (starTuple βs)) →
    StarTermTuple ArithTargetConst Γ (starTuple βs)
  | [], _, .nil => .nil
  | τ :: _, n, .cons h hs =>
      let step : StarTerm ArithTargetConst Γ (.arrow (.ground .nat) (.arrow (.star τ) (.star τ))) :=
        .lam (.lam (.union (.var .here)
          (.app h.weaken.weaken (.app (.const .succ) (.var (.there .here))))))
      .cons (.app (.app (.app (.const (.recConst (.star τ))) n) (StarTerm.app h (.const .zero)))
        step) (prefixUnionTermTuple n hs)

theorem mem_eval_prefixUnionTermTuple {βs : List (StarType ArithGround)}
    (n : StarTerm ArithTargetConst Γ (.ground .nat))
    (hs : StarTermTuple ArithTargetConst Γ (funTuple [.ground .nat] (starTuple βs)))
    (γ : TupleVal arithGroundCarrier Γ) (m : ℕ) (hm : m ≤ (n.eval arithTargetInterp γ : ℕ))
    {b : TupleVal arithGroundCarrier βs}
    (hb : TupleVal.mem b (TupleVal.applyTuple (hs.eval arithTargetInterp γ) (m, PUnit.unit))) :
    TupleVal.mem b ((prefixUnionTermTuple n hs).eval arithTargetInterp γ) := by
  induction βs with
  | nil => trivial
  | cons τ βs ih =>
    rcases hs with _ | ⟨h, hs'⟩; rcases b with ⟨x, b⟩
    let hVal : ℕ → NonemptyFinSet (τ.eval arithGroundCarrier) := h.eval arithTargetInterp γ
    have hrec := mem_natRec_union hVal m (n.eval arithTargetInterp γ) hm hb.1
    have hSeq : (((prefixUnionTermTuple (βs := τ :: βs) n (.cons h hs')).eval
          arithTargetInterp γ).1 : NonemptyFinSet (τ.eval arithGroundCarrier)) =
        Nat.rec (motive := fun _ ↦ NonemptyFinSet (τ.eval arithGroundCarrier)) (hVal 0)
          (fun i s ↦ NonemptyFinSet.union s (hVal (i + 1))) (n.eval arithTargetInterp γ) := by
      change Nat.rec (motive := fun _ ↦ NonemptyFinSet (τ.eval arithGroundCarrier))
          (hVal 0) _ (n.eval arithTargetInterp γ) = _
      congr 1; funext i s; erw [StarTerm.eval_lam]; dsimp only; erw [StarTerm.eval_lam]; dsimp only
      erw [StarTerm.eval_union, StarTerm.eval_var, StarVar.eval_here, StarTerm.eval_app,
        StarTerm.eval_weaken, StarTerm.eval_weaken, StarTerm.eval_app, StarTerm.eval_const,
        arithTargetInterp_constVal_succ, StarTerm.eval_var, StarVar.eval_there,
        StarVar.eval_here]; rfl
    have hhead : @Membership.mem (τ.eval arithGroundCarrier)
        (NonemptyFinSet (τ.eval arithGroundCarrier)) NonemptyFinSet.instMembership
        ((prefixUnionTermTuple (βs := τ :: βs) n (.cons h hs')).eval arithTargetInterp γ).1
        x := hSeq ▸ hrec
    exact ⟨hhead, ih hs' hb.2⟩

/-- Semantic currying of a function `TupleVal G σs → TupleVal G τs` into
`TupleVal G (funTuple σs τs)`. -/
@[expose]
def curryFunTuple {W : Type u} {G : W → Type v} {σs : List (StarType W)} :
    {τs : List (StarType W)} → (TupleVal G σs → TupleVal G τs) → TupleVal G (funTuple σs τs)
  | [], _ => PUnit.unit
  | _ :: _, f => (TupleVal.curryArrowList (fun x ↦ (f x).1), curryFunTuple (fun x ↦ (f x).2))

@[simp]
theorem applyTuple_curryFunTuple {W : Type u} {G : W → Type v} {σs τs : List (StarType W)}
    (f : TupleVal G σs → TupleVal G τs) (x : TupleVal G σs) :
    TupleVal.applyTuple (curryFunTuple f) x = f x := by
  induction τs with
  | nil => cases f x; rfl
  | cons _ _ ih =>
    simp only [curryFunTuple, TupleVal.applyTuple_cons, TupleVal.applyArrowList_curryArrowList]
    exact Prod.ext rfl (ih (fun y ↦ (f y).2))

private lemma eq_curryFunTuple_of_applyTuple {σs : List (StarType ArithGround)} :
    ∀ {τs : List (StarType ArithGround)} (f : TupleVal arithGroundCarrier (funTuple σs τs))
      (g : TupleVal arithGroundCarrier σs → TupleVal arithGroundCarrier τs),
      (∀ x, TupleVal.applyTuple f x = g x) → f = curryFunTuple g
  | [], f, _, _ => by cases f; rfl
  | _ :: _, (f₀, fs), g, hfg =>
    Prod.ext (curryArrowList_eq_of_applyArrowList f₀ (fun x ↦ (g x).1)
      (fun x ↦ congrArg Prod.fst (hfg x))).symm
      (eq_curryFunTuple_of_applyTuple fs (fun x ↦ (g x).2) (fun x ↦ congrArg Prod.snd (hfg x)))

/-- Semantic backward-indexed sequence $C_m = B_{n - m}$ defined by $C_0 = \{b\}$ and
$C_{m+1} = \bigcup_{b' \in C_m} B((n - 1) - m, a_{(n - 1) - m}, b')$. -/
@[expose]
def backwardSeq {αs βs : List (StarType ArithGround)} (n : ℕ) (a : TupleVal arithGroundCarrier αs)
    (φ : TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs))
    (B : TupleVal arithGroundCarrier (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)))
    (b : TupleVal arithGroundCarrier βs) : ℕ → TupleVal arithGroundCarrier (starTuple βs)
  | 0 => TupleVal.singletonTuple b
  | m + 1 =>
      let idx := (n - 1) - m
      TupleVal.biUnionTuple (backwardSeq n a φ B b m)
        (curryFunTuple fun b' ↦ TupleVal.applyTuple B (idx, TupleVal.append (iterTuple a φ idx) b'))

/-- Star-calculus step term tuple realizing one backward union step of `backwardSeq`. -/
@[expose]
def backwardStepTermTuple (αs βs : List (StarType ArithGround))
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    (B : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs))) :
    StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: starTuple βs) (starTuple βs)) :=
  let Γ₀ : List (StarType ArithGround) := .ground .nat :: Γ
  let Γ₁ : List (StarType ArithGround) := (starTuple βs).reverseAux Γ₀
  let m₁ : StarTerm ArithTargetConst Γ₁ (.ground .nat) :=
    (StarTerm.var (C := ArithTargetConst) (Γ := Γ₀) .here).weakenRev (starTuple βs)
  let S₁ : StarTermTuple ArithTargetConst Γ₁ (starTuple βs) :=
    StarTermTuple.varsRevPrefix (starTuple βs) Γ₀
  let idx₁ : StarTerm ArithTargetConst Γ₁ (.ground .nat) :=
    .app (.app natSubTerm (.app natPredTerm (n.weaken.weakenRev (starTuple βs)))) m₁
  let aIdx₁ : StarTermTuple ArithTargetConst Γ₁ αs :=
    iterTermTuple idx₁ (a.weaken.weakenRev (starTuple βs)) (φ.weaken.weakenRev (starTuple βs))
  let B₂ : StarTermTuple ArithTargetConst (βs.reverseAux Γ₁)
      (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)) :=
    (B.weaken.weakenRev (starTuple βs)).weakenRev βs
  let fn₂ : StarTermTuple ArithTargetConst Γ₁ (funTuple βs (starTuple βs)) :=
    StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple B₂ (.cons (idx₁.weakenRev βs)
      (StarTermTuple.append (aIdx₁.weakenRev βs) (StarTermTuple.varsRevPrefix βs Γ₁))))
  StarTermTuple.lamsTuple (σs := .ground .nat :: starTuple βs)
    (StarTermTuple.biUnionTermTuple (Γ := Γ₁) (σs := βs) (τs := βs) S₁ fn₂)

/-- Star-calculus term tuple computing `backwardSeq n a φ B b m`. -/
@[expose]
def backwardSeqTermTuple (αs βs : List (StarType ArithGround))
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    (B : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)))
    (b : StarTermTuple ArithTargetConst Γ βs) (m : StarTerm ArithTargetConst Γ (.ground .nat)) :
    StarTermTuple ArithTargetConst Γ (starTuple βs) :=
  iterTermTuple m (StarTermTuple.singletonTermTuple b) (backwardStepTermTuple αs βs n a φ B)

@[simp]
theorem eval_backwardSeqTermTuple (αs βs : List (StarType ArithGround))
    (n : StarTerm ArithTargetConst Γ (.ground .nat)) (a : StarTermTuple ArithTargetConst Γ αs)
    (φ : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs))
    (B : StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)))
    (b : StarTermTuple ArithTargetConst Γ βs) (m : StarTerm ArithTargetConst Γ (.ground .nat))
    (γ : TupleVal arithGroundCarrier Γ) :
    (backwardSeqTermTuple αs βs n a φ B b m).eval arithTargetInterp γ =
      backwardSeq (n.eval arithTargetInterp γ) (a.eval arithTargetInterp γ)
        (φ.eval arithTargetInterp γ) (B.eval arithTargetInterp γ)
        (b.eval arithTargetInterp γ) (m.eval arithTargetInterp γ) := by
  dsimp only [backwardSeqTermTuple]; rw [eval_iterTermTuple, StarTermTuple.eval_singletonTermTuple]
  have hgen : ∀ k : ℕ, iterTuple (TupleVal.singletonTuple (b.eval arithTargetInterp γ))
        ((backwardStepTermTuple αs βs n a φ B).eval arithTargetInterp γ) k =
      backwardSeq (n.eval arithTargetInterp γ) (a.eval arithTargetInterp γ)
        (φ.eval arithTargetInterp γ) (B.eval arithTargetInterp γ)
        (b.eval arithTargetInterp γ) k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterTuple_succ, ih]
      let kVal : (StarType.ground ArithGround.nat).eval arithGroundCarrier := k
      let inp : TupleVal arithGroundCarrier (.ground .nat :: starTuple βs) :=
        (kVal, backwardSeq (n.eval arithTargetInterp γ) (a.eval arithTargetInterp γ)
          (φ.eval arithTargetInterp γ) (B.eval arithTargetInterp γ)
          (b.eval arithTargetInterp γ) k)
      change TupleVal.applyTuple
        ((backwardStepTermTuple αs βs n a φ B).eval arithTargetInterp γ) inp = _
      dsimp only [backwardStepTermTuple]
      erw [StarTermTuple.eval_lamsTuple arithTargetInterp _ inp γ,
        StarTermTuple.eval_biUnionTermTuple, StarTermTuple.eval_varsRevPrefix]
      congr 1; refine eq_curryFunTuple_of_applyTuple _ _ fun b' ↦ ?_
      erw [StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
        StarTermTuple.eval_weakenRev, StarTermTuple.eval_weakenRev, StarTermTuple.eval_weaken,
        StarTermTuple.eval_cons, StarTerm.eval_weakenRev, StarTermTuple.eval_append,
        StarTermTuple.eval_varsRevPrefix, StarTermTuple.eval_weakenRev, eval_iterTermTuple,
        StarTerm.eval_app, StarTerm.eval_app, eval_natSubTerm, StarTerm.eval_app, eval_natPredTerm,
        StarTerm.eval_weakenRev, StarTerm.eval_weaken, StarTerm.eval_weakenRev,
        StarTerm.eval_var, StarVar.eval_here, StarTermTuple.eval_weakenRev,
        StarTermTuple.eval_weaken, StarTermTuple.eval_weakenRev, StarTermTuple.eval_weaken,
        Nat.pred_eq_sub_one]
  exact hgen (m.eval arithTargetInterp γ)

/-- Head projection of a non-empty star-term tuple. -/
@[expose] def StarTermTuple.head {W : Type u} {C : StarType W → Type v} {Γ : List (StarType W)}
    {τ : StarType W} {τs : List (StarType W)} : StarTermTuple C Γ (τ :: τs) → StarTerm C Γ τ
  | .cons t _ => t

/-- Tail projection of a non-empty star-term tuple. -/
@[expose] def StarTermTuple.tail {W : Type u} {C : StarType W → Type v} {Γ : List (StarType W)}
    {τ : StarType W} {τs : List (StarType W)} :
    StarTermTuple C Γ (τ :: τs) → StarTermTuple C Γ τs
  | .cons _ ts => ts

@[simp] lemma StarTermTuple.eval_head {W : Type u} {G : W → Type v} {C : StarType W → Type*}
    (I : StarTargetInterp G C) {Γ : List (StarType W)} {τ : StarType W} {τs : List (StarType W)}
    (xs : StarTermTuple C Γ (τ :: τs)) (γ : TupleVal G Γ) :
    xs.head.eval I γ = (xs.eval I γ).1 := by cases xs; rfl

@[simp] lemma StarTermTuple.eval_tail {W : Type u} {G : W → Type v} {C : StarType W → Type*}
    (I : StarTargetInterp G C) {Γ : List (StarType W)} {τ : StarType W} {τs : List (StarType W)}
    (xs : StarTermTuple C Γ (τ :: τs)) (γ : TupleVal G Γ) :
    xs.tail.eval I γ = (xs.eval I γ).2 := by cases xs; rfl

private def nilTuple : TupleVal arithGroundCarrier [] := PUnit.unit

private lemma eval_closed_lamsTuple {σs τs : List (StarType ArithGround)}
    (ts : StarTermTuple ArithTargetConst (σs.reverseAux []) τs)
    (a : TupleVal arithGroundCarrier σs) :
    (ClosedStarTermTuple.eval arithTargetInterp ts.lamsTuple).applyTuple a =
      ts.eval arithTargetInterp (a.appendRev nilTuple) :=
  ClosedStarTermTuple.eval_lamsTuple arithTargetInterp ts a

/-- Closed star-calculus witness bundle for mathematical induction on a formula with positive
witness tuple `αs`, negative witness tuple `βs`, and context positive witness tuple `γs`. -/
@[expose] def backwardIterWitness (γs αs βs : List (StarType ArithGround)) :
    ClosedStarTermTuple ArithTargetConst
      (funTuple ((γs ++ αs ++ (funTuple (.ground .nat :: αs) αs ++
          funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs))) ++ (.ground .nat :: βs))
        (starTuple βs ++ (.star (.ground .nat) :: (starTuple αs ++ starTuple βs)))) :=
  let inp : List (StarType ArithGround) := (γs ++ αs ++ (funTuple (.ground .nat :: αs) αs ++
    funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs))) ++ (.ground .nat :: βs)
  let Γ : List (StarType ArithGround) := inp.reverseAux []
  let vars := StarTermTuple.varsRevPrefix inp []
  let leftPart := vars.splitLeft; let nbPart := vars.splitRight
  let nTerm := nbPart.head; let bTerm := nbPart.tail; let aTerm := leftPart.splitLeft.splitRight
  let φTerm := leftPart.splitRight.splitLeft; let BTerm := leftPart.splitRight.splitRight
  let negZero := backwardSeqTermTuple αs βs nTerm aTerm φTerm BTerm bTerm (.const .zero)
  let posSet := prefixImageTermTuple nTerm (StarTermTuple.lamsTuple
    (σs := [StarType.ground ArithGround.nat])
    (iterTermTuple (Γ := .ground .nat :: Γ) (.var .here) aTerm.weaken φTerm.weaken))
  let negSet := prefixUnionTermTuple nTerm (StarTermTuple.lamsTuple
    (σs := [StarType.ground ArithGround.nat]) (backwardSeqTermTuple αs βs (Γ := .ground .nat :: Γ)
      nTerm.weaken aTerm.weaken φTerm.weaken BTerm.weaken bTerm.weaken (.var .here)))
  StarTermTuple.lamsTuple (StarTermTuple.append negZero
    (.cons (prefixNatTerm nTerm) (StarTermTuple.append posSet negSet)))

/-- Semantic specification of `backwardIterWitness`:
1. The base counter-witness tuple equals `backwardSeq n a φ B b 0`.
2. For all `k ≤ n`, `k` belongs to the natural-number witness set and `iterTuple a φ k` belongs
   component-wise to the positive witness set.
3. For all `m ≤ n`, every element of `backwardSeq n a φ B b m` belongs component-wise to the
   negative witness set. -/
theorem backwardIter_spec (γs αs βs : List (StarType ArithGround))
    (c : TupleVal arithGroundCarrier γs) (a : TupleVal arithGroundCarrier αs)
    (φ : TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs))
    (B : TupleVal arithGroundCarrier (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)))
    (n : ℕ) (b : TupleVal arithGroundCarrier βs) :
    let n' : (StarType.ground ArithGround.nat).eval arithGroundCarrier := n
    let nbVal : TupleVal arithGroundCarrier (.ground .nat :: βs) := (n', b)
    let inpVal := TupleVal.append (TupleVal.append (TupleVal.append c a)
      (TupleVal.append φ B)) nbVal
    let outVal := TupleVal.applyTuple
      (ClosedStarTermTuple.eval arithTargetInterp (backwardIterWitness γs αs βs)) inpVal
    let negZero := outVal.splitLeft; let natSet : NonemptyFinSet ℕ := outVal.splitRight.1
    let posSet := outVal.splitRight.2.splitLeft; let negSet := outVal.splitRight.2.splitRight
    negZero = backwardSeq n a φ B b 0 ∧
      (∀ k ≤ n, k ∈ natSet ∧ TupleVal.mem (iterTuple a φ k) posSet) ∧
      (∀ m ≤ n, ∀ b', TupleVal.mem b' (backwardSeq n a φ B b m) → TupleVal.mem b' negSet) := by
  intro n' nbVal inpVal outVal negZero natSet posSet negSet
  dsimp only [outVal, negZero, natSet, posSet, negSet]
  let inp : List (StarType ArithGround) := (γs ++ αs ++ (funTuple (.ground .nat :: αs) αs ++
    funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs))) ++ (.ground .nat :: βs)
  let vars := StarTermTuple.varsRevPrefix (C := ArithTargetConst) inp []
  let nbPart := vars.splitRight; let nTerm := nbPart.head; let bTerm := nbPart.tail
  let aTerm := vars.splitLeft.splitLeft.splitRight; let φTerm := vars.splitLeft.splitRight.splitLeft
  let BTerm := vars.splitLeft.splitRight.splitRight
  let γ : TupleVal arithGroundCarrier (inp.reverseAux []) := inpVal.appendRev nilTuple
  have hvars : vars.eval arithTargetInterp γ = inpVal :=
    StarTermTuple.eval_varsRevPrefix arithTargetInterp inp [] inpVal nilTuple
  have hn : nTerm.eval arithTargetInterp γ = n' := by
    simp only [nTerm, StarTermTuple.eval_head, nbPart, StarTermTuple.eval_splitRight, hvars,
      inpVal, TupleVal.splitRight_append]; rfl
  have hb : bTerm.eval arithTargetInterp γ = b := by
    simp only [bTerm, StarTermTuple.eval_tail, nbPart, StarTermTuple.eval_splitRight, hvars,
      inpVal, TupleVal.splitRight_append]; rfl
  have ha : aTerm.eval arithTargetInterp γ = a := by
    simp only [aTerm, StarTermTuple.eval_splitRight, StarTermTuple.eval_splitLeft, hvars,
      inpVal, TupleVal.splitLeft_append, TupleVal.splitRight_append]
  have hφ : φTerm.eval arithTargetInterp γ = φ := by
    simp only [φTerm, StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, hvars,
      inpVal, TupleVal.splitLeft_append, TupleVal.splitRight_append]
  have hB : BTerm.eval arithTargetInterp γ = B := by
    simp only [BTerm, StarTermTuple.eval_splitRight, StarTermTuple.eval_splitLeft, hvars,
      inpVal, TupleVal.splitLeft_append, TupleVal.splitRight_append]
  dsimp only [backwardIterWitness]
  erw [eval_closed_lamsTuple, StarTermTuple.eval_append, StarTermTuple.eval_cons,
    StarTermTuple.eval_append, TupleVal.splitLeft_append, TupleVal.splitRight_append,
    TupleVal.splitLeft_append, TupleVal.splitRight_append]
  refine ⟨by rw [eval_backwardSeqTermTuple, hn, ha, hφ, hB, hb]; rfl, ?_, ?_⟩
  · intro k hk
    refine ⟨(mem_eval_prefixNatTerm nTerm γ k).mpr (hn ▸ hk), ?_⟩
    let gTerm := StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat]) (iterTermTuple
      (Γ := .ground .nat :: inp.reverseAux []) (.var .here) aTerm.weaken φTerm.weaken)
    rw [← show TupleVal.applyTuple (gTerm.eval arithTargetInterp γ) (k, PUnit.unit) =
        iterTuple a φ k from by
      dsimp only [gTerm]; erw [StarTermTuple.eval_lamsTuple, eval_iterTermTuple,
        StarTermTuple.eval_weaken, StarTermTuple.eval_weaken, ha, hφ]; rfl]
    exact mem_eval_prefixImageTermTuple nTerm gTerm γ k (hn ▸ hk)
  · intro m hm b' hb'
    let hTerm := StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
      (backwardSeqTermTuple αs βs (Γ := .ground .nat :: inp.reverseAux []) nTerm.weaken
        aTerm.weaken φTerm.weaken BTerm.weaken bTerm.weaken (.var .here))
    refine mem_eval_prefixUnionTermTuple nTerm hTerm γ m (hn ▸ hm) ?_
    rwa [show TupleVal.applyTuple (hTerm.eval arithTargetInterp γ) (m, PUnit.unit) =
        backwardSeq n a φ B b m from by
      dsimp only [hTerm]; erw [StarTermTuple.eval_lamsTuple, eval_backwardSeqTermTuple,
        StarTerm.eval_weaken, StarTermTuple.eval_weaken, StarTermTuple.eval_weaken,
        StarTermTuple.eval_weaken, StarTermTuple.eval_weaken, hn, ha, hφ, hB, hb]; rfl]

end ArithStarCombinators

/-! ### Soundness of $\mathbf{HA}^\omega$ under precise-ground interpretations and
$\mathcal{I}^{\mathrm{pp}}$ -/

section PreciseGroundSoundness

/-- Bridge lemma: to establish `B.IsIInterpretable arithTargetInterp arithWitDomain φ` for a
closed or open formula `φ`, it suffices to construct closed star-calculus witness terms `q` and `t`
and verify `B.typeCtxInterp Δ env c (q c b) → B.iInterp φ env (t c) b`. -/
theorem isUInterpretable_iClosure_of_uInterp
    (B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds
      ArithGround arithGroundCarrier)
    {Δ : List ArithType} (φ : SrcFormula arithLang Δ)
    (q : ClosedStarTermTuple ArithTargetConst
      (funTuple (B.typeCtxPosTypes Δ ++ B.iNegTypes φ) (starTuple (B.typeCtxNegTypes Δ))))
    (t : ClosedStarTermTuple ArithTargetConst (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes φ)))
    (h : ∀ (env : SrcEnv fullArithStructure Δ)
      (c : TupleVal arithGroundCarrier (B.typeCtxPosTypes Δ))
      (b : TupleVal arithGroundCarrier (B.iNegTypes φ)),
      B.typeCtxInterp Δ env c
        (TupleVal.applyTuple (ClosedStarTermTuple.eval arithTargetInterp q) (TupleVal.append c b)) →
      B.iInterp φ env (TupleVal.applyTuple (ClosedStarTermTuple.eval arithTargetInterp t) c) b) :
    B.IsIInterpretable arithTargetInterp arithWitDomain φ :=
  (B.isIInterpretable_iff arithTargetInterp arithWitDomain φ).mpr
    ⟨q, t, fun env c b _ _ hctx ↦ h env c b hctx⟩

private abbrev ArithBaseInterp :=
  BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds ArithGround
    arithGroundCarrier

private abbrev tvCast {σs τs : List (StarType ArithGround)} (h : σs = τs)
    (x : TupleVal arithGroundCarrier σs) : TupleVal arithGroundCarrier τs :=
  cast (congrArg (TupleVal arithGroundCarrier) h) x

private lemma cast_heq_left_arith {α β : Type} (h : α = β) (x : α) : HEq (cast h x) x := by
  subst h; exact HEq.rfl

private lemma tvCast_heq {σs τs : List (StarType ArithGround)} (h : σs = τs)
    (x : TupleVal arithGroundCarrier σs) : HEq (tvCast h x) x := cast_heq_left_arith _ x

private lemma iInterp_heq_congr (B : ArithBaseInterp)
    {Δ₁ Δ₂ : List ArithType} {φ₁ : SrcFormula arithLang Δ₁} {φ₂ : SrcFormula arithLang Δ₂}
    {env₁ : SrcEnv fullArithStructure Δ₁} {env₂ : SrcEnv fullArithStructure Δ₂}
    {p₁ : TupleVal arithGroundCarrier (B.iPosTypes φ₁)}
    {p₂ : TupleVal arithGroundCarrier (B.iPosTypes φ₂)}
    {q₁ : TupleVal arithGroundCarrier (B.iNegTypes φ₁)}
    {q₂ : TupleVal arithGroundCarrier (B.iNegTypes φ₂)}
    (hΔ : Δ₁ = Δ₂) (hφ : HEq φ₁ φ₂) (henv : HEq env₁ env₂) (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    B.iInterp φ₁ env₁ p₁ q₁ ↔ B.iInterp φ₂ env₂ p₂ q₂ := by
  subst hΔ; cases hφ; cases henv; cases hp; cases hq; rfl

private lemma uInterp_heq_congr_arith (B : ArithBaseInterp)
    {Δ₁ Δ₂ : List ArithType} {φ₁ : SrcFormula arithLang.withTypePreds Δ₁}
    {φ₂ : SrcFormula arithLang.withTypePreds Δ₂}
    {env₁ : SrcEnv fullArithStructure.toWithTypePreds Δ₁}
    {env₂ : SrcEnv fullArithStructure.toWithTypePreds Δ₂}
    {p₁ : TupleVal arithGroundCarrier (B.posTypesF φ₁)}
    {p₂ : TupleVal arithGroundCarrier (B.posTypesF φ₂)}
    {q₁ : TupleVal arithGroundCarrier (B.negTypesF φ₁)}
    {q₂ : TupleVal arithGroundCarrier (B.negTypesF φ₂)}
    (hΔ : Δ₁ = Δ₂) (hφ : HEq φ₁ φ₂) (henv : HEq env₁ env₂) (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    B.uInterp φ₁ env₁ p₁ q₁ ↔ B.uInterp φ₂ env₂ p₂ q₂ := by
  subst hΔ; cases hφ; cases henv; cases hp; cases hq; rfl

private lemma iInterp_subst_succ_cast (B : ArithBaseInterp)
    {Δ : List ArithType} (A : SrcFormula arithLang (.ground .nat :: Δ)) (k : ℕ)
    (env : SrcEnv fullArithStructure Δ) (p : TupleVal arithGroundCarrier (B.iPosTypes A))
    (q : TupleVal arithGroundCarrier (B.iNegTypes A)) :
    let θ : SrcSubst arithLang (.ground .nat :: Δ) (.ground .nat :: Δ) := fun {_} v ↦
      match v with | .here => ArithTerm.succ (.var .here) | .there w => .var (.there w)
    B.iInterp (A.subst θ) (k, env) (tvCast (B.iPosTypes_subst θ A).symm p)
      (tvCast (B.iNegTypes_subst θ A).symm q) ↔ B.iInterp A (k + 1, env) p q := by
  intro θ
  let θ' : SrcSubst arithLang.withTypePreds (.ground .nat :: Δ) (.ground .nat :: Δ) :=
    SrcSubst.toWithTypePreds θ
  have hrel := SrcFormula.relativize_subst θ A
  have hp_eq : B.iPosTypes (A.subst θ) = B.posTypesF (SrcFormula.subst θ' A.relativize) := by
    rw [BaseInterp.iPosTypes_def, hrel]
  have hq_eq : B.iNegTypes (A.subst θ) = B.negTypesF (SrcFormula.subst θ' A.relativize) := by
    rw [BaseInterp.iNegTypes_def, hrel]
  have htail : ∀ {Θ : List ArithType} (eΘ : SrcEnv fullArithStructure Θ)
      (ψ : SrcSubst arithLang.withTypePreds Θ (.ground .nat :: Δ)),
      (∀ {σ} (v : SrcVar Θ σ), (ψ v).eval fullArithStructure.toWithTypePreds (k, env) =
        SrcVar.eval fullArithStructure.toWithTypePreds v eΘ) →
      SrcEnv.compSubst fullArithStructure.toWithTypePreds ψ (k, env) = eΘ := by
    intro Θ; induction Θ with
    | nil => intro eΘ _ _; cases eΘ; rfl
    | cons _ _ ih =>
      intro ⟨_, _⟩ ψ hψ
      exact Prod.ext (hψ .here) (ih _ (fun w ↦ ψ (.there w)) (fun w ↦ hψ (.there w)))
  have henv : SrcEnv.compSubst fullArithStructure.toWithTypePreds θ' (k, env) =
      ((k + 1 : ℕ), env) :=
    Prod.ext rfl (htail env (fun w ↦ θ' (.there w))
      (fun w ↦ by dsimp only [θ']; rw [SrcSubst.toWithTypePreds_apply]; rfl))
  exact (uInterp_heq_congr_arith B rfl (heq_of_eq hrel) HEq.rfl
    (cast_heq_left_arith _ _).symm (cast_heq_left_arith _ _).symm).trans
    ((B.uInterp_subst θ' A.relativize (k, env)
      (tvCast hp_eq (tvCast (B.iPosTypes_subst θ A).symm p))
      (tvCast hq_eq (tvCast (B.iNegTypes_subst θ A).symm q))).trans
      (uInterp_heq_congr_arith B rfl HEq.rfl (heq_of_eq henv)
        ((cast_heq_left_arith _ _).trans ((cast_heq_left_arith _ _).trans
          (cast_heq_left_arith _ _)))
        ((cast_heq_left_arith _ _).trans ((cast_heq_left_arith _ _).trans
          (cast_heq_left_arith _ _)))))

private def singleTuple {τ : StarType ArithGround} (x : τ.eval arithGroundCarrier) :
    TupleVal arithGroundCarrier [τ] := (x, nilTuple)

private lemma eval_lamsTuple_single {Γ τs : List (StarType ArithGround)}
    {τ : StarType ArithGround} (ts : StarTermTuple ArithTargetConst ([τ].reverseAux Γ) τs)
    (x : τ.eval arithGroundCarrier) (γ : TupleVal arithGroundCarrier Γ) :
    TupleVal.applyTuple ((StarTermTuple.lamsTuple ts).eval arithTargetInterp γ) (singleTuple x) =
      ts.eval arithTargetInterp (x, γ) :=
  StarTermTuple.eval_lamsTuple arithTargetInterp ts (singleTuple x) γ

private lemma splitLeft_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType ArithGround)} (hσ : σs₁ = σs₂)
    (hτ : τs₁ = τs₂) {x : TupleVal arithGroundCarrier (σs₁ ++ τs₁)}
    {y : TupleVal arithGroundCarrier (σs₂ ++ τs₂)} (hxy : HEq x y) :
    HEq (TupleVal.splitLeft x) (TupleVal.splitLeft y) := by subst hσ hτ; cases hxy; exact HEq.rfl

private lemma splitRight_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType ArithGround)} (hσ : σs₁ = σs₂)
    (hτ : τs₁ = τs₂) {x : TupleVal arithGroundCarrier (σs₁ ++ τs₁)}
    {y : TupleVal arithGroundCarrier (σs₂ ++ τs₂)} (hxy : HEq x y) :
    HEq (TupleVal.splitRight x) (TupleVal.splitRight y) := by subst hσ hτ; cases hxy; exact HEq.rfl

private lemma append_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType ArithGround)} (hσ : σs₁ = σs₂)
    (hτ : τs₁ = τs₂) {x₁ : TupleVal arithGroundCarrier σs₁} {x₂ : TupleVal arithGroundCarrier σs₂}
    (hx : HEq x₁ x₂) {y₁ : TupleVal arithGroundCarrier τs₁} {y₂ : TupleVal arithGroundCarrier τs₂}
    (hy : HEq y₁ y₂) : HEq (TupleVal.append x₁ y₁) (TupleVal.append x₂ y₂) := by
  subst hσ hτ; cases hx; cases hy; exact HEq.rfl

private lemma applyTuple_heq {σs₁ σs₂ τs₁ τs₂ : List (StarType ArithGround)} (hσ : σs₁ = σs₂)
    (hτ : τs₁ = τs₂) {f₁ : TupleVal arithGroundCarrier (funTuple σs₁ τs₁)}
    {f₂ : TupleVal arithGroundCarrier (funTuple σs₂ τs₂)} (hf : HEq f₁ f₂)
    {x₁ : TupleVal arithGroundCarrier σs₁} {x₂ : TupleVal arithGroundCarrier σs₂} (hx : HEq x₁ x₂) :
    HEq (TupleVal.applyTuple f₁ x₁) (TupleVal.applyTuple f₂ x₂) := by
  subst hσ hτ; cases hf; cases hx; exact HEq.rfl

private lemma mem_heq {τs₁ τs₂ : List (StarType ArithGround)} (hτ : τs₁ = τs₂)
    {x₁ : TupleVal arithGroundCarrier τs₁} {x₂ : TupleVal arithGroundCarrier τs₂} (hx : HEq x₁ x₂)
    {S₁ : TupleVal arithGroundCarrier (starTuple τs₁)}
    {S₂ : TupleVal arithGroundCarrier (starTuple τs₂)} (hS : HEq S₁ S₂) :
    TupleVal.mem x₁ S₁ ↔ TupleVal.mem x₂ S₂ := by subst hτ; cases hx; cases hS; rfl

private lemma pair_snd_heq {A B₁ B₂ : Type} {a : A} {b₁ : B₁} {b₂ : B₂} (hB : B₁ = B₂)
    (hb : HEq b₁ b₂) : HEq (a, b₁) (a, b₂) := by subst hB; cases hb; exact HEq.rfl

private lemma splitLeft_heq_of_nil_right {αs βs : List (StarType ArithGround)} (hβ : βs = [])
    (w : TupleVal arithGroundCarrier (αs ++ βs)) : HEq (TupleVal.splitLeft w) w := by
  subst hβ; induction αs with
  | nil => cases w; exact HEq.rfl
  | cons _ αs ih =>
    rcases w with ⟨x, xs⟩
    have hT : TupleVal arithGroundCarrier αs = TupleVal arithGroundCarrier (αs ++ []) := by
      rw [List.append_nil]
    have hEq : TupleVal.splitLeft xs = cast hT.symm xs :=
      eq_of_heq ((ih xs).trans (cast_heq_left_arith hT.symm xs).symm)
    change HEq (x, TupleVal.splitLeft xs) (x, xs); rw [hEq]
    exact pair_snd_heq hT (cast_heq_left_arith hT.symm xs)

private lemma mem_nil_cast {τs : List (StarType ArithGround)} (h : τs = [])
    (S : TupleVal arithGroundCarrier (starTuple τs)) :
    TupleVal.mem (tvCast h.symm PUnit.unit) S := by subst h; trivial

private lemma iInterp_and_elim_split (B : ArithBaseInterp)
    {Δ : List ArithType} {φ ψ : SrcFormula arithLang Δ} {env : SrcEnv fullArithStructure Δ}
    {σ₁ σ₂ τ₁ τ₂ : List (StarType ArithGround)} (hσ₁ : B.iPosTypes φ = σ₁)
    (hσ₂ : B.iPosTypes ψ = σ₂) (hτ₁ : B.iNegTypes φ = τ₁) (hτ₂ : B.iNegTypes ψ = τ₂)
    {a : TupleVal arithGroundCarrier (σ₁ ++ σ₂)} {b : TupleVal arithGroundCarrier (τ₁ ++ τ₂)}
    (hP : B.iPosTypes (φ.and ψ) = σ₁ ++ σ₂) (hN : B.iNegTypes (φ.and ψ) = τ₁ ++ τ₂)
    (h : B.iInterp (φ.and ψ) env (tvCast hP.symm a) (tvCast hN.symm b)) :
    B.iInterp φ env (tvCast hσ₁.symm a.splitLeft) (tvCast hτ₁.symm b.splitLeft) ∧
    B.iInterp ψ env (tvCast hσ₂.symm a.splitRight) (tvCast hτ₂.symm b.splitRight) := by
  subst hσ₁ hσ₂ hτ₁ hτ₂
  have hp : HEq (tvCast hP.symm a) (TupleVal.append a.splitLeft a.splitRight) :=
    (tvCast_heq _ a).trans (heq_of_eq (TupleVal.append_splitLeft_splitRight a).symm)
  have hq : HEq (tvCast hN.symm b) (TupleVal.append b.splitLeft b.splitRight) :=
    (tvCast_heq _ b).trans (heq_of_eq (TupleVal.append_splitLeft_splitRight b).symm)
  have h' := (iInterp_heq_congr B rfl HEq.rfl HEq.rfl hp hq).mp h
  erw [BaseInterp.iInterp_and, TupleVal.splitLeft_append, TupleVal.splitRight_append,
    TupleVal.splitLeft_append, TupleVal.splitRight_append] at h'; exact h'

private def impPairTerm {PΔ A₁ C₁ C₂ S₂ : List (StarType ArithGround)}
    (tLeft : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ A₁) C₁))
    (tRight : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ (A₁ ++ C₂)) S₂)) :
    ClosedStarTermTuple ArithTargetConst
      (funTuple PΔ (funTuple A₁ C₁ ++ funTuple (A₁ ++ C₂) S₂)) :=
  let phiΓ := PΔ.reverseAux []
  let cPhi : StarTermTuple ArithTargetConst phiΓ PΔ := StarTermTuple.varsRevPrefix PΔ []
  StarTermTuple.lamsTuple (StarTermTuple.append
    (StarTermTuple.lamsTuple (σs := A₁) (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed
      tLeft) (StarTermTuple.append (cPhi.weakenRev A₁) (StarTermTuple.varsRevPrefix A₁ phiΓ))))
    (StarTermTuple.lamsTuple (σs := A₁ ++ C₂) (StarTermTuple.applyTermTuple
      (StarTermTuple.ofClosed tRight) (StarTermTuple.append (cPhi.weakenRev (A₁ ++ C₂))
        (StarTermTuple.varsRevPrefix (A₁ ++ C₂) phiΓ)))))

private lemma imp_pair_eval {PΔ A₁ C₁ C₂ S₂ : List (StarType ArithGround)}
    (tLeft : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ A₁) C₁))
    (tRight : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ (A₁ ++ C₂)) S₂))
    (c : TupleVal arithGroundCarrier PΔ) :
    (∀ a : TupleVal arithGroundCarrier A₁, TupleVal.applyTuple (TupleVal.splitLeft
        (TupleVal.applyTuple ((impPairTerm tLeft tRight).eval arithTargetInterp) c)) a =
      TupleVal.applyTuple (tLeft.eval arithTargetInterp) (TupleVal.append c a)) ∧
    (∀ ad : TupleVal arithGroundCarrier (A₁ ++ C₂), TupleVal.applyTuple (TupleVal.splitRight
        (TupleVal.applyTuple ((impPairTerm tLeft tRight).eval arithTargetInterp) c)) ad =
      TupleVal.applyTuple (tRight.eval arithTargetInterp) (TupleVal.append c ad)) := by
  refine ⟨fun a ↦ ?_, fun ad ↦ ?_⟩ <;>
  · dsimp only [impPairTerm]; rw [eval_closed_lamsTuple]
    simp only [StarTermTuple.eval_append, TupleVal.splitLeft_append, TupleVal.splitRight_append,
      StarTermTuple.eval_lamsTuple, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed,
      StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]

private lemma imp_isIInterpretable_of_witness (B : ArithBaseInterp)
    {Δ : List ArithType} (Ant Succ : SrcFormula arithLang Δ)
    {A₁' A₂' C₁' C₂' S₂' : List (StarType ArithGround)}
    (hA₁ : B.iPosTypes Ant = A₁') (hA₂ : B.iNegTypes Ant = A₂')
    (hC₁ : B.iPosTypes Succ = C₁') (hC₂ : B.iNegTypes Succ = C₂') (hS₂ : S₂' = starTuple A₂')
    (tLeft : ClosedStarTermTuple ArithTargetConst (funTuple (B.typeCtxPosTypes Δ ++ A₁') C₁'))
    (tRight : ClosedStarTermTuple ArithTargetConst
      (funTuple (B.typeCtxPosTypes Δ ++ (A₁' ++ C₂')) S₂'))
    (h : ∀ (env : SrcEnv fullArithStructure Δ)
      (c : TupleVal arithGroundCarrier (B.typeCtxPosTypes Δ))
      (a : TupleVal arithGroundCarrier A₁') (d : TupleVal arithGroundCarrier C₂'),
      (∀ pb : TupleVal arithGroundCarrier A₂', TupleVal.mem pb (tvCast hS₂
          (TupleVal.applyTuple (tRight.eval arithTargetInterp)
            (TupleVal.append c (TupleVal.append a d)))) →
        B.iInterp Ant env (tvCast hA₁.symm a) (tvCast hA₂.symm pb)) →
      B.iInterp Succ env (tvCast hC₁.symm (TupleVal.applyTuple (tLeft.eval arithTargetInterp)
        (TupleVal.append c a))) (tvCast hC₂.symm d)) :
    B.IsIInterpretable arithTargetInterp arithWitDomain (Ant.imp Succ) := by
  have hPos : funTuple A₁' C₁' ++ funTuple (A₁' ++ C₂') S₂' = B.iPosTypes (Ant.imp Succ) := by
    simp only [BaseInterp.iPosTypes_imp, hA₁, hA₂, hC₁, hC₂, hS₂]
  have hNeg : A₁' ++ C₂' = B.iNegTypes (Ant.imp Succ) := by
    simp only [BaseInterp.iNegTypes_imp, hA₁, hC₂]
  let t : ClosedStarTermTuple ArithTargetConst
      (funTuple (B.typeCtxPosTypes Δ) (B.iPosTypes (Ant.imp Succ))) :=
    cast (congrArg (ClosedStarTermTuple ArithTargetConst ∘ funTuple (B.typeCtxPosTypes Δ)) hPos)
      (impPairTerm tLeft tRight)
  refine isUInterpretable_iClosure_of_uInterp B (Ant.imp Succ) (StarTermTuple.defaultTermTuple _) t
    (fun env c b_raw _ ↦ ?_)
  let b := tvCast hNeg.symm b_raw; have hb_heq : HEq b_raw b := (tvCast_heq _ _).symm
  have htEval : HEq (t.eval arithTargetInterp)
      ((impPairTerm tLeft tRight).eval arithTargetInterp) := by
    have hgen : ∀ {σs τs : List (StarType ArithGround)} (h : σs = τs)
        (u : ClosedStarTermTuple ArithTargetConst σs),
        HEq ((cast (congrArg (ClosedStarTermTuple ArithTargetConst) h) u).eval arithTargetInterp)
          (u.eval arithTargetInterp) := fun h u ↦ by subst h; exact HEq.rfl
    exact hgen (congrArg (funTuple (B.typeCtxPosTypes Δ)) hPos) (impPairTerm tLeft tRight)
  have hlhs : HEq (TupleVal.applyTuple (t.eval arithTargetInterp) c)
      (TupleVal.applyTuple ((impPairTerm tLeft tRight).eval arithTargetInterp) c) :=
    applyTuple_heq rfl hPos.symm htEval HEq.rfl
  have hS₂' := (congrArg starTuple hA₂).trans hS₂.symm
  have hlhsL : HEq (TupleVal.applyTuple (TupleVal.applyTuple (t.eval arithTargetInterp) c).splitLeft
      b_raw.splitLeft) (TupleVal.applyTuple (tLeft.eval arithTargetInterp)
      (TupleVal.append c b.splitLeft)) := by
    rw [← (imp_pair_eval tLeft tRight c).1 b.splitLeft]
    exact applyTuple_heq hA₁ hC₁ (splitLeft_heq (congrArg₂ funTuple hA₁ hC₁)
      (congrArg₂ funTuple (congrArg₂ (· ++ ·) hA₁ hC₂) hS₂') hlhs) (splitLeft_heq hA₁ hC₂ hb_heq)
  have hlhsR : HEq (TupleVal.applyTuple (TupleVal.applyTuple (t.eval arithTargetInterp)
      c).splitRight b_raw) (TupleVal.applyTuple (tRight.eval arithTargetInterp)
      (TupleVal.append c (TupleVal.append b.splitLeft b.splitRight))) := by
    rw [TupleVal.append_splitLeft_splitRight, ← (imp_pair_eval tLeft tRight c).2 b]
    exact applyTuple_heq (congrArg₂ (· ++ ·) hA₁ hC₂) hS₂' (splitRight_heq
      (congrArg₂ funTuple hA₁ hC₁) (congrArg₂ funTuple (congrArg₂ (· ++ ·) hA₁ hC₂) hS₂') hlhs)
      hb_heq
  rw [BaseInterp.iInterp_imp]; intro hAnt
  refine (iInterp_heq_congr B rfl HEq.rfl HEq.rfl ((tvCast_heq _ _).trans hlhsL.symm)
    ((tvCast_heq _ _).trans (splitRight_heq hA₁ hC₂ hb_heq).symm)).mp
    (h env c b.splitLeft b.splitRight (fun pb hpb ↦ (iInterp_heq_congr B rfl HEq.rfl HEq.rfl
      ((splitLeft_heq hA₁ hC₂ hb_heq).trans (tvCast_heq _ _).symm) HEq.rfl).mp
      (hAnt _ ((mem_heq hA₂ (tvCast_heq _ _) (hlhsR.trans (tvCast_heq hS₂ _).symm)).mpr hpb))))

private lemma all_ground_iInterp_iff (B : ArithBaseInterp) (X : ArithGround)
    (hPos : B.typePosTypes (.ground X) = [.ground X]) (hNeg : B.typeNegTypes (.ground X) = [])
    (hRel : ∀ (x : arithGroundCarrier X) (p : TupleVal arithGroundCarrier [.ground X])
      (q : TupleVal arithGroundCarrier []),
      B.typeRel (.ground X) x (tvCast hPos.symm p) (tvCast hNeg.symm q) ↔ x = p.1)
    {Δ : List ArithType} (F : SrcFormula arithLang (.ground X :: Δ))
    (env : SrcEnv fullArithStructure Δ)
    (fg : TupleVal arithGroundCarrier (funTuple [StarType.ground X] (B.iPosTypes F)))
    (xd : TupleVal arithGroundCarrier (StarType.ground X :: B.iNegTypes F))
    (hC₁ : B.iPosTypes (.all (.ground X) F) = funTuple [StarType.ground X] (B.iPosTypes F))
    (hC₂ : B.iNegTypes (.all (.ground X) F) = StarType.ground X :: B.iNegTypes F) :
    B.iInterp (.all (.ground X) F) env (tvCast hC₁.symm fg) (tvCast hC₂.symm xd) ↔
      B.iInterp F (xd.1, env) (TupleVal.applyTuple fg (xd.1, PUnit.unit)) xd.2 := by
  have hNil : funTuple (B.typePosTypes (.ground X) ++ B.iNegTypes F)
      (starTuple (B.typeNegTypes (.ground X))) = [] := by
    rw [hNeg, starTuple_nil, funTuple_nil_right]
  have hsp : TupleVal.splitLeft (σs := B.typePosTypes (.ground X)) (τs := B.iNegTypes F)
      (tvCast hC₂.symm xd) = tvCast hPos.symm (xd.1, PUnit.unit) :=
    eq_of_heq ((splitLeft_heq hPos rfl (tvCast_heq _ _)).trans (tvCast_heq _ _).symm)
  have hp : HEq (TupleVal.applyTuple (TupleVal.splitLeft
        (σs := funTuple (B.typePosTypes (.ground X)) (B.iPosTypes F))
        (τs := funTuple (B.typePosTypes (.ground X) ++ B.iNegTypes F)
          (starTuple (B.typeNegTypes (.ground X)))) (tvCast hC₁.symm fg))
      (TupleVal.splitLeft (σs := B.typePosTypes (.ground X)) (τs := B.iNegTypes F)
        (tvCast hC₂.symm xd))) (TupleVal.applyTuple fg (xd.1, PUnit.unit)) :=
    applyTuple_heq hPos rfl ((splitLeft_heq_of_nil_right hNil _).trans (tvCast_heq _ fg))
      (splitLeft_heq hPos rfl (tvCast_heq _ xd))
  have hq : HEq (TupleVal.splitRight (σs := B.typePosTypes (.ground X)) (τs := B.iNegTypes F)
      (tvCast hC₂.symm xd)) xd.2 := splitRight_heq hPos rfl (tvCast_heq _ xd)
  rw [BaseInterp.iInterp_all]; constructor
  · intro h
    have hgen : ∀ (τs : List (StarType ArithGround)), τs = [] →
        ∀ (u : TupleVal arithGroundCarrier τs), HEq u PUnit.unit := fun _ hτ u ↦ by
      subst hτ; cases u; exact HEq.rfl
    exact (iInterp_heq_congr B rfl HEq.rfl HEq.rfl hp hq).mp (h xd.1 (fun pv _ ↦ by
      have hr := (hRel xd.1 (xd.1, PUnit.unit) PUnit.unit).mpr rfl
      have hpv : pv = tvCast hNeg.symm PUnit.unit :=
        eq_of_heq ((hgen _ hNeg pv).trans (tvCast_heq hNeg.symm PUnit.unit).symm)
      convert hr using 2; exact hsp))
  · intro h x hx
    obtain rfl : x = xd.1 := (hRel x (xd.1, PUnit.unit) PUnit.unit).mp (by
      have := hx _ (mem_nil_cast hNeg _); convert this using 2; exact hsp.symm)
    exact (iInterp_heq_congr B rfl HEq.rfl HEq.rfl hp hq).mpr h

private lemma applyTuple_funTuple_cons {τ : StarType ArithGround}
    {αs : List (StarType ArithGround)} :
    ∀ {βs : List (StarType ArithGround)} (f : TupleVal arithGroundCarrier (funTuple (τ :: αs) βs))
      (x : τ.eval arithGroundCarrier) (a : TupleVal arithGroundCarrier αs),
      TupleVal.applyTuple (TupleVal.applyTuple (tvCast (funTuple_append_left [τ] αs βs) f)
        (x, PUnit.unit)) a = TupleVal.applyTuple f (x, a)
  | [], _, _, _ => rfl
  | β :: βs, (f₀, fs), x, a => by
    let fpair : TupleVal arithGroundCarrier (funTuple (τ :: αs) (β :: βs)) := (f₀, fs)
    have hcons : tvCast (funTuple_append_left [τ] αs (β :: βs)) fpair =
        (f₀, tvCast (funTuple_append_left [τ] αs βs) fs) :=
      eq_of_heq ((tvCast_heq _ fpair).trans (pair_snd_heq
        (congrArg (TupleVal arithGroundCarrier) (funTuple_append_left [τ] αs βs))
        (tvCast_heq _ fs).symm))
    change TupleVal.applyTuple (TupleVal.applyTuple
      (tvCast (funTuple_append_left [τ] αs (β :: βs)) fpair) (x, PUnit.unit)) a = _
    rw [hcons]; exact Prod.ext rfl (applyTuple_funTuple_cons fs x a)

private lemma bool_cases_isIInterpretable (B : ArithBaseInterp)
    (hBoolPos : B.typePosTypes (.ground .bool) = [.ground .bool])
    (hBoolNeg : B.typeNegTypes (.ground .bool) = [])
    (hBoolRel : ∀ (b : Bool) (p : TupleVal arithGroundCarrier [.ground .bool])
      (q : TupleVal arithGroundCarrier []),
      B.typeRel (.ground .bool) b (tvCast hBoolPos.symm p) (tvCast hBoolNeg.symm q) ↔ b = p.1)
    {Δ : List ArithType} (D : SrcFormula arithLang (.ground .bool :: Δ)) :
    B.IsIInterpretable arithTargetInterp arithWitDomain
      ((SrcFormula.and (D.subst0 ArithTerm.boolZero) (D.subst0 ArithTerm.boolOne)).imp
        (.all (.ground .bool) D)) := by
  let PΔ := B.typeCtxPosTypes Δ; let αs := B.iPosTypes D; let βs := B.iNegTypes D
  let Ant := SrcFormula.and (D.subst0 ArithTerm.boolZero) (D.subst0 ArithTerm.boolOne)
  let Succ : SrcFormula arithLang Δ := .all (.ground .bool) D
  let A₁' := αs ++ αs; let A₂' := βs ++ βs
  let C₁' := funTuple [StarType.ground ArithGround.bool] αs
  let C₂' := StarType.ground ArithGround.bool :: βs; let S₂' := starTuple βs ++ starTuple βs
  have hA₁ : B.iPosTypes Ant = A₁' := by simp only [Ant, BaseInterp.iPosTypes_and,
    BaseInterp.iPosTypes_subst0, αs, A₁']
  have hA₂ : B.iNegTypes Ant = A₂' := by simp only [Ant, BaseInterp.iNegTypes_and,
    BaseInterp.iNegTypes_subst0, βs, A₂']
  have hC₁ : B.iPosTypes Succ = C₁' := by simp only [Succ, BaseInterp.iPosTypes_all, hBoolPos,
    hBoolNeg, starTuple_nil, funTuple_nil_right, List.append_nil, αs, C₁']
  have hC₂ : B.iNegTypes Succ = C₂' := by simp only [Succ, BaseInterp.iNegTypes_all, hBoolPos,
    List.cons_append, List.nil_append, βs, C₂']
  let a01 : StarTermTuple ArithTargetConst
      ([StarType.ground ArithGround.bool].reverseAux ((PΔ ++ A₁').reverseAux [])) A₁' :=
    (StarTermTuple.varsRevPrefix (PΔ ++ A₁') []).splitRight.weaken
  let tLeft : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ A₁') C₁') :=
    StarTermTuple.lamsTuple (σs := PΔ ++ A₁') (StarTermTuple.lamsTuple
      (σs := [StarType.ground ArithGround.bool])
      (condTermTuple (.var .here) a01.splitLeft a01.splitRight))
  let dR : StarTermTuple ArithTargetConst ((PΔ ++ (A₁' ++ C₂')).reverseAux []) βs :=
    (StarTermTuple.varsRevPrefix (C := ArithTargetConst)
      (PΔ ++ (A₁' ++ C₂')) []).splitRight.splitRight.tail
  let tRight : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ (A₁' ++ C₂')) S₂') :=
    StarTermTuple.lamsTuple (StarTermTuple.append (StarTermTuple.singletonTermTuple dR)
      (StarTermTuple.singletonTermTuple dR))
  refine imp_isIInterpretable_of_witness B Ant Succ hA₁ hA₂ hC₁ hC₂ (starTuple_append βs βs).symm
    tLeft tRight (fun env c a₀₁ bd hAnt ↦ ?_)
  have htR : TupleVal.applyTuple (tRight.eval arithTargetInterp)
      (TupleVal.append c (TupleVal.append a₀₁ bd)) =
      TupleVal.append (TupleVal.singletonTuple bd.2) (TupleVal.singletonTuple bd.2) := by
    dsimp only [tRight, dR]; rw [eval_closed_lamsTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_singletonTermTuple, StarTermTuple.eval_tail,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_splitRight,
      StarTermTuple.eval_varsRevPrefix, TupleVal.splitRight_append, TupleVal.splitRight_append]
  have hAnd := iInterp_and_elim_split B (B.iPosTypes_subst0 D ArithTerm.boolZero)
    (B.iPosTypes_subst0 D ArithTerm.boolOne) (B.iNegTypes_subst0 D ArithTerm.boolZero)
    (B.iNegTypes_subst0 D ArithTerm.boolOne) hA₁ hA₂ (hAnt (TupleVal.append bd.2 bd.2) (by
      rw [htR]; exact (TupleVal.mem_append bd.2 bd.2 _ _).mpr
        ⟨(TupleVal.mem_singletonTuple bd.2 bd.2).mpr rfl,
         (TupleVal.mem_singletonTuple bd.2 bd.2).mpr rfl⟩))
  have hD0 : B.iInterp D (true, env) a₀₁.splitLeft bd.2 :=
    (iInterp_heq_congr B rfl HEq.rfl (heq_of_eq (Prod.ext rfl rfl))
      ((cast_heq_left_arith _ _).trans (cast_heq_left_arith _ _))
      ((cast_heq_left_arith _ _).trans ((cast_heq_left_arith _ _).trans
        (heq_of_eq (TupleVal.splitLeft_append bd.2 bd.2))))).mp
      ((B.iInterp_subst0 D ArithTerm.boolZero env _ _).mp hAnd.1)
  have hD1 : B.iInterp D (false, env) a₀₁.splitRight bd.2 :=
    (iInterp_heq_congr B rfl HEq.rfl (heq_of_eq (Prod.ext rfl rfl))
      ((cast_heq_left_arith _ _).trans (cast_heq_left_arith _ _))
      ((cast_heq_left_arith _ _).trans ((cast_heq_left_arith _ _).trans
        (heq_of_eq (TupleVal.splitRight_append bd.2 bd.2))))).mp
      ((B.iInterp_subst0 D ArithTerm.boolOne env _ _).mp hAnd.2)
  refine (all_ground_iInterp_iff B .bool hBoolPos hBoolNeg hBoolRel D env _ bd hC₁ hC₂).mpr ?_
  change B.iInterp D (bd.1, env) (TupleVal.applyTuple (TupleVal.applyTuple
    (tLeft.eval arithTargetInterp) (TupleVal.append c a₀₁)) (singleTuple bd.1)) bd.2
  rw [show TupleVal.applyTuple (TupleVal.applyTuple (tLeft.eval arithTargetInterp)
      (TupleVal.append c a₀₁)) (singleTuple bd.1) = cond bd.1 a₀₁.splitLeft a₀₁.splitRight from by
    dsimp only [tLeft, a01]; erw [eval_closed_lamsTuple, eval_lamsTuple_single, eval_condTermTuple,
      StarTerm.eval_var, StarVar.eval_here, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_weaken, StarTermTuple.eval_splitRight,
      StarTermTuple.eval_varsRevPrefix, TupleVal.splitRight_append]]
  cases bd.1 <;> [exact hD1; exact hD0]

private lemma mem_nat_ind_rhs {αs βs : List (StarType ArithGround)}
    {b₀ : TupleVal arithGroundCarrier βs} {k : ℕ} {a₀ : TupleVal arithGroundCarrier αs}
    {b₁ : TupleVal arithGroundCarrier βs} {S₀ : TupleVal arithGroundCarrier (starTuple βs)}
    {N : NonemptyFinSet ℕ} {S₁ : TupleVal arithGroundCarrier (starTuple αs)}
    {S₂ : TupleVal arithGroundCarrier (starTuple βs)}
    (h0 : TupleVal.mem b₀ S₀) (hk : k ∈ N) (ha : TupleVal.mem a₀ S₁) (hb : TupleVal.mem b₁ S₂) :
    TupleVal.mem (TupleVal.append (σs := βs) (τs := .ground .nat :: (αs ++ βs)) b₀
        ((k : (StarType.ground ArithGround.nat).eval arithGroundCarrier), TupleVal.append a₀ b₁))
      (tvCast (by rw [starTuple_append, starTuple_cons, starTuple_append]) (TupleVal.append
        (σs := starTuple βs) (τs := .star (.ground .nat) :: (starTuple αs ++ starTuple βs)) S₀
        ((N : (StarType.star (.ground .nat)).eval arithGroundCarrier),
          TupleVal.append S₁ S₂))) := by
  let NS₁₂ : TupleVal arithGroundCarrier
      (starTuple (StarType.ground ArithGround.nat :: (αs ++ βs))) :=
    ((N : (StarType.star (.ground .nat)).eval arithGroundCarrier),
      tvCast (starTuple_append αs βs).symm (TupleVal.append S₁ S₂))
  let kab : TupleVal arithGroundCarrier (StarType.ground ArithGround.nat :: (αs ++ βs)) :=
    ((k : (StarType.ground ArithGround.nat).eval arithGroundCarrier), TupleVal.append a₀ b₁)
  refine (mem_heq rfl HEq.rfl ?_).mp ((TupleVal.mem_append b₀ kab S₀ NS₁₂).mpr
    ⟨h0, ⟨hk, (TupleVal.mem_append a₀ b₁ S₁ S₂).mpr ⟨ha, hb⟩⟩⟩)
  refine (tvCast_heq (starTuple_append βs (.ground .nat :: (αs ++ βs))).symm
    (TupleVal.append S₀ NS₁₂)).trans (HEq.trans ?_ (tvCast_heq _ _).symm)
  exact append_heq rfl (by rw [starTuple_cons, starTuple_append]) HEq.rfl
    (pair_snd_heq (congrArg (TupleVal arithGroundCarrier) (starTuple_append αs βs))
      (tvCast_heq (starTuple_append αs βs).symm (TupleVal.append S₁ S₂)))

private lemma iInterp_imp_elim_arith (B : ArithBaseInterp)
    {Δ : List ArithType} {φ ψ : SrcFormula arithLang Δ} {env : SrcEnv fullArithStructure Δ}
    {fg : TupleVal arithGroundCarrier (B.iPosTypes (φ.imp ψ))}
    {ad : TupleVal arithGroundCarrier (B.iNegTypes (φ.imp ψ))}
    (h : B.iInterp (φ.imp ψ) env fg ad)
    (hAnt : ∀ pb : TupleVal arithGroundCarrier (B.iNegTypes φ),
      TupleVal.mem pb (TupleVal.applyTuple fg.splitRight ad) →
      B.iInterp φ env ad.splitLeft pb) :
    B.iInterp ψ env (TupleVal.applyTuple fg.splitLeft ad.splitLeft) ad.splitRight := by
  rw [BaseInterp.iInterp_imp] at h; exact h hAnt

private lemma nat_ind_isIInterpretable (B : ArithBaseInterp)
    (hNatPos : B.typePosTypes (.ground .nat) = [.ground .nat])
    (hNatNeg : B.typeNegTypes (.ground .nat) = [])
    (hNatRel : ∀ (x : ℕ) (p : TupleVal arithGroundCarrier [.ground .nat])
      (q : TupleVal arithGroundCarrier []),
      B.typeRel (.ground .nat) x (tvCast hNatPos.symm p) (tvCast hNatNeg.symm q) ↔ x = p.1)
    {Δ : List ArithType} (A : SrcFormula arithLang (.ground .nat :: Δ)) :
    B.IsIInterpretable arithTargetInterp arithWitDomain
      ((SrcFormula.and (A.subst0 ArithTerm.zero) (.all (.ground .nat)
        (.imp A (A.subst (L := arithLang) (Γ := .ground .nat :: Δ) (Δ := .ground .nat :: Δ)
          (fun {_} v ↦ match v with
            | .here => ArithTerm.succ (.var .here)
            | .there w => .var (.there w)))))).imp (.all (.ground .nat) A)) := by
  let θ : SrcSubst arithLang (.ground .nat :: Δ) (.ground .nat :: Δ) := fun {_} v ↦
    match v with | .here => ArithTerm.succ (.var .here) | .there w => .var (.there w)
  let PΔ := B.typeCtxPosTypes Δ; let αs := B.iPosTypes A; let βs := B.iNegTypes A
  let A₁ := A.subst θ; let Step := A.imp A₁
  let AllStep : SrcFormula arithLang Δ := .all (.ground .nat) Step
  let Ant := SrcFormula.and (A.subst0 ArithTerm.zero) AllStep
  let Succ : SrcFormula arithLang Δ := .all (.ground .nat) A
  let Fφ := funTuple (.ground .nat :: αs) αs
  let FB := funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)
  let A₁' := αs ++ (Fφ ++ FB); let A₂' := βs ++ (.ground .nat :: (αs ++ βs))
  let C₁' := funTuple [StarType.ground ArithGround.nat] αs
  let C₂' := StarType.ground ArithGround.nat :: βs
  let S₂' := starTuple βs ++ (.star (.ground .nat) :: (starTuple αs ++ starTuple βs))
  have hPosStep : B.iPosTypes Step = funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs) := by
    simp only [Step, A₁, BaseInterp.iPosTypes_imp, BaseInterp.iPosTypes_subst,
      BaseInterp.iNegTypes_subst, αs, βs]
  have hNegStep : B.iNegTypes Step = αs ++ βs := by
    simp only [Step, A₁, BaseInterp.iNegTypes_imp, BaseInterp.iNegTypes_subst, αs, βs]
  have hAllStep₁ :
      B.iPosTypes AllStep = funTuple [StarType.ground ArithGround.nat] (B.iPosTypes Step) := by
    simp only [AllStep, BaseInterp.iPosTypes_all, hNatPos, hNatNeg, starTuple_nil,
      funTuple_nil_right, List.append_nil]
  have hAllStep₂ : B.iNegTypes AllStep = StarType.ground ArithGround.nat :: B.iNegTypes Step := by
    simp only [AllStep, BaseInterp.iNegTypes_all, hNatPos, List.cons_append, List.nil_append]
  have hPosAllStep : B.iPosTypes AllStep = Fφ ++ FB := by
    rw [hAllStep₁, hPosStep, funTuple_append_right, ← funTuple_append_left,
      ← funTuple_append_left, List.singleton_append, List.singleton_append]
  have hNegAllStep : B.iNegTypes AllStep = .ground .nat :: (αs ++ βs) := by rw [hAllStep₂, hNegStep]
  have hA₁ : B.iPosTypes Ant = A₁' := by
    simp only [Ant, BaseInterp.iPosTypes_and, BaseInterp.iPosTypes_subst0, hPosAllStep, αs, A₁']
  have hA₂ : B.iNegTypes Ant = A₂' := by
    simp only [Ant, BaseInterp.iNegTypes_and, BaseInterp.iNegTypes_subst0, hNegAllStep, βs, A₂']
  have hC₁ : B.iPosTypes Succ = C₁' := by
    simp only [Succ, BaseInterp.iPosTypes_all, hNatPos, hNatNeg, starTuple_nil,
      funTuple_nil_right, List.append_nil, αs, C₁']
  have hC₂ : B.iNegTypes Succ = C₂' := by
    simp only [Succ, BaseInterp.iNegTypes_all, hNatPos, List.cons_append, List.nil_append, βs, C₂']
  have hS₂ : S₂' = starTuple A₂' := by rw [starTuple_append, starTuple_cons, starTuple_append]
  let vL : StarTermTuple ArithTargetConst
      ([StarType.ground ArithGround.nat].reverseAux ((PΔ ++ A₁').reverseAux [])) A₁' :=
    (StarTermTuple.varsRevPrefix (PΔ ++ A₁') []).splitRight.weaken
  let tLeft : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ A₁') C₁') :=
    StarTermTuple.lamsTuple (σs := PΔ ++ A₁') (StarTermTuple.lamsTuple
      (σs := [StarType.ground ArithGround.nat])
      (iterTermTuple (.var .here) vL.splitLeft vL.splitRight.splitLeft))
  let vR := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (PΔ ++ (A₁' ++ C₂')) []
  let bwIn := StarTermTuple.append (StarTermTuple.append (StarTermTuple.append vR.splitLeft
    vR.splitRight.splitLeft.splitLeft) (StarTermTuple.append
      vR.splitRight.splitLeft.splitRight.splitLeft vR.splitRight.splitLeft.splitRight.splitRight))
    vR.splitRight.splitRight
  let bwOut := StarTermTuple.applyTermTuple
    (StarTermTuple.ofClosed (backwardIterWitness PΔ αs βs)) bwIn
  let tRight : ClosedStarTermTuple ArithTargetConst (funTuple (PΔ ++ (A₁' ++ C₂')) S₂') :=
    StarTermTuple.lamsTuple (StarTermTuple.append bwOut.splitRight.tail.splitRight bwOut.splitRight)
  refine imp_isIInterpretable_of_witness B Ant Succ hA₁ hA₂ hC₁ hC₂ hS₂ tLeft tRight
    (fun env c aAll nb hAnt ↦ ?_)
  let a := aAll.splitLeft; let φ := aAll.splitRight.splitLeft
  let B_step := aAll.splitRight.splitRight; let n : ℕ := nb.1; let b' := nb.2
  let inpVal := TupleVal.append
    (TupleVal.append (TupleVal.append c a) (TupleVal.append φ B_step)) nb
  let outVal := TupleVal.applyTuple
    (ClosedStarTermTuple.eval arithTargetInterp (backwardIterWitness PΔ αs βs)) inpVal
  let posSet := outVal.splitRight.2.splitLeft; let negSet := outVal.splitRight.2.splitRight
  let rhsTail : TupleVal arithGroundCarrier
      (.star (.ground .nat) :: (starTuple αs ++ starTuple βs)) :=
    (outVal.splitRight.1, TupleVal.append posSet negSet)
  have hspec := backwardIter_spec PΔ αs βs c a φ B_step n b'
  have htR : TupleVal.applyTuple (tRight.eval arithTargetInterp)
      (TupleVal.append c (TupleVal.append aAll nb)) = TupleVal.append negSet rhsTail := by
    have hbw : bwOut.eval arithTargetInterp
        ((TupleVal.append c (TupleVal.append aAll nb)).appendRev nilTuple) = outVal := by
      dsimp only [bwOut, bwIn, vR, A₁', C₂']; simp only [StarTermTuple.eval_applyTermTuple,
        StarTermTuple.eval_ofClosed, StarTermTuple.eval_append, StarTermTuple.eval_splitLeft,
        StarTermTuple.eval_splitRight, StarTermTuple.eval_varsRevPrefix, TupleVal.splitLeft_append,
        TupleVal.splitRight_append]; rfl
    have hsr : (bwOut.splitRight).eval arithTargetInterp
        ((TupleVal.append c (TupleVal.append aAll nb)).appendRev nilTuple) = rhsTail := by
      rw [StarTermTuple.eval_splitRight, hbw]
      exact Prod.ext rfl (TupleVal.append_splitLeft_splitRight _).symm
    dsimp only [tRight]; rw [eval_closed_lamsTuple, StarTermTuple.eval_append,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_tail, hsr, TupleVal.splitRight_append]
  have hb'_neg : TupleVal.mem b' negSet :=
    hspec.2.2 0 (Nat.zero_le n) b' ((TupleVal.mem_singletonTuple b' b').mpr rfl)
  have hBase : ∀ b₀, TupleVal.mem b₀ negSet → B.iInterp A ((0 : ℕ), env) a b₀ := fun b₀ hb₀ ↦ by
    let zb : TupleVal arithGroundCarrier (.ground .nat :: (αs ++ βs)) := ((0 : ℕ), a.append b')
    have hAnd := iInterp_and_elim_split B (B.iPosTypes_subst0 A ArithTerm.zero) hPosAllStep
      (B.iNegTypes_subst0 A ArithTerm.zero) hNegAllStep hA₁ hA₂ (hAnt (TupleVal.append b₀ zb) (by
        rw [htR]; exact mem_nat_ind_rhs hb₀ (hspec.2.1 0 (Nat.zero_le n)).1
          (hspec.2.1 0 (Nat.zero_le n)).2 hb'_neg))
    exact (iInterp_heq_congr B rfl HEq.rfl (heq_of_eq (Prod.ext rfl rfl))
      ((cast_heq_left_arith _ _).trans (cast_heq_left_arith _ _))
      ((cast_heq_left_arith _ _).trans ((cast_heq_left_arith _ _).trans
        (heq_of_eq (TupleVal.splitLeft_append b₀ zb))))).mp
      ((B.iInterp_subst0 A ArithTerm.zero env _ _).mp hAnd.1)
  have hStep : ∀ (j : ℕ), j ≤ n → ∀ (b₁ : TupleVal arithGroundCarrier βs),
      TupleVal.mem b₁ negSet → (∀ b₂, TupleVal.mem b₂
          (TupleVal.applyTuple B_step (j, TupleVal.append (iterTuple a φ j) b₁)) →
        B.iInterp A (j, env) (iterTuple a φ j) b₂) →
      B.iInterp A (j + 1, env) (iterTuple a φ (j + 1)) b₁ := fun j hj b₁ hb₁ ihj ↦ by
    let jb : TupleVal arithGroundCarrier (.ground .nat :: (αs ++ βs)) :=
      ((j : ℕ), TupleVal.append (iterTuple a φ j) b₁)
    let fgStep : TupleVal arithGroundCarrier (funTuple [.ground .nat] (B.iPosTypes Step)) :=
      tvCast (hPosAllStep.symm.trans hAllStep₁) aAll.splitRight
    let jnb : TupleVal arithGroundCarrier (StarType.ground ArithGround.nat :: B.iNegTypes Step) :=
      ((j : (StarType.ground ArithGround.nat).eval arithGroundCarrier),
        tvCast hNegStep.symm (TupleVal.append (iterTuple a φ j) b₁))
    have hAnd := iInterp_and_elim_split B (B.iPosTypes_subst0 A ArithTerm.zero) hPosAllStep
      (B.iNegTypes_subst0 A ArithTerm.zero) hNegAllStep hA₁ hA₂ (hAnt (TupleVal.append b' jb)
        (by rw [htR]; exact mem_nat_ind_rhs hb'_neg (hspec.2.1 j hj).1 (hspec.2.1 j hj).2 hb₁))
    have hAllj : B.iInterp AllStep env (tvCast hAllStep₁.symm fgStep)
        (tvCast hAllStep₂.symm jnb) := by
      refine (iInterp_heq_congr B rfl HEq.rfl HEq.rfl ?_ ?_).mp hAnd.2
      · exact (tvCast_heq _ aAll.splitRight).trans
          ((tvCast_heq _ aAll.splitRight).symm.trans (tvCast_heq _ fgStep).symm)
      · have hjnb1 : HEq (TupleVal.splitRight (σs := βs) (τs := .ground .nat :: (αs ++ βs))
            (b'.append jb)) (j, tvCast hNegStep.symm (TupleVal.append (iterTuple a φ j) b₁)) := by
          rw [TupleVal.splitRight_append]
          exact pair_snd_heq (congrArg (TupleVal arithGroundCarrier) hNegStep.symm)
            (tvCast_heq hNegStep.symm _).symm
        exact (tvCast_heq _ _).trans (hjnb1.trans (tvCast_heq hAllStep₂.symm jnb).symm)
    let φ' := tvCast (funTuple_append_left [StarType.ground ArithGround.nat] αs αs) φ
    let B' := tvCast
      (funTuple_append_left [StarType.ground ArithGround.nat] (αs ++ βs) (starTuple βs)) B_step
    let jUnit : TupleVal arithGroundCarrier [StarType.ground ArithGround.nat] := (j, PUnit.unit)
    let pStep_nat := TupleVal.append (TupleVal.applyTuple φ' jUnit) (TupleVal.applyTuple B' jUnit)
    have hpStep_heq : HEq (TupleVal.applyTuple fgStep jUnit) pStep_nat := by
      have hφB : HEq aAll.splitRight (TupleVal.append φ' B') := by
        have hsp : aAll.splitRight = TupleVal.append φ B_step :=
          (TupleVal.append_splitLeft_splitRight aAll.splitRight).symm
        rw [hsp]; exact append_heq (funTuple_append_left [StarType.ground ArithGround.nat] αs αs)
          (funTuple_append_left [StarType.ground ArithGround.nat] (αs ++ βs) (starTuple βs))
          (tvCast_heq _ φ).symm (tvCast_heq _ B_step).symm
      rw [show pStep_nat = TupleVal.applyTuple (tvCast (funTuple_append_right
          [StarType.ground ArithGround.nat] (funTuple αs αs) (funTuple (αs ++ βs)
            (starTuple βs))).symm (TupleVal.append φ' B')) jUnit from
        (TupleVal.applyTuple_append φ' B' jUnit).symm]
      exact applyTuple_heq rfl hPosStep
        ((tvCast_heq (hPosAllStep.symm.trans hAllStep₁) aAll.splitRight).trans
          (hφB.trans (tvCast_heq _ (TupleVal.append φ' B')).symm)) HEq.rfl
    have hStepj' : B.iInterp (A.imp A₁) (j, env) (tvCast hPosStep.symm pStep_nat)
        (tvCast hNegStep.symm (TupleVal.append (iterTuple a φ j) b₁)) :=
      (iInterp_heq_congr B rfl HEq.rfl HEq.rfl
        (hpStep_heq.trans (tvCast_heq hPosStep.symm pStep_nat).symm) HEq.rfl).mp
        ((all_ground_iInterp_iff B .nat hNatPos hNatNeg hNatRel Step env fgStep jnb
          hAllStep₁ hAllStep₂).mp hAllj)
    have hPos1 : funTuple (B.iPosTypes A) (B.iPosTypes A₁) = funTuple αs αs :=
      congrArg (funTuple αs) (B.iPosTypes_subst θ A)
    have hPos2 : funTuple (B.iPosTypes A ++ B.iNegTypes A₁) (starTuple (B.iNegTypes A)) =
        funTuple (αs ++ βs) (starTuple βs) := congrArg (funTuple · (starTuple βs)) hNegStep
    have hSplitL : (tvCast hNegStep.symm (TupleVal.append (iterTuple a φ j) b₁)).splitLeft =
        iterTuple a φ j := eq_of_heq
      ((splitLeft_heq rfl (B.iNegTypes_subst θ A) (tvCast_heq hNegStep.symm _)).trans
        (heq_of_eq (TupleVal.splitLeft_append _ _)))
    have hStepj'' := iInterp_imp_elim_arith B hStepj' (fun pb₂ hpb₂ ↦ by
      rw [hSplitL]; refine ihj pb₂ ?_
      rw [← applyTuple_funTuple_cons B_step j (TupleVal.append (iterTuple a φ j) b₁)]
      exact (mem_heq rfl HEq.rfl (applyTuple_heq hNegStep rfl
        ((splitRight_heq hPos1 hPos2 (tvCast_heq hPosStep.symm pStep_nat)).trans
          (heq_of_eq (TupleVal.splitRight_append _ _))) (tvCast_heq hNegStep.symm _))).mp hpb₂)
    refine (iInterp_subst_succ_cast B A j env (iterTuple a φ (j + 1)) b₁).mp ?_
    refine (iInterp_heq_congr B rfl HEq.rfl HEq.rfl ?_ ?_).mp hStepj''
    · rw [iterTuple_succ, ← applyTuple_funTuple_cons φ j (iterTuple a φ j)]
      exact (applyTuple_heq rfl (B.iPosTypes_subst θ A)
        ((splitLeft_heq hPos1 hPos2 (tvCast_heq hPosStep.symm pStep_nat)).trans
          (heq_of_eq (TupleVal.splitLeft_append _ _))) (heq_of_eq hSplitL)).trans
        (tvCast_heq _ _).symm
    · exact (splitRight_heq rfl (B.iNegTypes_subst θ A) (tvCast_heq hNegStep.symm _)).trans
        ((heq_of_eq (TupleVal.splitRight_append _ _)).trans (tvCast_heq _ b₁).symm)
  have hind : ∀ (j : ℕ), j ≤ n → ∀ (b₀ : TupleVal arithGroundCarrier βs),
      TupleVal.mem b₀ (backwardSeq n a φ B_step b' (n - j)) →
      B.iInterp A (j, env) (iterTuple a φ j) b₀ := fun j ↦ by
    induction j with
    | zero => intro _ b₀ hb₀; exact hBase b₀ (hspec.2.2 n (le_refl n) b₀ (by simpa using hb₀))
    | succ j ih =>
      intro hj b₀ hb₀
      refine hStep j (Nat.le_of_lt hj) b₀ (hspec.2.2 (n - (j + 1)) (Nat.sub_le n _) b₀ hb₀)
        (fun b₂ hb₂ ↦ ih (Nat.le_of_lt hj) b₂ ?_)
      rw [show n - j = n - (j + 1) + 1 by omega, backwardSeq,
        show n - 1 - (n - (j + 1)) = j by omega]
      exact TupleVal.mem_biUnionTuple_of_mem hb₀ (by rw [applyTuple_curryFunTuple]; exact hb₂)
  refine (all_ground_iInterp_iff B .nat hNatPos hNatNeg hNatRel A env _ nb hC₁ hC₂).mpr ?_
  change B.iInterp A (nb.1, env) (TupleVal.applyTuple (TupleVal.applyTuple
    (tLeft.eval arithTargetInterp) (TupleVal.append c aAll)) (singleTuple nb.1)) nb.2
  rw [show TupleVal.applyTuple (TupleVal.applyTuple (tLeft.eval arithTargetInterp)
      (TupleVal.append c aAll)) (singleTuple nb.1) = iterTuple a φ n from by
    dsimp only [tLeft, vL, A₁']; erw [eval_closed_lamsTuple, eval_lamsTuple_single,
      eval_iterTermTuple, StarTerm.eval_var, StarVar.eval_here, StarTermTuple.eval_splitLeft,
      StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, StarTermTuple.eval_weaken,
      StarTermTuple.eval_splitRight, StarTermTuple.eval_varsRevPrefix, TupleVal.splitRight_append]]
  exact hind n (le_refl n) b'
    (by rw [Nat.sub_self]; exact (TupleVal.mem_singletonTuple b' b').mpr rfl)

private lemma isIInterpretable_default (B : ArithBaseInterp)
    {Δ : List ArithType} (φ : SrcFormula arithLang Δ)
    (h : ∀ (env : SrcEnv fullArithStructure Δ) (p : TupleVal arithGroundCarrier (B.iPosTypes φ))
      (q : TupleVal arithGroundCarrier (B.iNegTypes φ)), B.iInterp φ env p q) :
    B.IsIInterpretable arithTargetInterp arithWitDomain φ :=
  isUInterpretable_iClosure_of_uInterp B φ (StarTermTuple.defaultTermTuple _)
    (StarTermTuple.defaultTermTuple _) (fun env _ b _ ↦ h env _ b)

/-- Every axiom of $\mathbf{HA}^\omega$ (including full mathematical induction over $\mathbb{N}$
and Boolean case distinction) is $\mathcal{I}$-interpretable under any base interpretation whose
ground type-informative predicates interpret $\mathbb{N}$ and $\mathbb{B}$ precisely. -/
theorem haOmegaAxioms_isIInterpretable_of_preciseGround
    (B : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds
      ArithGround arithGroundCarrier)
    (hNatPos : B.typePosTypes (.ground .nat) = [.ground .nat])
    (hNatNeg : B.typeNegTypes (.ground .nat) = [])
    (hNatRel : ∀ (x : ℕ) (p : TupleVal arithGroundCarrier [.ground .nat])
      (q : TupleVal arithGroundCarrier []), B.typeRel (.ground .nat) x
        (cast (congrArg (TupleVal arithGroundCarrier) hNatPos.symm) p)
        (cast (congrArg (TupleVal arithGroundCarrier) hNatNeg.symm) q) ↔ x = p.1)
    (hBoolPos : B.typePosTypes (.ground .bool) = [.ground .bool])
    (hBoolNeg : B.typeNegTypes (.ground .bool) = [])
    (hBoolRel : ∀ (b : Bool) (p : TupleVal arithGroundCarrier [.ground .bool])
      (q : TupleVal arithGroundCarrier []), B.typeRel (.ground .bool) b
        (cast (congrArg (TupleVal arithGroundCarrier) hBoolPos.symm) p)
        (cast (congrArg (TupleVal arithGroundCarrier) hBoolNeg.symm) q) ↔ b = p.1)
    {Δ : List ArithType} {φ : SrcFormula arithLang Δ} (hφ : HAOmegaAxioms φ) :
    B.IsIInterpretable arithTargetInterp arithWitDomain φ := by
  cases hφ with
  | zero_not_succ => exact isIInterpretable_default B _ fun _ _ _ n _ h ↦
      Nat.succ_ne_zero n (h PUnit.unit trivial)
  | succ_inj => exact isIInterpretable_default B _ fun _ _ _ m _ n _ h ↦
      Nat.succ.inj (h PUnit.unit trivial)
  | rec_zero _ => exact isIInterpretable_default B _ fun _ _ _ _ _ _ _ ↦ rfl
  | rec_succ _ => exact isIInterpretable_default B _ fun _ _ _ _ _ _ _ _ _ ↦ rfl
  | bool_distinct => exact isIInterpretable_default B _ fun _ _ _ h ↦
      Bool.noConfusion (h PUnit.unit trivial)
  | bool_cases D => exact bool_cases_isIInterpretable B hBoolPos hBoolNeg hBoolRel D
  | cond_zero _ => exact isIInterpretable_default B _ fun _ _ _ _ _ _ _ ↦ rfl
  | cond_one _ => exact isIInterpretable_default B _ fun _ _ _ _ _ _ _ ↦ rfl
  | nat_ind A => exact nat_ind_isIInterpretable B hNatPos hNatNeg hNatRel A

/-- Empty relation base interpretation for `arithLang` over `fullArithStructure` (since
`arithLang.Rel = Empty`). -/
@[expose] def emptyArithBaseInterp :
    BaseInterp arithLang fullArithStructure ArithGround arithGroundCarrier where
  posTypes r := r.elim; negTypes r := r.elim; relInterp r := r.elim

/-- The all-precise type-informative base interpretation $\mathcal{I}^{\mathrm{pp}}$,
interpreting every finite type $\sigma$ precisely by its set-theoretic carrier over
`arithGroundCarrier`. -/
@[expose] def ippBaseInterp : BaseInterp arithLang.withTypePreds
    fullArithStructure.toWithTypePreds ArithGround arithGroundCarrier :=
  BaseInterp.preciseTypeBase arithLang arithGroundCarrier arithGroundDefault arithConstVal
    emptyArithBaseInterp

private lemma cast_rec_eq {A B : Type} (h : A = B) :
    cast (congrArg (fun X ↦ ℕ → X → (ℕ → X → X) → X) h)
      (fun (n : ℕ) (w : A) (f : ℕ → A → A) ↦ Nat.rec (motive := fun _ ↦ A) w f n) =
      (fun (n : ℕ) (w : B) (f : ℕ → B → B) ↦ Nat.rec (motive := fun _ ↦ B) w f n) := by subst h; rfl

private lemma cast_cond_eq {A B : Type} (h : A = B) :
    cast (congrArg (fun X ↦ Bool → X → X → X) h) (fun (b : Bool) (x y : A) ↦ if b then x else y) =
      (fun (b : Bool) (x y : B) ↦ if b then x else y) := by subst h; rfl

/-- The all-precise interpretation $\mathcal{I}^{\mathrm{pp}}$ is a type-informative base
interpretation in `(arithTargetInterp, arithWitDomain)`. -/
theorem ipp_isTypeInformativeBaseInterp :
    ippBaseInterp.IsTypeInformativeBaseInterp arithTargetInterp arithWitDomain :=
  BaseInterp.preciseTypeBase_isTypeInformative arithLang arithGroundCarrier arithGroundDefault
    arithConstVal emptyArithBaseInterp arithTargetInterp arithWitDomain
    (fun X ↦ by cases X <;> rfl) fun {σ} k ↦ by cases k with
      | zero => exact ⟨.const .zero, rfl⟩ | succ => exact ⟨.const .succ, rfl⟩
      | recConst τ => exact ⟨.const (.recConst (StarType.ofFiniteType τ)),
          cast_rec_eq (StarType.eval_ofFiniteType arithGroundCarrier τ)⟩
      | boolZero => exact ⟨.const .boolZero, rfl⟩ | boolOne => exact ⟨.const .boolOne, rfl⟩
      | condConst τ => exact ⟨.const (.condConst (StarType.ofFiniteType τ)),
          cast_cond_eq (StarType.eval_ofFiniteType arithGroundCarrier τ)⟩

/-- The all-precise interpretation $\mathcal{I}^{\mathrm{pp}}$ is a sound type-informative base
interpretation for $\mathbf{HA}^\omega$. -/
theorem ipp_isISoundBaseInterp :
    ippBaseInterp.IsISoundBaseInterp arithTargetInterp arithWitDomain HAOmegaAxioms :=
  ⟨ipp_isTypeInformativeBaseInterp, fun hφ ↦
    haOmegaAxioms_isIInterpretable_of_preciseGround ippBaseInterp
      rfl rfl (fun _ _ _ ↦ Iff.rfl) rfl rfl (fun _ _ _ ↦ Iff.rfl) hφ⟩

end PreciseGroundSoundness

end FunctionalInterpretation
