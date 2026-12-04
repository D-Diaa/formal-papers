module

public import PaperLib.Logic.MatrixLogic.ParadefiniteCalculi
public import PaperLib.Logic.MatrixLogic.ClassicLikeImplication
public import PaperLib.Order.Lattice.InvolutiveStoneRepresentation

/-!
# Analytic Set-Set Calculi for Residuated Perfect Paradefinite Logics

Hilbert-style multiple-conclusion ($\textsc{Set-Set}$) calculi `MatrixLogic.resUpCalc`
($\mathsf{R}_{\mathsf{up}}$) and `MatrixLogic.resLeqCalc` ($\mathsf{R}_{\leq}$) over the
implicative perfect paradefinite signature `MatrixLogic.ppImpLang`, together with the derived
boundary connectives `MatrixLogic.ppImpUp` ($\uparrow\varphi$) and `MatrixLogic.ppImpDown`
($\downarrow\varphi$), finitariness, finite schema sets, principal-filter soundness of
$\mathsf{R}_{\mathsf{up}}$ for every nontrivial principal filter ${\uparrow}a$ ($a \neq
\hat{\mathbf{f}}$),
prime-filter soundness of $\mathsf{R}_{\leq}$, and the countermodel showing failure of the
non-top-nonextremal filter rule $\mathsf{r}_{D \neq \uparrow\mathbf{t}}$ on ${\uparrow}\mathbf{t}$.
All results are proved under standard Lean axioms.

## Main declarations

- **Derived boundary connectives**:
  `MatrixLogic.ppImpUp`, `MatrixLogic.ppImpDown`, `MatrixLogic.realize_ppImpUp_eq_bot_iff`,
  `MatrixLogic.realize_ppImpDown_eq_bot_iff`.
- **Rule families and calculi**:
  `MatrixLogic.resDiamondRules`, `MatrixLogic.resImpRules`, `MatrixLogic.resNegRules`,
  `MatrixLogic.resConsRules`, `MatrixLogic.resAndRules`, `MatrixLogic.resOrRules`,
  `MatrixLogic.resTopBotRules`, `MatrixLogic.resRuleDAnd`, `MatrixLogic.resRuleDLeq`,
  `MatrixLogic.resRuleDNotTopT`, `MatrixLogic.resUpCalc`, `MatrixLogic.resLeqCalc`.
- **Finitariness and soundness**:
  `MatrixLogic.resUpCalc_isFinitary`, `MatrixLogic.resLeqCalc_isFinitary`,
  `MatrixLogic.resUpCalc_finite_schemas`, `MatrixLogic.resLeqCalc_finite_schemas`,
  `MatrixLogic.resUpCalc_sound_principal`, `MatrixLogic.resRuleDNotTopT_sound_prime`,
  `MatrixLogic.resRuleDNotTopT_unsound_upsetT`, `MatrixLogic.resLeqCalc_sound_prime`.
-/

public section

open FirstOrder FirstOrder.Language Order

namespace MatrixLogic

/-! ### 1. Derived Modal Boundary Connectives `↑φ` and `↓φ` -/

section UpDownConnectives

variable {P Q : Type*}

/-- Derived unary connective ${\uparrow}\varphi := {\circ}({\sim}\varphi \Rightarrow \varphi)$ in
`ppImpLang`, separating non-extremal falsity $\mathbf{f}$ from all other truth values. -/
@[expose] def ppImpUp (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  ppImpCons (ppImpImp (ppImpNeg φ) φ)

/-- Definitional expansion of `ppImpUp`. -/
theorem ppImpUp_def (φ : ppImpLang.Term P) :
    ppImpUp φ = ppImpCons (ppImpImp (ppImpNeg φ) φ) := rfl

/-- Substitution distributes over `ppImpUp`. -/
@[simp] theorem ppImpUp_subst (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpUp φ).subst σ = ppImpUp (φ.subst σ) := by
  simp only [ppImpUp, ppImpCons_subst, ppImpImp_subst, ppImpNeg_subst]

/-- Derived unary connective ${\downarrow}\varphi := {\circ}(\varphi \Rightarrow {\sim}\varphi)$ in
`ppImpLang`, separating non-extremal truth $\mathbf{t}$ from all other truth values. -/
@[expose] def ppImpDown (φ : ppImpLang.Term P) : ppImpLang.Term P :=
  ppImpCons (ppImpImp φ (ppImpNeg φ))

/-- Definitional expansion of `ppImpDown`. -/
theorem ppImpDown_def (φ : ppImpLang.Term P) :
    ppImpDown φ = ppImpCons (ppImpImp φ (ppImpNeg φ)) := rfl

/-- Substitution distributes over `ppImpDown`. -/
@[simp] theorem ppImpDown_subst (φ : ppImpLang.Term P) (σ : P → ppImpLang.Term Q) :
    (ppImpDown φ).subst σ = ppImpDown (φ.subst σ) := by
  simp only [ppImpDown, ppImpCons_subst, ppImpImp_subst, ppImpNeg_subst]

/-- Algebraic realization of `ppImpUp φ` in any perfect paradefinite algebra with `⇨`. -/
@[simp] theorem realize_ppImpUp {L : Type*} [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpUp φ).realize v =
      Order.PerfectParadefiniteAlgebra.cons (InvolutionLattice.inv (φ.realize v) ⇨ φ.realize v) :=
  rfl

/-- Algebraic realization of `ppImpDown φ` in any perfect paradefinite algebra with `⇨`. -/
@[simp] theorem realize_ppImpDown {L : Type*} [Order.PerfectParadefiniteAlgebra L] [HImp L]
    (φ : ppImpLang.Term P) (v : P → L) :
    (ppImpDown φ).realize v =
      Order.PerfectParadefiniteAlgebra.cons (φ.realize v ⇨ InvolutionLattice.inv (φ.realize v)) :=
  rfl

/-- On `ParadefiniteSix`, `(ppImpUp φ).realize v = ⊥` if and only if `φ.realize v = .f`. -/
theorem realize_ppImpUp_eq_bot_iff (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpUp φ).realize v = ⊥ ↔ φ.realize v = .f := by
  rw [realize_ppImpUp, ParadefiniteSix.bot_eq]
  generalize φ.realize v = x
  cases x <;> decide

/-- On `ParadefiniteSix`, `(ppImpDown φ).realize v = ⊥` if and only if `φ.realize v = .t`. -/
theorem realize_ppImpDown_eq_bot_iff (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpDown φ).realize v = ⊥ ↔ φ.realize v = .t := by
  rw [realize_ppImpDown, ParadefiniteSix.bot_eq]
  generalize φ.realize v = x
  cases x <;> decide

/-- On `ParadefiniteSix`, `(ppImpUp φ).realize v = ⊤` if and only if `φ.realize v ≠ .f`. -/
theorem realize_ppImpUp_eq_top_iff (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpUp φ).realize v = ⊤ ↔ φ.realize v ≠ .f := by
  rw [realize_ppImpUp, ParadefiniteSix.top_eq]
  generalize φ.realize v = x
  cases x <;> decide

/-- On `ParadefiniteSix`, `(ppImpDown φ).realize v = ⊤` if and only if `φ.realize v ≠ .t`. -/
theorem realize_ppImpDown_eq_top_iff (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpDown φ).realize v = ⊤ ↔ φ.realize v ≠ .t := by
  rw [realize_ppImpDown, ParadefiniteSix.top_eq]
  generalize φ.realize v = x
  cases x <;> decide

private theorem realize_mem_of_bot_or_top {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) (hbot : (⊥ : Order.ParadefiniteSix) ∉ D)
    {x : Order.ParadefiniteSix} {Q : Prop} (h1 : x = ⊥ ↔ Q) (h2 : x = ⊤ ↔ ¬ Q) :
    x ∈ D ↔ ¬ Q := by
  by_cases hq : Q
  · rw [h1.mpr hq]
    exact iff_of_false hbot (not_not.mpr hq)
  · rw [h2.mpr hq]
    exact iff_of_true htop hq

/-- For any filter `D` on `ParadefiniteSix` containing `⊤` and excluding `⊥`,
`(ppImpUp φ).realize v ∈ D ↔ φ.realize v ≠ .f`. -/
theorem realize_ppImpUp_mem_iff {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) (hbot : (⊥ : Order.ParadefiniteSix) ∉ D)
    (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpUp φ).realize v ∈ D ↔ φ.realize v ≠ .f :=
  realize_mem_of_bot_or_top htop hbot
    (realize_ppImpUp_eq_bot_iff φ v) (realize_ppImpUp_eq_top_iff φ v)

/-- For any filter `D` on `ParadefiniteSix` containing `⊤` and excluding `⊥`,
`(ppImpDown φ).realize v ∈ D ↔ φ.realize v ≠ .t`. -/
theorem realize_ppImpDown_mem_iff {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) (hbot : (⊥ : Order.ParadefiniteSix) ∉ D)
    (φ : ppImpLang.Term P) (v : P → Order.ParadefiniteSix) :
    (ppImpDown φ).realize v ∈ D ↔ φ.realize v ≠ .t :=
  realize_mem_of_bot_or_top htop hbot
    (realize_ppImpDown_eq_bot_iff φ v) (realize_ppImpDown_eq_top_iff φ v)

end UpDownConnectives

/-! ### 2. Inference Rule Families of `R_up` and `R_≤` -/

section RuleDefinitions

variable {P : Type*}

/-! #### 2.1. Diamond / Order-Class Rules `R_◇` (9 rules) -/

/-- Rule $\mathsf{r}^\Diamond_{\uparrow\mathsf{or}\downarrow}$:
$\varnothing \triangleright \{{\uparrow}p, {\downarrow}p\}$. -/
@[expose] def resDiamondRule1 (p : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpUp (Term.var p), ppImpDown (Term.var p)}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{id}}$:
$\varnothing \triangleright \{{\circ}(p \Rightarrow p)\}$. -/
@[expose] def resDiamondRule2 (p : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (Term.var p) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{trans}}$:
$\{{\circ}(p \Rightarrow q), {\circ}(q \Rightarrow r)\} \triangleright \{{\circ}q,
  {\circ}(p \Rightarrow r)\}$. -/
@[expose] def resDiamondRule3 (p q r : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (Term.var q) (Term.var r))},
   {ppImpCons (Term.var q), ppImpCons (ppImpImp (Term.var p) (Term.var r))}⟩
/-- Rule $\mathsf{r}^\Diamond_{\leq\mathbf{t}}$:
$\varnothing \triangleright \{{\downarrow}p, {\circ}q, {\circ}(q \Rightarrow p)\}$. -/
@[expose] def resDiamondRule4 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpDown (Term.var p), ppImpCons (Term.var q),
    ppImpCons (ppImpImp (Term.var q) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\Diamond_{\geq\mathbf{f}}$:
$\varnothing \triangleright \{{\uparrow}p, {\circ}(p \Rightarrow q)\}$. -/
@[expose] def resDiamondRule5 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpUp (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{incclass}_1}$:
$\{{\uparrow}p, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}p, {\uparrow}q\}$. -/
@[expose] def resDiamondRule6 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var p), ppImpUp (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{incclass}_2}$:
$\{{\downarrow}q, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}q, {\downarrow}p\}$. -/
@[expose] def resDiamondRule7 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var q), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var q), ppImpDown (Term.var p)}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{incclass}_3}$:
$\{{\uparrow}p, {\downarrow}q, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}q,
  {\circ}(q \Rightarrow p)\}$. -/
@[expose] def resDiamondRule8 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var p), ppImpDown (Term.var q),
    ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var q), ppImpCons (ppImpImp (Term.var q) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\Diamond_{\mathsf{just}_2}$:
$\{{\downarrow}p, {\uparrow}r\} \triangleright \{{\circ}p, {\circ}(p \Rightarrow q),
  {\circ}(p \Rightarrow r), {\circ}(q \Rightarrow r)\}$. -/
@[expose] def resDiamondRule9 (p q r : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var p), ppImpUp (Term.var r)},
   {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (Term.var p) (Term.var r)),
    ppImpCons (ppImpImp (Term.var q) (Term.var r))}⟩

/-- The 9-rule family $\mathsf{R}_{\Diamond}$ of order-class and boundary rules. -/
@[expose] def resDiamondRules (p q r : P) : Set (SetSetRule ppImpLang P) :=
  {resDiamondRule1 p, resDiamondRule2 p, resDiamondRule3 p q r, resDiamondRule4 p q,
   resDiamondRule5 p q, resDiamondRule6 p q, resDiamondRule7 p q, resDiamondRule8 p q,
   resDiamondRule9 p q r}

/-- Definitional expansion of `resDiamondRules`. -/
theorem resDiamondRules_def (p q r : P) :
    resDiamondRules p q r = {resDiamondRule1 p, resDiamondRule2 p, resDiamondRule3 p q r,
      resDiamondRule4 p q, resDiamondRule5 p q, resDiamondRule6 p q, resDiamondRule7 p q,
      resDiamondRule8 p q, resDiamondRule9 p q r} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\Diamond}$. -/
@[expose] def resDiamondCalc (p q r : P) : SetSetCalculus ppImpLang P :=
  ⟨resDiamondRules p q r⟩

/-- Definitional expansion of `resDiamondCalc`. -/
theorem resDiamondCalc_def (p q r : P) :
    resDiamondCalc p q r = ⟨resDiamondRules p q r⟩ := rfl

/-- Schema set of `resDiamondCalc`. -/
@[simp] theorem resDiamondCalc_schemas (p q r : P) :
    (resDiamondCalc p q r).schemas = resDiamondRules p q r := rfl

/-! #### 2.2. Implication Rules `R_⇒` (19 rules) -/

/-- Rule $\mathsf{r}^\Rightarrow_1$: $\{{\circ}q\} \triangleright \{{\circ}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule1 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q)}, {ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_2$: $\{q\} \triangleright \{p \Rightarrow q\}$. -/
@[expose] def resImpRule2 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var q}, {ppImpImp (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_3$: $\{p, p \Rightarrow q\} \triangleright \{q\}$. -/
@[expose] def resImpRule3 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpImp (Term.var p) (Term.var q)}, {Term.var q}⟩
/-- Rule $\mathsf{r}^\Rightarrow_4$:
$\{{\circ}p, p, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}q\}$. -/
@[expose] def resImpRule4 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), Term.var p, ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_5$:
$\{{\circ}p, p, {\downarrow}(p \Rightarrow q)\} \triangleright \{{\downarrow}q\}$. -/
@[expose] def resImpRule5 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), Term.var p, ppImpDown (ppImpImp (Term.var p) (Term.var q))},
   {ppImpDown (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_6$:
$\{{\circ}p, p, {\uparrow}(p \Rightarrow q)\} \triangleright \{{\uparrow}q\}$. -/
@[expose] def resImpRule6 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), Term.var p, ppImpUp (ppImpImp (Term.var p) (Term.var q))},
   {ppImpUp (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_7$:
$\{{\uparrow}q\} \triangleright \{{\uparrow}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule7 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var q)}, {ppImpUp (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_8$:
$\{{\downarrow}q\} \triangleright \{{\downarrow}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule8 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var q)}, {ppImpDown (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_9$:
$\varnothing \triangleright \{{\circ}(q \Rightarrow (p \Rightarrow q))\}$. -/
@[expose] def resImpRule9 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (Term.var q) (ppImpImp (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{10}$:
$\{{\circ}p\} \triangleright \{p, {\circ}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule10 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{11}$: $\{{\circ}p\} \triangleright \{p, p \Rightarrow q\}$. -/
@[expose] def resImpRule11 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpImp (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{12}$:
$\{{\circ}q, p \Rightarrow q\} \triangleright \{q, {\circ}p\}$. -/
@[expose] def resImpRule12 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}, {Term.var q,
    ppImpCons (Term.var p)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{13}$:
$\{{\circ}(p \Rightarrow q)\} \triangleright \{{\circ}q, p \Rightarrow q\}$. -/
@[expose] def resImpRule13 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var q), ppImpImp (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{14}$:
$\varnothing \triangleright \{{\downarrow}p, {\circ}(p \Rightarrow q),
  {\circ}((p \Rightarrow q) \Rightarrow q)\}$. -/
@[expose] def resImpRule14 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpDown (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (ppImpImp (Term.var p) (Term.var q)) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{15}$:
$\{{\uparrow}p, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}p, {\uparrow}q\}$. -/
@[expose] def resImpRule15 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var p), ppImpUp (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{16}$:
$\{{\downarrow}p\} \triangleright \{{\circ}p, {\uparrow}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule16 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var p)}, {ppImpCons (Term.var p), ppImpUp (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{17}$:
$\varnothing \triangleright \{{\circ}p, {\downarrow}(p \Rightarrow q)\}$. -/
@[expose] def resImpRule17 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (Term.var p), ppImpDown (ppImpImp (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{18}$:
$\{{\uparrow}p, {\circ}(p \Rightarrow (p \Rightarrow q))\} \triangleright \{{\circ}p,
  {\uparrow}q\}$. -/
@[expose] def resImpRule18 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var p),
    ppImpCons (ppImpImp (Term.var p) (ppImpImp (Term.var p) (Term.var q)))},
   {ppImpCons (Term.var p), ppImpUp (Term.var q)}⟩
/-- Rule $\mathsf{r}^\Rightarrow_{19}$:
$\{{\uparrow}q\} \triangleright \{{\circ}(p \Rightarrow q),
  {\circ}((p \Rightarrow q) \Rightarrow q)\}$. -/
@[expose] def resImpRule19 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var q)},
   {ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (ppImpImp (ppImpImp (Term.var p) (Term.var q)) (Term.var q))}⟩

/-- The 19-rule family $\mathsf{R}_{\Rightarrow}$ of residuated implication rules. -/
@[expose] def resImpRules (p q : P) : Set (SetSetRule ppImpLang P) :=
  {resImpRule1 p q, resImpRule2 p q, resImpRule3 p q, resImpRule4 p q, resImpRule5 p q,
   resImpRule6 p q, resImpRule7 p q, resImpRule8 p q, resImpRule9 p q, resImpRule10 p q,
   resImpRule11 p q, resImpRule12 p q, resImpRule13 p q, resImpRule14 p q, resImpRule15 p q,
   resImpRule16 p q, resImpRule17 p q, resImpRule18 p q, resImpRule19 p q}

/-- Definitional expansion of `resImpRules`. -/
theorem resImpRules_def (p q : P) :
    resImpRules p q = {resImpRule1 p q, resImpRule2 p q, resImpRule3 p q, resImpRule4 p q,
      resImpRule5 p q, resImpRule6 p q, resImpRule7 p q, resImpRule8 p q, resImpRule9 p q,
      resImpRule10 p q, resImpRule11 p q, resImpRule12 p q, resImpRule13 p q, resImpRule14 p q,
      resImpRule15 p q, resImpRule16 p q, resImpRule17 p q, resImpRule18 p q,
      resImpRule19 p q} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\Rightarrow}$. -/
@[expose] def resImpCalc (p q : P) : SetSetCalculus ppImpLang P := ⟨resImpRules p q⟩

/-- Definitional expansion of `resImpCalc`. -/
theorem resImpCalc_def (p q : P) : resImpCalc p q = ⟨resImpRules p q⟩ := rfl

/-- Schema set of `resImpCalc`. -/
@[simp] theorem resImpCalc_schemas (p q : P) : (resImpCalc p q).schemas = resImpRules p q := rfl

/-! #### 2.3. De Morgan Negation Rules `R_~` (8 rules) -/

/-- Rule $\mathsf{r}^\sim_1$: $\{{\circ}p\} \triangleright \{p, {\sim}p\}$. -/
@[expose] def resNegRule1 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpNeg (Term.var p)}⟩
/-- Rule $\mathsf{r}^\sim_2$: $\{{\circ}p, p, {\sim}p\} \triangleright \varnothing$. -/
@[expose] def resNegRule2 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), Term.var p, ppImpNeg (Term.var p)}, ∅⟩
/-- Rule $\mathsf{r}^\sim_3$: $\{{\circ}p\} \triangleright \{{\circ}{\sim}p\}$. -/
@[expose] def resNegRule3 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {ppImpCons (ppImpNeg (Term.var p))}⟩
/-- Rule $\mathsf{r}^\sim_4$: $\{{\circ}{\sim}p\} \triangleright \{{\circ}p\}$. -/
@[expose] def resNegRule4 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpNeg (Term.var p))}, {ppImpCons (Term.var p)}⟩
/-- Rule $\mathsf{r}^\sim_5$: $\{{\uparrow}{\sim}p\} \triangleright \{{\downarrow}p\}$. -/
@[expose] def resNegRule5 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (ppImpNeg (Term.var p))}, {ppImpDown (Term.var p)}⟩
/-- Rule $\mathsf{r}^\sim_6$: $\{{\downarrow}{\sim}p\} \triangleright \{{\uparrow}p\}$. -/
@[expose] def resNegRule6 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (ppImpNeg (Term.var p))}, {ppImpUp (Term.var p)}⟩
/-- Rule $\mathsf{r}^\sim_7$: $\{{\downarrow}p\} \triangleright \{{\uparrow}{\sim}p\}$. -/
@[expose] def resNegRule7 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var p)}, {ppImpUp (ppImpNeg (Term.var p))}⟩
/-- Rule $\mathsf{r}^\sim_8$: $\{{\uparrow}p\} \triangleright \{{\downarrow}{\sim}p\}$. -/
@[expose] def resNegRule8 (p : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var p)}, {ppImpDown (ppImpNeg (Term.var p))}⟩

/-- The 8-rule family $\mathsf{R}_{\sim}$ of negation and boundary-duality rules. -/
@[expose] def resNegRules (p : P) : Set (SetSetRule ppImpLang P) :=
  {resNegRule1 p, resNegRule2 p, resNegRule3 p, resNegRule4 p,
   resNegRule5 p, resNegRule6 p, resNegRule7 p, resNegRule8 p}

/-- Definitional expansion of `resNegRules`. -/
theorem resNegRules_def (p : P) :
    resNegRules p = {resNegRule1 p, resNegRule2 p, resNegRule3 p, resNegRule4 p,
      resNegRule5 p, resNegRule6 p, resNegRule7 p, resNegRule8 p} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\sim}$. -/
@[expose] def resNegCalc (p : P) : SetSetCalculus ppImpLang P := ⟨resNegRules p⟩

/-- Definitional expansion of `resNegCalc`. -/
theorem resNegCalc_def (p : P) : resNegCalc p = ⟨resNegRules p⟩ := rfl

/-- Schema set of `resNegCalc`. -/
@[simp] theorem resNegCalc_schemas (p : P) : (resNegCalc p).schemas = resNegRules p := rfl

/-! #### 2.4. Consistency Rule `R_∘` (1 rule) -/

/-- Rule $\mathsf{r}_\circ$: $\varnothing \triangleright \{{\circ}{\circ}p\}$. -/
@[expose] def resConsRule1 (p : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpCons (Term.var p))}⟩

/-- The singleton rule family $\mathsf{R}_{\circ}$. -/
@[expose] def resConsRules (p : P) : Set (SetSetRule ppImpLang P) := {resConsRule1 p}

/-- Definitional expansion of `resConsRules`. -/
theorem resConsRules_def (p : P) : resConsRules p = {resConsRule1 p} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\circ}$. -/
@[expose] def resConsCalc (p : P) : SetSetCalculus ppImpLang P := ⟨resConsRules p⟩

/-- Definitional expansion of `resConsCalc`. -/
theorem resConsCalc_def (p : P) : resConsCalc p = ⟨resConsRules p⟩ := rfl

/-- Schema set of `resConsCalc`. -/
@[simp] theorem resConsCalc_schemas (p : P) : (resConsCalc p).schemas = resConsRules p := rfl

/-! #### 2.5. Conjunction Rules `R_∧` (16 rules) -/

/-- Rule $\mathsf{r}^\land_1$: $\{{\circ}p, {\circ}q\} \triangleright \{{\circ}(p \land q)\}$. -/
@[expose] def resAndRule1 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), ppImpCons (Term.var q)},
   {ppImpCons (ppImpAnd (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\land_2$: $\{p, q\} \triangleright \{p \land q\}$. -/
@[expose] def resAndRule2 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, Term.var q}, {ppImpAnd (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\land_3$: $\{p \land q\} \triangleright \{q\}$. -/
@[expose] def resAndRule3 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpAnd (Term.var p) (Term.var q)}, {Term.var q}⟩
/-- Rule $\mathsf{r}^\land_4$: $\{p, {\circ}(p \land q)\} \triangleright \{{\circ}q\}$. -/
@[expose] def resAndRule4 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpCons (ppImpAnd (Term.var p) (Term.var q))}, {ppImpCons (Term.var q)}⟩
/-- Rule $\mathsf{r}^\land_5$:
$\{{\circ}p\} \triangleright \{{\circ}(q \Rightarrow (p \land q))\}$. -/
@[expose] def resAndRule5 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)},
   {ppImpCons (ppImpImp (Term.var q) (ppImpAnd (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\land_6$:
$\varnothing \triangleright \{{\circ}((p \land q) \Rightarrow q)\}$. -/
@[expose] def resAndRule6 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (ppImpAnd (Term.var p) (Term.var q)) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\land_7$: $\{p \land q\} \triangleright \{p\}$. -/
@[expose] def resAndRule7 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpAnd (Term.var p) (Term.var q)}, {Term.var p}⟩
/-- Rule $\mathsf{r}^\land_8$: $\{q, {\circ}(p \land q)\} \triangleright \{{\circ}p\}$. -/
@[expose] def resAndRule8 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var q, ppImpCons (ppImpAnd (Term.var p) (Term.var q))}, {ppImpCons (Term.var p)}⟩
/-- Rule $\mathsf{r}^\land_9$:
$\{{\circ}q\} \triangleright \{{\circ}(p \Rightarrow (p \land q))\}$. -/
@[expose] def resAndRule9 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q)},
   {ppImpCons (ppImpImp (Term.var p) (ppImpAnd (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\land_{10}$:
$\varnothing \triangleright \{{\circ}((p \land q) \Rightarrow p)\}$. -/
@[expose] def resAndRule10 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (ppImpAnd (Term.var p) (Term.var q)) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\land_{11}$: $\{{\circ}p\} \triangleright \{p, {\circ}(p \land q)\}$. -/
@[expose] def resAndRule11 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)}, {Term.var p, ppImpCons (ppImpAnd (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\land_{12}$: $\{{\circ}q\} \triangleright \{q, {\circ}(p \land q)\}$. -/
@[expose] def resAndRule12 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q)}, {Term.var q, ppImpCons (ppImpAnd (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\land_{13}$: $\{{\circ}(p \land q)\} \triangleright \{{\circ}p, {\circ}q\}$. -/
@[expose] def resAndRule13 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpAnd (Term.var p) (Term.var q))}, {ppImpCons (Term.var p),
    ppImpCons (Term.var q)}⟩
/-- Rule $\mathsf{r}^\land_{14}$:
$\{{\circ}(p \Rightarrow q)\} \triangleright \{{\circ}(p \Rightarrow (p \land q))\}$. -/
@[expose] def resAndRule14 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (ppImpImp (Term.var p) (ppImpAnd (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\land_{15}$:
$\{{\circ}(q \Rightarrow p)\} \triangleright \{{\circ}(q \Rightarrow (p \land q))\}$. -/
@[expose] def resAndRule15 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var q) (Term.var p))},
   {ppImpCons (ppImpImp (Term.var q) (ppImpAnd (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\land_{16}$:
$\{{\downarrow}p, {\uparrow}(p \land q)\} \triangleright \{{\circ}p, {\circ}(p \Rightarrow q)\}$. -/
@[expose] def resAndRule16 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpDown (Term.var p), ppImpUp (ppImpAnd (Term.var p) (Term.var q))},
   {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩

/-- The 16-rule family $\mathsf{R}_{\land}$ of conjunction rules. -/
@[expose] def resAndRules (p q : P) : Set (SetSetRule ppImpLang P) :=
  {resAndRule1 p q, resAndRule2 p q, resAndRule3 p q, resAndRule4 p q, resAndRule5 p q,
   resAndRule6 p q, resAndRule7 p q, resAndRule8 p q, resAndRule9 p q, resAndRule10 p q,
   resAndRule11 p q, resAndRule12 p q, resAndRule13 p q, resAndRule14 p q, resAndRule15 p q,
   resAndRule16 p q}

/-- Definitional expansion of `resAndRules`. -/
theorem resAndRules_def (p q : P) :
    resAndRules p q = {resAndRule1 p q, resAndRule2 p q, resAndRule3 p q, resAndRule4 p q,
      resAndRule5 p q, resAndRule6 p q, resAndRule7 p q, resAndRule8 p q, resAndRule9 p q,
      resAndRule10 p q, resAndRule11 p q, resAndRule12 p q, resAndRule13 p q, resAndRule14 p q,
      resAndRule15 p q, resAndRule16 p q} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\land}$. -/
@[expose] def resAndCalc (p q : P) : SetSetCalculus ppImpLang P := ⟨resAndRules p q⟩

/-- Definitional expansion of `resAndCalc`. -/
theorem resAndCalc_def (p q : P) : resAndCalc p q = ⟨resAndRules p q⟩ := rfl

/-- Schema set of `resAndCalc`. -/
@[simp] theorem resAndCalc_schemas (p q : P) : (resAndCalc p q).schemas = resAndRules p q := rfl

/-! #### 2.6. Disjunction Rules `R_∨` (16 rules) -/

/-- Rule $\mathsf{r}^\lor_1$: $\{{\circ}p, {\circ}q\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def resOrRule1 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), ppImpCons (Term.var q)},
   {ppImpCons (ppImpOr (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\lor_2$: $\{{\circ}p, p \lor q\} \triangleright \{p, q\}$. -/
@[expose] def resOrRule2 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p), ppImpOr (Term.var p) (Term.var q)}, {Term.var p, Term.var q}⟩
/-- Rule $\mathsf{r}^\lor_3$: $\{q\} \triangleright \{p \lor q\}$. -/
@[expose] def resOrRule3 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var q}, {ppImpOr (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\lor_4$: $\{{\circ}(p \lor q)\} \triangleright \{p, {\circ}q\}$. -/
@[expose] def resOrRule4 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpOr (Term.var p) (Term.var q))}, {Term.var p, ppImpCons (Term.var q)}⟩
/-- Rule $\mathsf{r}^\lor_5$: $\varnothing \triangleright \{{\circ}(q \Rightarrow (p \lor q))\}$. -/
@[expose] def resOrRule5 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (Term.var q) (ppImpOr (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\lor_6$:
$\{{\circ}p\} \triangleright \{p, {\circ}((p \lor q) \Rightarrow q)\}$. -/
@[expose] def resOrRule6 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var p)},
   {Term.var p, ppImpCons (ppImpImp (ppImpOr (Term.var p) (Term.var q)) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\lor_7$: $\{p\} \triangleright \{p \lor q\}$. -/
@[expose] def resOrRule7 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p}, {ppImpOr (Term.var p) (Term.var q)}⟩
/-- Rule $\mathsf{r}^\lor_8$: $\{{\circ}(p \lor q)\} \triangleright \{q, {\circ}p\}$. -/
@[expose] def resOrRule8 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpOr (Term.var p) (Term.var q))}, {Term.var q, ppImpCons (Term.var p)}⟩
/-- Rule $\mathsf{r}^\lor_9$: $\varnothing \triangleright \{{\circ}(p \Rightarrow (p \lor q))\}$. -/
@[expose] def resOrRule9 (p q : P) : SetSetRule ppImpLang P :=
  ⟨∅, {ppImpCons (ppImpImp (Term.var p) (ppImpOr (Term.var p) (Term.var q)))}⟩
/-- Rule $\mathsf{r}^\lor_{10}$:
$\{{\circ}q\} \triangleright \{q, {\circ}((p \lor q) \Rightarrow p)\}$. -/
@[expose] def resOrRule10 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (Term.var q)},
   {Term.var q, ppImpCons (ppImpImp (ppImpOr (Term.var p) (Term.var q)) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\lor_{11}$: $\{p, {\circ}p\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def resOrRule11 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpCons (Term.var p)}, {ppImpCons (ppImpOr (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\lor_{12}$: $\{q, {\circ}q\} \triangleright \{{\circ}(p \lor q)\}$. -/
@[expose] def resOrRule12 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var q, ppImpCons (Term.var q)}, {ppImpCons (ppImpOr (Term.var p) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\lor_{13}$: $\{{\circ}(p \lor q)\} \triangleright \{{\circ}p, {\circ}q\}$. -/
@[expose] def resOrRule13 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpOr (Term.var p) (Term.var q))}, {ppImpCons (Term.var p),
    ppImpCons (Term.var q)}⟩
/-- Rule $\mathsf{r}^\lor_{14}$:
$\{{\circ}(p \Rightarrow q)\} \triangleright \{{\circ}((p \lor q) \Rightarrow q)\}$. -/
@[expose] def resOrRule14 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (ppImpImp (ppImpOr (Term.var p) (Term.var q)) (Term.var q))}⟩
/-- Rule $\mathsf{r}^\lor_{15}$:
$\{{\circ}(q \Rightarrow p)\} \triangleright \{{\circ}((p \lor q) \Rightarrow p)\}$. -/
@[expose] def resOrRule15 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpCons (ppImpImp (Term.var q) (Term.var p))},
   {ppImpCons (ppImpImp (ppImpOr (Term.var p) (Term.var q)) (Term.var p))}⟩
/-- Rule $\mathsf{r}^\lor_{16}$:
$\{{\uparrow}q, {\downarrow}(p \lor q)\} \triangleright \{{\circ}p, {\circ}(p \Rightarrow q)\}$. -/
@[expose] def resOrRule16 (p q : P) : SetSetRule ppImpLang P :=
  ⟨{ppImpUp (Term.var q), ppImpDown (ppImpOr (Term.var p) (Term.var q))},
   {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q))}⟩

/-- The 16-rule family $\mathsf{R}_{\lor}$ of disjunction rules. -/
@[expose] def resOrRules (p q : P) : Set (SetSetRule ppImpLang P) :=
  {resOrRule1 p q, resOrRule2 p q, resOrRule3 p q, resOrRule4 p q, resOrRule5 p q,
   resOrRule6 p q, resOrRule7 p q, resOrRule8 p q, resOrRule9 p q, resOrRule10 p q,
   resOrRule11 p q, resOrRule12 p q, resOrRule13 p q, resOrRule14 p q, resOrRule15 p q,
   resOrRule16 p q}

/-- Definitional expansion of `resOrRules`. -/
theorem resOrRules_def (p q : P) :
    resOrRules p q = {resOrRule1 p q, resOrRule2 p q, resOrRule3 p q, resOrRule4 p q,
      resOrRule5 p q, resOrRule6 p q, resOrRule7 p q, resOrRule8 p q, resOrRule9 p q,
      resOrRule10 p q, resOrRule11 p q, resOrRule12 p q, resOrRule13 p q, resOrRule14 p q,
      resOrRule15 p q, resOrRule16 p q} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\lor}$. -/
@[expose] def resOrCalc (p q : P) : SetSetCalculus ppImpLang P := ⟨resOrRules p q⟩

/-- Definitional expansion of `resOrCalc`. -/
theorem resOrCalc_def (p q : P) : resOrCalc p q = ⟨resOrRules p q⟩ := rfl

/-- Schema set of `resOrCalc`. -/
@[simp] theorem resOrCalc_schemas (p q : P) : (resOrCalc p q).schemas = resOrRules p q := rfl

/-! #### 2.7. Top and Bottom Rules `R_{⊥⊤}` (4 rules) -/

/-- Rule $\mathsf{r}^\top_1$: $\varnothing \triangleright \{\top\}$. -/
@[expose] def resTopBotRule1 : SetSetRule ppImpLang P := ⟨∅, {ppImpTop}⟩
/-- Rule $\mathsf{r}^\top_2$: $\varnothing \triangleright \{{\circ}\top\}$. -/
@[expose] def resTopBotRule2 : SetSetRule ppImpLang P := ⟨∅, {ppImpCons ppImpTop}⟩
/-- Rule $\mathsf{r}^\bot_1$: $\{\bot\} \triangleright \varnothing$. -/
@[expose] def resTopBotRule3 : SetSetRule ppImpLang P := ⟨{ppImpBot}, ∅⟩
/-- Rule $\mathsf{r}^\bot_2$: $\varnothing \triangleright \{{\circ}\bot\}$. -/
@[expose] def resTopBotRule4 : SetSetRule ppImpLang P := ⟨∅, {ppImpCons ppImpBot}⟩

/-- The 4-rule family $\mathsf{R}_{\bot\top}$ of truth and falsum constant rules. -/
@[expose] def resTopBotRules : Set (SetSetRule ppImpLang P) :=
  {resTopBotRule1, resTopBotRule2, resTopBotRule3, resTopBotRule4}

/-- Definitional expansion of `resTopBotRules`. -/
theorem resTopBotRules_def : (resTopBotRules : Set (SetSetRule ppImpLang P)) =
    {resTopBotRule1, resTopBotRule2, resTopBotRule3, resTopBotRule4} := rfl

/-- The $\textsc{Set-Set}$ calculus $\mathsf{R}_{\bot\top}$. -/
@[expose] def resTopBotCalc : SetSetCalculus ppImpLang P := ⟨resTopBotRules⟩

/-- Definitional expansion of `resTopBotCalc`. -/
theorem resTopBotCalc_def :
    (resTopBotCalc : SetSetCalculus ppImpLang P) = ⟨resTopBotRules⟩ := rfl

/-- Schema set of `resTopBotCalc`. -/
@[simp] theorem resTopBotCalc_schemas :
    (resTopBotCalc : SetSetCalculus ppImpLang P).schemas = resTopBotRules := rfl

/-! #### 2.8. Filter-Discriminating Rules (3 rules) -/

/-- Rule $\mathsf{r}_{D_\land}$:
$\{p, {\downarrow}p, q\} \triangleright \{{\circ}p, {\circ}(p \Rightarrow q), {\circ}r, r\}$. -/
@[expose] def resRuleDAnd (p q r : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpDown (Term.var p), Term.var q},
   {ppImpCons (Term.var p), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    ppImpCons (Term.var r), Term.var r}⟩

/-- Rule $\mathsf{r}_{D_\leq}$: $\{p, {\circ}(p \Rightarrow q)\} \triangleright \{{\circ}q, q\}$. -/
@[expose] def resRuleDLeq (p q : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var p, ppImpCons (ppImpImp (Term.var p) (Term.var q))},
   {ppImpCons (Term.var q), Term.var q}⟩

/-- Rule $\mathsf{r}_{D \neq \uparrow\mathbf{t}}$:
$\{r, {\uparrow}q\} \triangleright \{{\downarrow}r, {\circ}(p \Rightarrow q), p, q\}$. -/
@[expose] def resRuleDNotTopT (p q r : P) : SetSetRule ppImpLang P :=
  ⟨{Term.var r, ppImpUp (Term.var q)},
   {ppImpDown (Term.var r), ppImpCons (ppImpImp (Term.var p) (Term.var q)),
    Term.var p, Term.var q}⟩

/-! #### 2.9. Combined Calculi `R_up` and `R_≤` -/

/-- The 75-rule $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathsf{up}}$ for the order-preserving
residuated perfect paradefinite logic over schema variables `p q r : P`. -/
@[expose] def resUpCalc (p q r : P) : SetSetCalculus ppImpLang P :=
  ⟨resDiamondRules p q r ∪ resImpRules p q ∪ resNegRules p ∪ resConsRules p ∪
    resAndRules p q ∪ resOrRules p q ∪ resTopBotRules ∪ {resRuleDAnd p q r, resRuleDLeq p q}⟩

/-- Definitional expansion of `resUpCalc`. -/
theorem resUpCalc_def (p q r : P) :
    resUpCalc p q r = ⟨resDiamondRules p q r ∪ resImpRules p q ∪ resNegRules p ∪
      resConsRules p ∪ resAndRules p q ∪ resOrRules p q ∪ resTopBotRules ∪
      {resRuleDAnd p q r, resRuleDLeq p q}⟩ := rfl

/-- Schema set of `resUpCalc`. -/
@[simp] theorem resUpCalc_schemas (p q r : P) :
    (resUpCalc p q r).schemas = resDiamondRules p q r ∪ resImpRules p q ∪ resNegRules p ∪
      resConsRules p ∪ resAndRules p q ∪ resOrRules p q ∪ resTopBotRules ∪
      {resRuleDAnd p q r, resRuleDLeq p q} := rfl

/-- The 76-rule $\textsc{Set-Set}$ calculus $\mathsf{R}_{\leq}$ for the prime-filter residuated
perfect paradefinite logic over schema variables `p q r : P`. -/
@[expose] def resLeqCalc (p q r : P) : SetSetCalculus ppImpLang P :=
  ⟨(resUpCalc p q r).schemas ∪ {resRuleDNotTopT p q r}⟩

/-- Definitional expansion of `resLeqCalc`. -/
theorem resLeqCalc_def (p q r : P) :
    resLeqCalc p q r = ⟨(resUpCalc p q r).schemas ∪ {resRuleDNotTopT p q r}⟩ := rfl

/-- Schema set of `resLeqCalc`. -/
@[simp] theorem resLeqCalc_schemas (p q r : P) :
    (resLeqCalc p q r).schemas = (resUpCalc p q r).schemas ∪ {resRuleDNotTopT p q r} := rfl

/-- Inclusion of `resUpCalc` schemas in `resLeqCalc` schemas. -/
theorem resUpCalc_schemas_subset_resLeqCalc (p q r : P) :
    (resUpCalc p q r).schemas ⊆ (resLeqCalc p q r).schemas := Set.subset_union_left

end RuleDefinitions

/-! ### 3. Finitariness and Finite Schema Sets -/

section Finitariness

variable {P : Type*}

private theorem finitary_mk {A B : Set (ppImpLang.Term P)} (hA : A.Finite) (hB : B.Finite) :
    (⟨A, B⟩ : SetSetRule ppImpLang P).IsFinitary :=
  (SetSetRule.isFinitary_iff _).mpr ⟨hA, hB⟩

/-- `resDiamondCalc` is finitary. -/
theorem resDiamondCalc_isFinitary (p q r : P) : (resDiamondCalc p q r).IsFinitary := by
  intro rl hrl
  simp only [resDiamondCalc_schemas, resDiamondRules, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finitary_mk (by simp) (by simp)

/-- `resImpCalc` is finitary. -/
theorem resImpCalc_isFinitary (p q : P) : (resImpCalc p q).IsFinitary := by
  intro rl hrl
  simp only [resImpCalc_schemas, resImpRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finitary_mk (by simp) (by simp)

/-- `resNegCalc` is finitary. -/
theorem resNegCalc_isFinitary (p : P) : (resNegCalc p).IsFinitary := by
  intro rl hrl
  simp only [resNegCalc_schemas, resNegRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finitary_mk (by simp) (by simp)

/-- `resConsCalc` is finitary. -/
theorem resConsCalc_isFinitary (p : P) : (resConsCalc p).IsFinitary := by
  rintro rl rfl; exact finitary_mk Set.finite_empty (Set.finite_singleton _)

/-- `resAndCalc` is finitary. -/
theorem resAndCalc_isFinitary (p q : P) : (resAndCalc p q).IsFinitary := by
  intro rl hrl
  simp only [resAndCalc_schemas, resAndRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finitary_mk (by simp) (by simp)

/-- `resOrCalc` is finitary. -/
theorem resOrCalc_isFinitary (p q : P) : (resOrCalc p q).IsFinitary := by
  intro rl hrl
  simp only [resOrCalc_schemas, resOrRules, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finitary_mk (by simp) (by simp)

/-- `resTopBotCalc` is finitary. -/
theorem resTopBotCalc_isFinitary : (resTopBotCalc : SetSetCalculus ppImpLang P).IsFinitary := by
  intro rl hrl
  simp only [resTopBotCalc_schemas, resTopBotRules, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hrl
  rcases hrl with rfl | rfl | rfl | rfl <;> exact finitary_mk (by simp) (by simp)

/-- `resUpCalc` is finitary. -/
theorem resUpCalc_isFinitary (p q r : P) : (resUpCalc p q r).IsFinitary := by
  intro rl hrl
  simp only [resUpCalc_schemas, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with (((((((h | h) | h) | h) | h) | h) | h) | (rfl | rfl))
  · exact resDiamondCalc_isFinitary p q r rl h
  · exact resImpCalc_isFinitary p q rl h
  · exact resNegCalc_isFinitary p rl h
  · exact resConsCalc_isFinitary p rl h
  · exact resAndCalc_isFinitary p q rl h
  · exact resOrCalc_isFinitary p q rl h
  · exact resTopBotCalc_isFinitary rl h
  all_goals exact finitary_mk (by simp) (by simp)

/-- `resLeqCalc` is finitary. -/
theorem resLeqCalc_isFinitary (p q r : P) : (resLeqCalc p q r).IsFinitary := by
  intro rl hrl
  simp only [resLeqCalc_schemas, Set.mem_union, Set.mem_singleton_iff] at hrl
  rcases hrl with h | rfl
  · exact resUpCalc_isFinitary p q r rl h
  · exact finitary_mk (by simp) (by simp)

/-- `resUpCalc` has finitely many rule schemas. -/
theorem resUpCalc_finite_schemas (p q r : P) : (resUpCalc p q r).schemas.Finite := by
  rw [resUpCalc_schemas]
  exact (((((((Set.Finite.union (by simp [resDiamondRules]) (by simp [resImpRules])).union
    (by simp [resNegRules])).union (by simp [resConsRules])).union
    (by simp [resAndRules])).union (by simp [resOrRules])).union
    (by simp [resTopBotRules])).union (by simp))

/-- `resLeqCalc` has finitely many rule schemas. -/
theorem resLeqCalc_finite_schemas (p q r : P) : (resLeqCalc p q r).schemas.Finite := by
  rw [resLeqCalc_schemas]
  exact (resUpCalc_finite_schemas p q r).union (Set.finite_singleton _)

end Finitariness

/-! ### 4. Rule Membership Lemmas for `resUpCalc` and `resLeqCalc` -/

section Membership

variable {P : Type*}

private theorem mem_up_diamond {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resDiamondRules p q r) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
private theorem mem_up_imp {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resImpRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
private theorem mem_up_neg {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resNegRules p) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
private theorem mem_up_cons {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resConsRules p) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
private theorem mem_up_and {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resAndRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inl (Or.inr h)))
private theorem mem_up_or {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ resOrRules p q) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inl (Or.inr h))
private theorem mem_up_topBot {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ (resTopBotRules : Set (SetSetRule ppImpLang P))) : rl ∈ (resUpCalc p q r).schemas :=
  Or.inl (Or.inr h)
private theorem mem_up_d {p q r : P} {rl : SetSetRule ppImpLang P}
    (h : rl ∈ ({resRuleDAnd p q r, resRuleDLeq p q} : Set (SetSetRule ppImpLang P))) :
    rl ∈ (resUpCalc p q r).schemas := Or.inr h

variable (p q r : P)

/-- `resDiamondRule1 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule1_mem_resUpCalc :
    resDiamondRule1 p ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule2 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule2_mem_resUpCalc :
    resDiamondRule2 p ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule3 p q r` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule3_mem_resUpCalc :
    resDiamondRule3 p q r ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule4 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule4_mem_resUpCalc :
    resDiamondRule4 p q ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule5 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule5_mem_resUpCalc :
    resDiamondRule5 p q ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule6 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule6_mem_resUpCalc :
    resDiamondRule6 p q ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule7 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule7_mem_resUpCalc :
    resDiamondRule7 p q ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule8 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule8_mem_resUpCalc :
    resDiamondRule8 p q ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])
/-- `resDiamondRule9 p q r` belongs to `(resUpCalc p q r).schemas`. -/
theorem resDiamondRule9_mem_resUpCalc :
    resDiamondRule9 p q r ∈ (resUpCalc p q r).schemas := mem_up_diamond (by simp [resDiamondRules])

/-- `resImpRule1 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule1_mem_resUpCalc :
    resImpRule1 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule2 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule2_mem_resUpCalc :
    resImpRule2 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule3 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule3_mem_resUpCalc :
    resImpRule3 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule4 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule4_mem_resUpCalc :
    resImpRule4 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule5 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule5_mem_resUpCalc :
    resImpRule5 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule6 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule6_mem_resUpCalc :
    resImpRule6 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule7 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule7_mem_resUpCalc :
    resImpRule7 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule8 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule8_mem_resUpCalc :
    resImpRule8 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule9 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule9_mem_resUpCalc :
    resImpRule9 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule10 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule10_mem_resUpCalc :
    resImpRule10 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule11 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule11_mem_resUpCalc :
    resImpRule11 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule12 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule12_mem_resUpCalc :
    resImpRule12 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule13 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule13_mem_resUpCalc :
    resImpRule13 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule14 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule14_mem_resUpCalc :
    resImpRule14 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule15 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule15_mem_resUpCalc :
    resImpRule15 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule16 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule16_mem_resUpCalc :
    resImpRule16 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule17 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule17_mem_resUpCalc :
    resImpRule17 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule18 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule18_mem_resUpCalc :
    resImpRule18 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])
/-- `resImpRule19 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resImpRule19_mem_resUpCalc :
    resImpRule19 p q ∈ (resUpCalc p q r).schemas := mem_up_imp (by simp [resImpRules])

/-- `resNegRule1 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule1_mem_resUpCalc :
    resNegRule1 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule2 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule2_mem_resUpCalc :
    resNegRule2 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule3 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule3_mem_resUpCalc :
    resNegRule3 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule4 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule4_mem_resUpCalc :
    resNegRule4 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule5 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule5_mem_resUpCalc :
    resNegRule5 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule6 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule6_mem_resUpCalc :
    resNegRule6 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule7 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule7_mem_resUpCalc :
    resNegRule7 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])
/-- `resNegRule8 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resNegRule8_mem_resUpCalc :
    resNegRule8 p ∈ (resUpCalc p q r).schemas := mem_up_neg (by simp [resNegRules])

/-- `resConsRule1 p` belongs to `(resUpCalc p q r).schemas`. -/
theorem resConsRule1_mem_resUpCalc :
    resConsRule1 p ∈ (resUpCalc p q r).schemas := mem_up_cons (by simp [resConsRules])

/-- `resAndRule1 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule1_mem_resUpCalc :
    resAndRule1 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule2 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule2_mem_resUpCalc :
    resAndRule2 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule3 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule3_mem_resUpCalc :
    resAndRule3 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule4 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule4_mem_resUpCalc :
    resAndRule4 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule5 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule5_mem_resUpCalc :
    resAndRule5 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule6 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule6_mem_resUpCalc :
    resAndRule6 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule7 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule7_mem_resUpCalc :
    resAndRule7 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule8 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule8_mem_resUpCalc :
    resAndRule8 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule9 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule9_mem_resUpCalc :
    resAndRule9 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule10 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule10_mem_resUpCalc :
    resAndRule10 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule11 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule11_mem_resUpCalc :
    resAndRule11 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule12 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule12_mem_resUpCalc :
    resAndRule12 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule13 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule13_mem_resUpCalc :
    resAndRule13 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule14 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule14_mem_resUpCalc :
    resAndRule14 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule15 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule15_mem_resUpCalc :
    resAndRule15 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])
/-- `resAndRule16 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resAndRule16_mem_resUpCalc :
    resAndRule16 p q ∈ (resUpCalc p q r).schemas := mem_up_and (by simp [resAndRules])

/-- `resOrRule1 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule1_mem_resUpCalc :
    resOrRule1 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule2 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule2_mem_resUpCalc :
    resOrRule2 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule3 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule3_mem_resUpCalc :
    resOrRule3 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule4 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule4_mem_resUpCalc :
    resOrRule4 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule5 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule5_mem_resUpCalc :
    resOrRule5 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule6 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule6_mem_resUpCalc :
    resOrRule6 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule7 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule7_mem_resUpCalc :
    resOrRule7 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule8 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule8_mem_resUpCalc :
    resOrRule8 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule9 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule9_mem_resUpCalc :
    resOrRule9 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule10 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule10_mem_resUpCalc :
    resOrRule10 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule11 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule11_mem_resUpCalc :
    resOrRule11 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule12 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule12_mem_resUpCalc :
    resOrRule12 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule13 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule13_mem_resUpCalc :
    resOrRule13 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule14 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule14_mem_resUpCalc :
    resOrRule14 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule15 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule15_mem_resUpCalc :
    resOrRule15 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])
/-- `resOrRule16 p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resOrRule16_mem_resUpCalc :
    resOrRule16 p q ∈ (resUpCalc p q r).schemas := mem_up_or (by simp [resOrRules])

/-- `resTopBotRule1` belongs to `(resUpCalc p q r).schemas`. -/
theorem resTopBotRule1_mem_resUpCalc :
    (resTopBotRule1 : SetSetRule ppImpLang P) ∈ (resUpCalc p q r).schemas :=
  mem_up_topBot (by simp [resTopBotRules])
/-- `resTopBotRule2` belongs to `(resUpCalc p q r).schemas`. -/
theorem resTopBotRule2_mem_resUpCalc :
    (resTopBotRule2 : SetSetRule ppImpLang P) ∈ (resUpCalc p q r).schemas :=
  mem_up_topBot (by simp [resTopBotRules])
/-- `resTopBotRule3` belongs to `(resUpCalc p q r).schemas`. -/
theorem resTopBotRule3_mem_resUpCalc :
    (resTopBotRule3 : SetSetRule ppImpLang P) ∈ (resUpCalc p q r).schemas :=
  mem_up_topBot (by simp [resTopBotRules])
/-- `resTopBotRule4` belongs to `(resUpCalc p q r).schemas`. -/
theorem resTopBotRule4_mem_resUpCalc :
    (resTopBotRule4 : SetSetRule ppImpLang P) ∈ (resUpCalc p q r).schemas :=
  mem_up_topBot (by simp [resTopBotRules])

/-- `resRuleDAnd p q r` belongs to `(resUpCalc p q r).schemas`. -/
theorem resRuleDAnd_mem_resUpCalc :
    resRuleDAnd p q r ∈ (resUpCalc p q r).schemas := mem_up_d (by simp)
/-- `resRuleDLeq p q` belongs to `(resUpCalc p q r).schemas`. -/
theorem resRuleDLeq_mem_resUpCalc :
    resRuleDLeq p q ∈ (resUpCalc p q r).schemas := mem_up_d (by simp)
/-- `resRuleDNotTopT p q r` belongs to `(resLeqCalc p q r).schemas`. -/
theorem resRuleDNotTopT_mem_resLeqCalc :
    resRuleDNotTopT p q r ∈ (resLeqCalc p q r).schemas := by simp [resLeqCalc]

end Membership

/-! ### 5. Soundness of `resUpCalc` and `resLeqCalc` -/

section Soundness

variable {P : Type*}

private structure FinRule (n : ℕ) where
  prem : List (ppImpLang.Term (Fin n))
  conc : List (ppImpLang.Term (Fin n))

private def listToSet {α : Type*} : List α → Set α
  | [] => ∅
  | [a] => {a}
  | a :: b :: t => insert a (listToSet (b :: t))

private theorem mem_listToSet {α : Type*} (l : List α) (x : α) :
    x ∈ listToSet l ↔ x ∈ l := by
  induction l with
  | nil => simp [listToSet]
  | cons a t ih =>
    cases t with
    | nil => simp [listToSet]
    | cons b t' => simp [listToSet, ih]

private def instTerm {n : ℕ} (vars : Fin n → P) : ppImpLang.Term (Fin n) → ppImpLang.Term P
  | .var i => Term.var (vars i)
  | .func (l := 0) BLNullOp.bot _ => ppImpBot
  | .func (l := 0) BLNullOp.top _ => ppImpTop
  | .func (l := 1) PPUnaryOp.neg ts => ppImpNeg (instTerm vars (ts 0))
  | .func (l := 1) PPUnaryOp.cons ts => ppImpCons (instTerm vars (ts 0))
  | .func (l := 2) DMImpBinOp.and ts =>
      ppImpAnd (instTerm vars (ts 0)) (instTerm vars (ts 1))
  | .func (l := 2) DMImpBinOp.or ts =>
      ppImpOr (instTerm vars (ts 0)) (instTerm vars (ts 1))
  | .func (l := 2) DMImpBinOp.imp ts =>
      ppImpImp (instTerm vars (ts 0)) (instTerm vars (ts 1))
  | .func (l := _ + 3) f _ => nomatch f

private def FinRule.inst {n : ℕ} (r₀ : FinRule n) (vars : Fin n → P) : SetSetRule ppImpLang P where
  premises := listToSet (r₀.prem.map (instTerm vars))
  conclusions := listToSet (r₀.conc.map (instTerm vars))

private def evalSix {n : ℕ} (env : Fin n → Order.ParadefiniteSix) :
    ppImpLang.Term (Fin n) → Order.ParadefiniteSix
  | .var i => env i
  | .func (l := 0) BLNullOp.bot _ => .ef
  | .func (l := 0) BLNullOp.top _ => .et
  | .func (l := 1) PPUnaryOp.neg ts => InvolutionLattice.inv (evalSix env (ts 0))
  | .func (l := 1) PPUnaryOp.cons ts =>
      Order.PerfectParadefiniteAlgebra.cons (evalSix env (ts 0))
  | .func (l := 2) DMImpBinOp.and ts => evalSix env (ts 0) ⊓ evalSix env (ts 1)
  | .func (l := 2) DMImpBinOp.or ts => evalSix env (ts 0) ⊔ evalSix env (ts 1)
  | .func (l := 2) DMImpBinOp.imp ts => evalSix env (ts 0) ⇨ evalSix env (ts 1)
  | .func (l := _ + 3) f _ => nomatch f

private theorem realize_instTerm {n : ℕ} (vars : Fin n → P) (v : P → Order.ParadefiniteSix)
    (t : ppImpLang.Term (Fin n)) :
    (instTerm vars t).realize v = evalSix (fun i ↦ v (vars i)) t := by
  induction t with
  | var i => rfl
  | func f ts ih =>
    rename_i k
    match k, f with
    | 0, BLNullOp.bot => rfl
    | 0, BLNullOp.top => rfl
    | 1, PPUnaryOp.neg => exact congrArg InvolutionLattice.inv (ih 0)
    | 1, PPUnaryOp.cons => exact congrArg Order.PerfectParadefiniteAlgebra.cons (ih 0)
    | 2, DMImpBinOp.and => exact congrArg₂ (· ⊓ ·) (ih 0) (ih 1)
    | 2, DMImpBinOp.or => exact congrArg₂ (· ⊔ ·) (ih 0) (ih 1)
    | 2, DMImpBinOp.imp => exact congrArg₂ (· ⇨ ·) (ih 0) (ih 1)
    | _ + 3, f => nomatch f

private def allSix : List Order.ParadefiniteSix := [.ef, .f, .n, .b, .t, .et]
private def posSix : List Order.ParadefiniteSix := [.f, .n, .b, .t, .et]
private def primeSix : List Order.ParadefiniteSix := [.f, .n, .b, .et]

private theorem mem_allSix (x : Order.ParadefiniteSix) : x ∈ allSix := by cases x <;> decide
private theorem mem_boolList (b : Bool) : b ∈ ([false, true] : List Bool) := by
  cases b <;> decide
private theorem mem_posSix_of_ne_ef {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    a ∈ posSix := by
  cases a <;> simp_all [posSix]

private def allSixTuple : (n : ℕ) → List (Fin n → Order.ParadefiniteSix)
  | 0 => [Fin.elim0]
  | n + 1 => allSix.flatMap fun x ↦ (allSixTuple n).map fun env ↦ Fin.cons x env

private theorem mem_allSixTuple : ∀ {n : ℕ} (env : Fin n → Order.ParadefiniteSix),
    env ∈ allSixTuple n
  | 0, env => by
    have : env = Fin.elim0 := funext fun i ↦ i.elim0
    simp [allSixTuple, this]
  | n + 1, env => by
    rw [allSixTuple, List.mem_flatMap]
    exact ⟨env 0, mem_allSix _, List.mem_map.mpr
      ⟨Fin.tail env, mem_allSixTuple _, Fin.cons_self_tail env⟩⟩

private def instRules {n : ℕ} (vars : Fin n → P) :
    List (FinRule n) → Set (SetSetRule ppImpLang P)
  | [] => ∅
  | [r₀] => {r₀.inst vars}
  | r₀ :: r₁ :: rs => insert (r₀.inst vars) (instRules vars (r₁ :: rs))

private theorem mem_instRules {n : ℕ} (vars : Fin n → P) (rs : List (FinRule n))
    {rl : SetSetRule ppImpLang P} (h : rl ∈ instRules vars rs) :
    ∃ r₀ ∈ rs, rl = r₀.inst vars := by
  induction rs with
  | nil => cases h
  | cons r₀ rs ih =>
    cases rs with
    | nil => rcases h with rfl; exact ⟨r₀, List.mem_cons_self, rfl⟩
    | cons r₁ rs' =>
      rcases h with rfl | h
      · exact ⟨r₀, List.mem_cons_self, rfl⟩
      · obtain ⟨r', hr', rfl⟩ := ih h
        exact ⟨r', List.mem_cons_of_mem _ hr', rfl⟩

private def checkRulePredB {n : ℕ} (pred : Order.ParadefiniteSix → Bool) (r₀ : FinRule n) : Bool :=
  (allSixTuple n).all fun env ↦
    !(r₀.prem.all fun γ ↦ pred (evalSix env γ)) ||
      (r₀.conc.any fun δ ↦ pred (evalSix env δ))

private theorem sound_of_checkRulePredB {n : ℕ}
    (pred : Order.ParadefiniteSix → Bool) (D : Set Order.ParadefiniteSix)
    (hmem : ∀ u : Order.ParadefiniteSix, u ∈ D ↔ pred u = true)
    (r₀ : FinRule n) (hcheck : checkRulePredB pred r₀ = true) (vars : Fin n → P) :
    (⟨D⟩ : LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P
      (r₀.inst vars).premises (r₀.inst vars).conclusions := by
  rw [LogicalMatrix.setSetRel_iff]
  intro v hv
  have h3 := (List.all_eq_true.mp hcheck) (fun i ↦ v (vars i)) (mem_allSixTuple _)
  have hpre : (r₀.prem.all fun γ ↦ pred (evalSix (fun i ↦ v (vars i)) γ)) = true := by
    rw [List.all_eq_true]
    intro γ hγ
    rw [← hmem, ← realize_instTerm]
    exact hv _ ((mem_listToSet _ _).mpr (List.mem_map.mpr ⟨γ, hγ, rfl⟩))
  rw [hpre, Bool.not_true, Bool.false_or, List.any_eq_true] at h3
  rcases h3 with ⟨δ, hδ, hδD⟩
  refine ⟨instTerm vars δ, (mem_listToSet _ _).mpr (List.mem_map.mpr ⟨δ, hδ, rfl⟩), ?_⟩
  rw [hmem, realize_instTerm]
  exact hδD

private def checkRulesOnListB {n : ℕ}
    (as : List Order.ParadefiniteSix) (rs : List (FinRule n)) : Bool :=
  as.all fun a ↦ rs.all fun r₀ ↦ checkRulePredB (fun u ↦ decide (a ≤ u)) r₀

private theorem sound_of_checkRulesOnListB {n : ℕ}
    (as : List Order.ParadefiniteSix) (rs : List (FinRule n))
    (hcheck : checkRulesOnListB as rs = true)
    (vars : Fin n → P) {a : Order.ParadefiniteSix} (ha : a ∈ as)
    {rl : SetSetRule ppImpLang P} (hrl : ∃ r₀ ∈ rs, rl = r₀.inst vars) :
    (⟨Set.Ici a⟩ : LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P
      rl.premises rl.conclusions := by
  rcases hrl with ⟨r₀, hr₀, rfl⟩
  exact sound_of_checkRulePredB (fun u ↦ decide (a ≤ u)) (Set.Ici a) (fun u ↦ by simp)
    r₀ ((List.all_eq_true.mp ((List.all_eq_true.mp hcheck) a ha)) r₀ hr₀) vars

private def memMask (df dn db dt : Bool) : Order.ParadefiniteSix → Bool
  | .ef => false | .f => df | .n => dn | .b => db | .t => dt | .et => true

private def checkRulesAllMasksB {n : ℕ} (rs : List (FinRule n)) : Bool :=
  ([false, true] : List Bool).all fun df ↦
    ([false, true] : List Bool).all fun dn ↦
      ([false, true] : List Bool).all fun db ↦
        ([false, true] : List Bool).all fun dt ↦
          rs.all fun r₀ ↦ checkRulePredB (memMask df dn db dt) r₀

private theorem sound_of_checkRulesAllMasksB {n : ℕ}
    (rs : List (FinRule n)) (hcheck : checkRulesAllMasksB rs = true)
    {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) (hbot : (⊥ : Order.ParadefiniteSix) ∉ D)
    (vars : Fin n → P) {rl : SetSetRule ppImpLang P} (hrl : ∃ r₀ ∈ rs, rl = r₀.inst vars) :
    (⟨D⟩ : LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P
      rl.premises rl.conclusions := by
  classical
  rcases hrl with ⟨r₀, hr₀, rfl⟩
  let df := decide (Order.ParadefiniteSix.f ∈ D)
  let dn := decide (Order.ParadefiniteSix.n ∈ D)
  let db := decide (Order.ParadefiniteSix.b ∈ D)
  let dt := decide (Order.ParadefiniteSix.t ∈ D)
  have hmem : ∀ u : Order.ParadefiniteSix, u ∈ D ↔ memMask df dn db dt u = true := by
    intro u
    cases u
    · simpa [memMask, ← ParadefiniteSix.bot_eq] using hbot
    · simp [memMask, df]
    · simp [memMask, dn]
    · simp [memMask, db]
    · simp [memMask, dt]
    · simpa [memMask, ← ParadefiniteSix.top_eq] using htop
  have h4 := (List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp
    ((List.all_eq_true.mp hcheck) df (mem_boolList _))) dn (mem_boolList _)))
    db (mem_boolList _))) dt (mem_boolList _)
  exact sound_of_checkRulePredB (memMask df dn db dt) D hmem r₀
    ((List.all_eq_true.mp h4) r₀ hr₀) vars

private def w0 : ppImpLang.Term (Fin 1) := Term.var 0
private def u0 : ppImpLang.Term (Fin 2) := Term.var 0
private def u1 : ppImpLang.Term (Fin 2) := Term.var 1
private def v0 : ppImpLang.Term (Fin 3) := Term.var 0
private def v1 : ppImpLang.Term (Fin 3) := Term.var 1
private def v2 : ppImpLang.Term (Fin 3) := Term.var 2
private abbrev pC {n : ℕ} := @ppImpCons (Fin n)
private abbrev pI {n : ℕ} := @ppImpImp (Fin n)
private abbrev pN {n : ℕ} := @ppImpNeg (Fin n)
private abbrev pA {n : ℕ} := @ppImpAnd (Fin n)
private abbrev pO {n : ℕ} := @ppImpOr (Fin n)
private abbrev pU {n : ℕ} := @ppImpUp (Fin n)
private abbrev pD {n : ℕ} := @ppImpDown (Fin n)

private def diamondFinRules : List (FinRule 3) :=
  [ ⟨[], [pU v0, pD v0]⟩, ⟨[], [pC (pI v0 v0)]⟩,
    ⟨[pC (pI v0 v1), pC (pI v1 v2)], [pC v1, pC (pI v0 v2)]⟩,
    ⟨[], [pD v0, pC v1, pC (pI v1 v0)]⟩, ⟨[], [pU v0, pC (pI v0 v1)]⟩,
    ⟨[pU v0, pC (pI v0 v1)], [pC v0, pU v1]⟩, ⟨[pD v1, pC (pI v0 v1)], [pC v1, pD v0]⟩,
    ⟨[pU v0, pD v1, pC (pI v0 v1)], [pC v1, pC (pI v1 v0)]⟩,
    ⟨[pD v0, pU v2], [pC v0, pC (pI v0 v1), pC (pI v0 v2), pC (pI v1 v2)]⟩ ]

private def impFinRules : List (FinRule 2) :=
  [ ⟨[pC u1], [pC (pI u0 u1)]⟩, ⟨[u1], [pI u0 u1]⟩, ⟨[u0, pI u0 u1], [u1]⟩,
    ⟨[pC u0, u0, pC (pI u0 u1)], [pC u1]⟩, ⟨[pC u0, u0, pD (pI u0 u1)], [pD u1]⟩,
    ⟨[pC u0, u0, pU (pI u0 u1)], [pU u1]⟩, ⟨[pU u1], [pU (pI u0 u1)]⟩,
    ⟨[pD u1], [pD (pI u0 u1)]⟩, ⟨[], [pC (pI u1 (pI u0 u1))]⟩,
    ⟨[pC u0], [u0, pC (pI u0 u1)]⟩, ⟨[pC u0], [u0, pI u0 u1]⟩,
    ⟨[pC u1, pI u0 u1], [u1, pC u0]⟩, ⟨[pC (pI u0 u1)], [pC u1, pI u0 u1]⟩,
    ⟨[], [pD u0, pC (pI u0 u1), pC (pI (pI u0 u1) u1)]⟩,
    ⟨[pU u0, pC (pI u0 u1)], [pC u0, pU u1]⟩, ⟨[pD u0], [pC u0, pU (pI u0 u1)]⟩,
    ⟨[], [pC u0, pD (pI u0 u1)]⟩, ⟨[pU u0, pC (pI u0 (pI u0 u1))], [pC u0, pU u1]⟩,
    ⟨[pU u1], [pC (pI u0 u1), pC (pI (pI u0 u1) u1)]⟩ ]

private def negFinRules : List (FinRule 1) :=
  [ ⟨[pC w0], [w0, pN w0]⟩, ⟨[pC w0, w0, pN w0], []⟩, ⟨[pC w0], [pC (pN w0)]⟩,
    ⟨[pC (pN w0)], [pC w0]⟩, ⟨[pU (pN w0)], [pD w0]⟩, ⟨[pD (pN w0)], [pU w0]⟩,
    ⟨[pD w0], [pU (pN w0)]⟩, ⟨[pU w0], [pD (pN w0)]⟩ ]

private def andFinRules : List (FinRule 2) :=
  [ ⟨[pC u0, pC u1], [pC (pA u0 u1)]⟩, ⟨[u0, u1], [pA u0 u1]⟩, ⟨[pA u0 u1], [u1]⟩,
    ⟨[u0, pC (pA u0 u1)], [pC u1]⟩, ⟨[pC u0], [pC (pI u1 (pA u0 u1))]⟩,
    ⟨[], [pC (pI (pA u0 u1) u1)]⟩, ⟨[pA u0 u1], [u0]⟩, ⟨[u1, pC (pA u0 u1)], [pC u0]⟩,
    ⟨[pC u1], [pC (pI u0 (pA u0 u1))]⟩, ⟨[], [pC (pI (pA u0 u1) u0)]⟩,
    ⟨[pC u0], [u0, pC (pA u0 u1)]⟩, ⟨[pC u1], [u1, pC (pA u0 u1)]⟩,
    ⟨[pC (pA u0 u1)], [pC u0, pC u1]⟩, ⟨[pC (pI u0 u1)], [pC (pI u0 (pA u0 u1))]⟩,
    ⟨[pC (pI u1 u0)], [pC (pI u1 (pA u0 u1))]⟩,
    ⟨[pD u0, pU (pA u0 u1)], [pC u0, pC (pI u0 u1)]⟩ ]

private def orFinRules : List (FinRule 2) :=
  [ ⟨[pC u0, pC u1], [pC (pO u0 u1)]⟩, ⟨[pC u0, pO u0 u1], [u0, u1]⟩, ⟨[u1], [pO u0 u1]⟩,
    ⟨[pC (pO u0 u1)], [u0, pC u1]⟩, ⟨[], [pC (pI u1 (pO u0 u1))]⟩,
    ⟨[pC u0], [u0, pC (pI (pO u0 u1) u1)]⟩, ⟨[u0], [pO u0 u1]⟩,
    ⟨[pC (pO u0 u1)], [u1, pC u0]⟩, ⟨[], [pC (pI u0 (pO u0 u1))]⟩,
    ⟨[pC u1], [u1, pC (pI (pO u0 u1) u0)]⟩, ⟨[u0, pC u0], [pC (pO u0 u1)]⟩,
    ⟨[u1, pC u1], [pC (pO u0 u1)]⟩, ⟨[pC (pO u0 u1)], [pC u0, pC u1]⟩,
    ⟨[pC (pI u0 u1)], [pC (pI (pO u0 u1) u1)]⟩, ⟨[pC (pI u1 u0)], [pC (pI (pO u0 u1) u0)]⟩,
    ⟨[pU u1, pD (pO u0 u1)], [pC u0, pC (pI u0 u1)]⟩ ]

private def topBotFinRules : List (FinRule 0) :=
  [ ⟨[], [ppImpTop]⟩, ⟨[], [pC ppImpTop]⟩, ⟨[ppImpBot], []⟩, ⟨[], [pC ppImpBot]⟩ ]

private def dAndFinRule : FinRule 3 :=
  ⟨[v0, pD v0, v1], [pC v0, pC (pI v0 v1), pC v2, v2]⟩
private def dLeqFinRule : FinRule 2 := ⟨[u0, pC (pI u0 u1)], [pC u1, u1]⟩
private def dNotTopTFinRule : FinRule 3 := ⟨[v2, pU v1], [pD v2, pC (pI v0 v1), v0, v1]⟩

private theorem diamondFinRules_sound_masks :
    checkRulesAllMasksB diamondFinRules = true := by decide
private theorem impFinRules_sound_pos : checkRulesOnListB posSix impFinRules = true := by decide
private theorem negFinRules_sound_pos : checkRulesOnListB posSix negFinRules = true := by decide
private theorem andFinRules_sound_pos : checkRulesOnListB posSix andFinRules = true := by decide
private theorem orFinRules_sound_pos : checkRulesOnListB posSix orFinRules = true := by decide
private theorem topBotFinRules_sound_pos :
    checkRulesOnListB posSix topBotFinRules = true := by decide
private theorem dAndFinRule_sound_pos : checkRulesOnListB posSix [dAndFinRule] = true := by decide
private theorem dLeqFinRule_sound_pos : checkRulesOnListB posSix [dLeqFinRule] = true := by decide
private theorem dNotTopTFinRule_sound_prime :
    checkRulesOnListB primeSix [dNotTopTFinRule] = true := by decide

private theorem sound_pos_of_mem {n : ℕ} (rs : List (FinRule n))
    (hcheck : checkRulesOnListB posSix rs = true) {a : Order.ParadefiniteSix} (ha : a ≠ .ef)
    (vars : Fin n → P) {rl : SetSetRule ppImpLang P} (hrl : ∃ r₀ ∈ rs, rl = r₀.inst vars) :
    (⟨Set.Ici a⟩ : LogicalMatrix ppImpLang Order.ParadefiniteSix).setSetRel P
      rl.premises rl.conclusions :=
  sound_of_checkRulesOnListB posSix rs hcheck vars (mem_posSix_of_ne_ef ha) hrl

/-- `resDiamondCalc` is sound for any matrix `⟨ParadefiniteSix, D⟩` with `⊤ ∈ D` and `⊥ ∉ D`. -/
theorem resDiamondCalc_sound_of_top_mem_bot_notMem (p q r : P)
    {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) (hbot : (⊥ : Order.ParadefiniteSix) ∉ D) :
    (resDiamondCalc p q r).SoundForMatrix ⟨D⟩ := fun _ hrl ↦
  sound_of_checkRulesAllMasksB diamondFinRules diamondFinRules_sound_masks htop hbot
    ![p, q, r] (mem_instRules ![p, q, r] diamondFinRules hrl)

/-- `resDiamondCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resDiamondCalc_sound_principal (p q r : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resDiamondCalc p q r).SoundForMatrix ⟨Set.Ici a⟩ :=
  resDiamondCalc_sound_of_top_mem_bot_notMem p q r (Set.mem_Ici.mpr le_top)
    (by rw [Set.mem_Ici, le_bot_iff, ParadefiniteSix.bot_eq]; exact ha)

/-- `resImpCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resImpCalc_sound_principal (p q : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resImpCalc p q).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem impFinRules impFinRules_sound_pos ha ![p, q]
    (mem_instRules ![p, q] impFinRules hrl)

/-- `resNegCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resNegCalc_sound_principal (p : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resNegCalc p).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem negFinRules negFinRules_sound_pos ha ![p]
    (mem_instRules ![p] negFinRules hrl)

/-- `resConsCalc` is sound for any matrix `⟨ParadefiniteSix, D⟩` containing `⊤`. -/
theorem resConsCalc_sound_of_top_mem (p : P) {D : Set Order.ParadefiniteSix}
    (htop : (⊤ : Order.ParadefiniteSix) ∈ D) :
    (resConsCalc p).SoundForMatrix ⟨D⟩ := by
  rintro rl rfl
  rw [LogicalMatrix.setSetRel_iff]
  intro v _
  refine ⟨ppImpCons (ppImpCons (Term.var p)), Set.mem_singleton _, ?_⟩
  simpa [Order.PerfectParadefiniteAlgebra.cons_cons, ← ParadefiniteSix.top_eq] using htop

/-- `resConsCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resConsCalc_sound_principal (p : P) {a : Order.ParadefiniteSix} (_ha : a ≠ .ef) :
    (resConsCalc p).SoundForMatrix ⟨Set.Ici a⟩ :=
  resConsCalc_sound_of_top_mem p (Set.mem_Ici.mpr le_top)

/-- `resAndCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resAndCalc_sound_principal (p q : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resAndCalc p q).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem andFinRules andFinRules_sound_pos ha ![p, q]
    (mem_instRules ![p, q] andFinRules hrl)

/-- `resOrCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resOrCalc_sound_principal (p q : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resOrCalc p q).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem orFinRules orFinRules_sound_pos ha ![p, q]
    (mem_instRules ![p, q] orFinRules hrl)

/-- `resTopBotCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resTopBotCalc_sound_principal {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resTopBotCalc : SetSetCalculus ppImpLang P).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem topBotFinRules topBotFinRules_sound_pos ha ![]
    (mem_instRules ![] topBotFinRules hrl)

/-- `resRuleDAnd` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resRuleDAnd_sound_principal (p q r : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (⟨{resRuleDAnd p q r}⟩ : SetSetCalculus ppImpLang P).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem [dAndFinRule] dAndFinRule_sound_pos ha ![p, q, r]
    (mem_instRules ![p, q, r] [dAndFinRule] hrl)

/-- `resRuleDLeq` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` whenever `a ≠ .ef`. -/
theorem resRuleDLeq_sound_principal (p q : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (⟨{resRuleDLeq p q}⟩ : SetSetCalculus ppImpLang P).SoundForMatrix ⟨Set.Ici a⟩ := fun _ hrl ↦
  sound_pos_of_mem [dLeqFinRule] dLeqFinRule_sound_pos ha ![p, q]
    (mem_instRules ![p, q] [dLeqFinRule] hrl)

/-- `resUpCalc` is sound for `⟨ParadefiniteSix, Set.Ici a⟩` for every `a ≠ .ef`. -/
theorem resUpCalc_sound_principal (p q r : P) {a : Order.ParadefiniteSix} (ha : a ≠ .ef) :
    (resUpCalc p q r).SoundForMatrix ⟨Set.Ici a⟩ := by
  intro rl hrl
  simp only [resUpCalc_schemas, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hrl
  rcases hrl with (((((((h | h) | h) | h) | h) | h) | h) | (rfl | rfl))
  · exact resDiamondCalc_sound_principal p q r ha rl h
  · exact resImpCalc_sound_principal p q ha rl h
  · exact resNegCalc_sound_principal p ha rl h
  · exact resConsCalc_sound_principal p ha rl h
  · exact resAndCalc_sound_principal p q ha rl h
  · exact resOrCalc_sound_principal p q ha rl h
  · exact resTopBotCalc_sound_principal ha rl h
  · exact resRuleDAnd_sound_principal p q r ha _ rfl
  · exact resRuleDLeq_sound_principal p q ha _ rfl

/-- `resRuleDNotTopT` is sound for `⟨ParadefiniteSix, D⟩` for every prime filter `D`. -/
theorem resRuleDNotTopT_sound_prime (p q r : P) {D : Set Order.ParadefiniteSix}
    (hD : Order.IsPrimeFilter D) :
    (⟨{resRuleDNotTopT p q r}⟩ : SetSetCalculus ppImpLang P).SoundForMatrix ⟨D⟩ := by
  rintro rl rfl
  rcases (Order.ParadefiniteSix.isPrimeFilter_iff D).mp hD with rfl | rfl | rfl | rfl <;>
    exact sound_of_checkRulesOnListB primeSix [dNotTopTFinRule] dNotTopTFinRule_sound_prime
      ![p, q, r] (by simp [primeSix]) ⟨dNotTopTFinRule, by simp, rfl⟩

/-- `resRuleDNotTopT` is NOT sound for `⟨ParadefiniteSix, Set.Ici .t⟩` when `p, q, r` are
pairwise distinct, witnessed by `v(r) = .t`, `v(p) = .n`, `v(q) = .b`. -/
theorem resRuleDNotTopT_unsound_upsetT {p q r : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (⟨{resRuleDNotTopT p q r}⟩ : SetSetCalculus ppImpLang P).SoundForMatrix
        ⟨Set.Ici Order.ParadefiniteSix.t⟩ := by
  classical
  intro hsound
  have hrel := hsound (resRuleDNotTopT p q r) (Set.mem_singleton _)
  rw [LogicalMatrix.setSetRel_iff] at hrel
  let v : P → Order.ParadefiniteSix := fun x ↦ if x = r then .t else if x = p then .n else .b
  have hvr : v r = .t := by simp [v]
  have hvp : v p = .n := by simp [v, hpr]
  have hvq : v q = .b := by simp [v, hqr, hpq.symm]
  obtain ⟨δ, hδ, hδD⟩ := hrel v fun γ hγ ↦ by
    simp only [resRuleDNotTopT, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · simp only [Set.mem_Ici, Term.realize_var, hvr]; decide
    · simp only [Set.mem_Ici, realize_ppImpUp, Term.realize_var, hvq]; decide
  simp only [resRuleDNotTopT, Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  rcases hδ with rfl | rfl | rfl | rfl <;>
    · simp only [Set.mem_Ici, realize_ppImpDown, realize_ppImpCons, realize_ppImpImp,
        Term.realize_var, hvr, hvp, hvq] at hδD
      exact absurd hδD (by decide)

/-- `resLeqCalc` is sound for `⟨ParadefiniteSix, D⟩` for every prime filter `D`. -/
theorem resLeqCalc_sound_prime (p q r : P) {D : Set Order.ParadefiniteSix}
    (hD : Order.IsPrimeFilter D) :
    (resLeqCalc p q r).SoundForMatrix ⟨D⟩ := by
  intro rl hrl
  simp only [resLeqCalc_schemas, Set.mem_union, Set.mem_singleton_iff] at hrl
  rcases hrl with hup | rfl
  · rcases (Order.ParadefiniteSix.isPrimeFilter_iff D).mp hD with rfl | rfl | rfl | rfl <;>
      exact resUpCalc_sound_principal p q r (by decide) rl hup
  · exact resRuleDNotTopT_sound_prime p q r hD _ rfl

end Soundness

end MatrixLogic
