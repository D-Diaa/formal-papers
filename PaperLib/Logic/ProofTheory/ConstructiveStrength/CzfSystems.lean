module

public import PaperLib.Logic.ProofTheory.ConstructiveStrength.Defs
public import Mathlib.SetTheory.ZFC.Basic
import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily

/-!
# Syntactic Constructive Set Theory ($\mathsf{CZF}$) and Extensions

This module formalizes pure intuitionistic first-order deductive systems
`PaperLib.ConstructiveStrength.CzfProves` for Aczel's constructive set theory $\mathsf{CZF}$ and
its extensions by the Regular Extension Axiom ($\mathsf{REA}$), union-regularity
($\mathsf{REA}_{\bigcup}$), Rathjen's algebraic weak inaccessibility ($\mathsf{wINACC}$), and full
$\omega$-sequence Relativized Dependent Choices ($\mathsf{RDC}$):

- pure De Bruijn set terms `PaperLib.ConstructiveStrength.SetTerm` and formulas
  `PaperLib.ConstructiveStrength.SetForm` with syntactic $\Delta_0$ classification
  `PaperLib.ConstructiveStrength.SetForm.IsDelta0`;
- first-order formulas for regularity, union-regularity, $\Omega$-meet closure, multi-valued
  function fullness, algebraic weak inaccessibility, and $\omega$-indexed $\mathsf{RDC}$ chains;
- syntactic $\Pi^0_1$ reducibilities
  $\mathsf{CZF} \le_{\Pi^0_1} \mathsf{CZF} + \mathsf{REA} \le_{\Pi^0_1}
  \mathsf{CZF} + \mathsf{REA}_{\bigcup} \le_{\Pi^0_1} \mathsf{CZF} + \mathsf{wINACC}$ and
  $\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC} \le_{\Pi^0_1}
  \mathsf{CZF} + \mathsf{wINACC} + \mathsf{RDC}$;
- classical $\mathsf{ZFC}$ soundness of $\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC}$ on
  `ZFSet.{0}` via the hereditary cardinality hierarchy $H_\kappa$, together with empty-domain and
  inconsistency-sharpness witnesses (`not_reaOnEmptyDomain`,
  `not_pi01Reducible_inconsistent_czfRea`).

## Main definitions

- `PaperLib.ConstructiveStrength.SetTerm`, `PaperLib.ConstructiveStrength.SetForm`,
  `PaperLib.ConstructiveStrength.SetForm.IsDelta0`,
  `PaperLib.ConstructiveStrength.isRegularSetForm`,
  `PaperLib.ConstructiveStrength.isUnionRegularSetForm`,
  `PaperLib.ConstructiveStrength.isAlgWinaccForm`,
  `PaperLib.ConstructiveStrength.reaAxiomForm`,
  `PaperLib.ConstructiveStrength.reaUnionAxiomForm`,
  `PaperLib.ConstructiveStrength.winaccAxiomForm`,
  `PaperLib.ConstructiveStrength.rdcSequenceForm`.
- `PaperLib.ConstructiveStrength.CzfSystem`, `PaperLib.ConstructiveStrength.CzfProves`,
  `PaperLib.ConstructiveStrength.CzfSystem.toPi01Theory`.

## Main results

- `PaperLib.ConstructiveStrength.CzfProves.mono`,
  `PaperLib.ConstructiveStrength.czfProves_rea_of_reaUnion`,
  `PaperLib.ConstructiveStrength.czfProves_reaUnion_of_winacc`.
- `PaperLib.ConstructiveStrength.czf_pi01Reducible_czfRea`,
  `PaperLib.ConstructiveStrength.czfRea_pi01Reducible_czfReaUnion`,
  `PaperLib.ConstructiveStrength.czfReaUnion_pi01Reducible_czfWinacc`,
  `PaperLib.ConstructiveStrength.czfWinacc_pi01Reducible_czfWinaccRdc`,
  `PaperLib.ConstructiveStrength.czfReaUnionRdc_pi01Reducible_czfWinaccRdc`.
- `PaperLib.ConstructiveStrength.czfReaUnionRdc_isPi01Sound`,
  `PaperLib.ConstructiveStrength.czfRea_isPi01Sound`,
  `PaperLib.ConstructiveStrength.czfRea_isConsistent`,
  `PaperLib.ConstructiveStrength.not_pi01Reducible_inconsistent_czfRea`,
  `PaperLib.ConstructiveStrength.not_reaOnEmptyDomain`,
  `PaperLib.ConstructiveStrength.czfProves_pi01_fst_pair_zero`,
  `PaperLib.ConstructiveStrength.czfProves_pi01_prec_zero`.

## References

- P. Aczel, *The Type Theoretic Interpretation of Constructive Set Theory*, Logic Colloquium '77,
  North-Holland (1978), `doi:10.1016/s0049-237x(08)71989-x`.
- P. Aczel, *The Type Theoretic Interpretation of Constructive Set Theory: Choice Principles*,
  The L.E.J. Brouwer Centenary Symposium, North-Holland (1982),
  `doi:10.1016/s0049-237x(09)70120-x`.
- P. Aczel, *The Type Theoretic Interpretation of Constructive Set Theory: Inductive Definitions*,
  Logic, Methodology and Philosophy of Science VII, North-Holland (1986),
  `doi:10.1016/s0049-237x(09)70683-4`.
- M. Rathjen, E. Griffor, and E. Palmgren, *Inaccessibility in constructive set theory and type
  theory*, Annals of Pure and Applied Logic (1998), `doi:10.1016/s0168-0072(97)00072-9`.

## Tags

proof theory, constructive set theory, regular extension axiom, weak inaccessibility
-/

public section

namespace PaperLib.ConstructiveStrength

/-- De Bruijn set terms of first-order constructive set theory with conservative primitive
recursive operations on finite von Neumann ordinals $\omega$. -/
inductive SetTerm : Type
  /-- De Bruijn set variable $v_i$. -/
  | var (i : ℕ) : SetTerm
  /-- Empty set constant $\emptyset$. -/
  | emptySet : SetTerm
  /-- Set of finite von Neumann ordinals $\omega$. -/
  | omegaSet : SetTerm
  /-- Finite ordinal zero $0 \in \omega$. -/
  | natZero : SetTerm
  /-- Finite ordinal successor on $\omega$. -/
  | natSucc (t : SetTerm) : SetTerm
  /-- Cantor pair on $\omega$. -/
  | natPair (a b : SetTerm) : SetTerm
  /-- Left Cantor unpairing on $\omega$. -/
  | natFst (t : SetTerm) : SetTerm
  /-- Right Cantor unpairing on $\omega$. -/
  | natSnd (t : SetTerm) : SetTerm
  /-- Conservative primitive recursive function symbol $p(t)$ on $\omega$. -/
  | natPrimrec (p : PrimrecTerm) (t : SetTerm) : SetTerm
  deriving DecidableEq

namespace SetTerm

/-- Default `SetTerm` witness (`SetTerm.emptySet`). -/
instance instInhabited : Inhabited SetTerm := ⟨.emptySet⟩

/-- Standard finite-ordinal numeral $\overline{n}$ in `SetTerm`. -/
@[expose] def numeral : ℕ → SetTerm
  | 0 => .natZero
  | n + 1 => .natSucc (numeral n)

/-- Shifts De Bruijn indices `≥ c` by `d` in a `SetTerm`. -/
@[expose] def shift : SetTerm → ℕ → ℕ → SetTerm
  | .var i, d, c => if i < c then .var i else .var (i + d)
  | .emptySet, _, _ => .emptySet
  | .omegaSet, _, _ => .omegaSet
  | .natZero, _, _ => .natZero
  | .natSucc t, d, c => .natSucc (t.shift d c)
  | .natPair a b, d, c => .natPair (a.shift d c) (b.shift d c)
  | .natFst t, d, c => .natFst (t.shift d c)
  | .natSnd t, d, c => .natSnd (t.shift d c)
  | .natPrimrec p t, d, c => .natPrimrec p (t.shift d c)

/-- Substitutes `s` (shifted by `c`) for De Bruijn variable `c` in a `SetTerm`. -/
@[expose] def substAt : SetTerm → ℕ → SetTerm → SetTerm
  | .var i, c, s =>
    if i < c then .var i
    else if i = c then s.shift c 0
    else .var (i - 1)
  | .emptySet, _, _ => .emptySet
  | .omegaSet, _, _ => .omegaSet
  | .natZero, _, _ => .natZero
  | .natSucc t, c, s => .natSucc (t.substAt c s)
  | .natPair a b, c, s => .natPair (a.substAt c s) (b.substAt c s)
  | .natFst t, c, s => .natFst (t.substAt c s)
  | .natSnd t, c, s => .natSnd (t.substAt c s)
  | .natPrimrec p t, c, s => .natPrimrec p (t.substAt c s)

/-- Swaps De Bruijn variables `c` and `c + 1` in a `SetTerm`. -/
@[expose] def swapAt (c : ℕ) : SetTerm → SetTerm
  | .var i =>
    if i = c then .var (c + 1)
    else if i = c + 1 then .var c
    else .var i
  | .emptySet => .emptySet
  | .omegaSet => .omegaSet
  | .natZero => .natZero
  | .natSucc t => .natSucc (t.swapAt c)
  | .natPair a b => .natPair (a.swapAt c) (b.swapAt c)
  | .natFst t => .natFst (t.swapAt c)
  | .natSnd t => .natSnd (t.swapAt c)
  | .natPrimrec p t => .natPrimrec p (t.swapAt c)

end SetTerm

/-- Pure first-order intuitionistic set-theoretic formulas over $\{\in, =\}$ with primitive bounded
and unbounded quantifiers. -/
inductive SetForm : Type
  /-- Falsum $\bot$. -/
  | bot : SetForm
  /-- Set equality $t_1 = t_2$. -/
  | eq (t₁ t₂ : SetTerm) : SetForm
  /-- Set membership $t_1 \in t_2$. -/
  | mem (t₁ t₂ : SetTerm) : SetForm
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : SetForm) : SetForm
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : SetForm) : SetForm
  /-- Implication $\varphi \to \psi$. -/
  | imp (φ ψ : SetForm) : SetForm
  /-- Bounded universal quantification $\forall x \in \mathrm{dom},\; \mathrm{body}$. -/
  | ball (dom : SetTerm) (body : SetForm) : SetForm
  /-- Bounded existential quantification $\exists x \in \mathrm{dom},\; \mathrm{body}$. -/
  | bex (dom : SetTerm) (body : SetForm) : SetForm
  /-- Unbounded universal quantification $\forall x,\; \mathrm{body}$. -/
  | all (body : SetForm) : SetForm
  /-- Unbounded existential quantification $\exists x,\; \mathrm{body}$. -/
  | ex (body : SetForm) : SetForm
  deriving DecidableEq

namespace SetForm

/-- Default `SetForm` witness (`SetForm.bot`). -/
instance instInhabited : Inhabited SetForm := ⟨.bot⟩

/-- Logical verum $\top \coloneqq \bot \to \bot$. -/
@[expose] def top : SetForm := .imp .bot .bot

/-- Logical negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
@[expose] def neg (φ : SetForm) : SetForm := .imp φ .bot

/-- Logical bi-implication $\varphi \leftrightarrow \psi$. -/
@[expose] def iff (φ ψ : SetForm) : SetForm := .and (.imp φ ψ) (.imp ψ φ)

/-- Syntactic $\Delta_0$ check: `true` iff the formula contains no unbounded `all` or `ex`. -/
@[expose] def IsDelta0 : SetForm → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsDelta0 && ψ.IsDelta0
  | .ball _ body | .bex _ body => body.IsDelta0
  | .all _ | .ex _ => false

/-- `SetForm.bot` is $\Delta_0$. -/
@[simp]
theorem isDelta0_bot : SetForm.bot.IsDelta0 = true := rfl

/-- Unbounded universal quantification is not $\Delta_0$. -/
@[simp]
theorem isDelta0_all (body : SetForm) : (SetForm.all body).IsDelta0 = false := rfl

/-- Unbounded existential quantification is not $\Delta_0$. -/
@[simp]
theorem isDelta0_ex (body : SetForm) : (SetForm.ex body).IsDelta0 = false := rfl

/-- Shifts De Bruijn indices `≥ c` by `d` in a `SetForm`. -/
@[expose] def shift : SetForm → ℕ → ℕ → SetForm
  | .bot, _, _ => .bot
  | .eq t₁ t₂, d, c => .eq (t₁.shift d c) (t₂.shift d c)
  | .mem t₁ t₂, d, c => .mem (t₁.shift d c) (t₂.shift d c)
  | .and φ ψ, d, c => .and (φ.shift d c) (ψ.shift d c)
  | .or φ ψ, d, c => .or (φ.shift d c) (ψ.shift d c)
  | .imp φ ψ, d, c => .imp (φ.shift d c) (ψ.shift d c)
  | .ball dom body, d, c => .ball (dom.shift d c) (body.shift d (c + 1))
  | .bex dom body, d, c => .bex (dom.shift d c) (body.shift d (c + 1))
  | .all body, d, c => .all (body.shift d (c + 1))
  | .ex body, d, c => .ex (body.shift d (c + 1))

/-- Substitutes `s` at cutoff `c` in a `SetForm`. -/
@[expose] def substAt : SetForm → ℕ → SetTerm → SetForm
  | .bot, _, _ => .bot
  | .eq t₁ t₂, c, s => .eq (t₁.substAt c s) (t₂.substAt c s)
  | .mem t₁ t₂, c, s => .mem (t₁.substAt c s) (t₂.substAt c s)
  | .and φ ψ, c, s => .and (φ.substAt c s) (ψ.substAt c s)
  | .or φ ψ, c, s => .or (φ.substAt c s) (ψ.substAt c s)
  | .imp φ ψ, c, s => .imp (φ.substAt c s) (ψ.substAt c s)
  | .ball dom body, c, s => .ball (dom.substAt c s) (body.substAt (c + 1) s)
  | .bex dom body, c, s => .bex (dom.substAt c s) (body.substAt (c + 1) s)
  | .all body, c, s => .all (body.substAt (c + 1) s)
  | .ex body, c, s => .ex (body.substAt (c + 1) s)

/-- Substitutes `s` for De Bruijn variable `0`. -/
@[expose] def subst0 (φ : SetForm) (s : SetTerm) : SetForm := φ.substAt 0 s

/-- Swaps De Bruijn variables `c` and `c + 1` in a `SetForm`. -/
@[expose] def swapAt (c : ℕ) : SetForm → SetForm
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.swapAt c) (t₂.swapAt c)
  | .mem t₁ t₂ => .mem (t₁.swapAt c) (t₂.swapAt c)
  | .and φ ψ => .and (φ.swapAt c) (ψ.swapAt c)
  | .or φ ψ => .or (φ.swapAt c) (ψ.swapAt c)
  | .imp φ ψ => .imp (φ.swapAt c) (ψ.swapAt c)
  | .ball dom body => .ball (dom.swapAt c) (body.swapAt (c + 1))
  | .bex dom body => .bex (dom.swapAt c) (body.swapAt (c + 1))
  | .all body => .all (body.swapAt (c + 1))
  | .ex body => .ex (body.swapAt (c + 1))

end SetForm

/-- Subset inclusion formula $u \subseteq v \coloneqq \forall z \in u,\; z \in v$. -/
@[expose] def subsetForm (u v : SetTerm) : SetForm :=
  .ball u (.mem (.var 0) (v.shift 1 0))

/-- Kuratowski ordered-pair characterization $p = \langle x, y \rangle = \{\{x\}, \{x, y\}\}$ as a
pure first-order formula. -/
@[expose] def isOrderedPairForm (p x y : SetTerm) : SetForm :=
  let x2 := x.shift 2 0
  let y2 := y.shift 2 0
  .and
    (.bex p (.all (.iff (.mem (.var 0) (.var 1)) (.eq (.var 0) x2))))
    (.and
      (.bex p (.all (.iff (.mem (.var 0) (.var 1)) (.or (.eq (.var 0) x2) (.eq (.var 0) y2)))))
      (.ball p
        (.or
          (.all (.iff (.mem (.var 0) (.var 1)) (.eq (.var 0) x2)))
          (.all (.iff (.mem (.var 0) (.var 1)) (.or (.eq (.var 0) x2) (.eq (.var 0) y2)))))))

/-- Formula asserting that $A$ is a transitive, inhabited regular set. -/
@[expose] def isRegularSetForm (A : SetTerm) : SetForm :=
  let A1 := A.shift 1 0
  let A2 := A.shift 2 0
  let A3 := A.shift 3 0
  let A4 := A.shift 4 0
  .and (.ball A (subsetForm (.var 0) A1))
    (.and (.bex A .top)
      (.ball A
        (.all
          (.imp
            (.ball (.var 0)
              (.bex A3 (.bex A4 (isOrderedPairForm (.var 2) (.var 1) (.var 0)))))
            (.imp
              (.ball (.var 1)
                (.bex A3 (.bex (.var 2) (isOrderedPairForm (.var 0) (.var 2) (.var 1)))))
              (.bex A2
                (.and
                  (.ball (.var 2)
                    (.bex (.var 1) (.bex (.var 3)
                      (isOrderedPairForm (.var 0) (.var 2) (.var 1)))))
                  (.ball (.var 0)
                    (.bex (.var 3) (.bex (.var 3)
                      (isOrderedPairForm (.var 0) (.var 1) (.var 2))))))))))))

/-- Formula asserting that $A$ is closed under arbitrary set unions. -/
@[expose] def isUnionClosedForm (A : SetTerm) : SetForm :=
  let A1 := A.shift 1 0
  .ball A
    (.bex A1
      (.all
        (.iff (.mem (.var 0) (.var 1))
          (.bex (.var 2) (.mem (.var 1) (.var 0))))))

/-- Formula asserting that $A$ is $\bigcup$-regular (`isRegularSetForm A ∧ isUnionClosedForm A`). -/
@[expose] def isUnionRegularSetForm (A : SetTerm) : SetForm :=
  .and (isRegularSetForm A) (isUnionClosedForm A)

/-- Formula asserting that $I$ is $\bigwedge$-closed over truth values
$\Omega = \mathcal{P}(\{0\})$. -/
@[expose] def isOmegaMeetClosedForm (I : SetTerm) : SetForm :=
  let I1 := I.shift 1 0
  .ball I
    (.imp
      (.ball (.var 0) (.ball (.var 0) (.eq (.var 0) .emptySet)))
      (.bex I1
        (.all
          (.iff (.mem (.var 0) (.var 1))
            (.and (.eq (.var 0) .emptySet)
              (.ball (.var 2) (.mem (.var 1) (.var 0))))))))

/-- Formula asserting that $r$ is a multi-valued function from $a$ to $b$. -/
@[expose] def isMvRelForm (r a b : SetTerm) : SetForm :=
  let a1 := a.shift 1 0
  let b1 := b.shift 1 0
  let b2 := b.shift 2 0
  let r2 := r.shift 2 0
  .and
    (.ball r (.bex a1 (.bex b2 (isOrderedPairForm (.var 2) (.var 1) (.var 0)))))
    (.ball a (.bex b1 (.bex r2 (isOrderedPairForm (.var 0) (.var 2) (.var 1)))))

/-- Formula asserting fullness of multi-valued function spaces inside $I$. -/
@[expose] def hasMvFullnessForm (I : SetTerm) : SetForm :=
  let I1 := I.shift 1 0
  let I2 := I.shift 2 0
  .ball I
    (.ball I1
      (.bex I2
        (.and
          (.ball (.var 0) (isMvRelForm (.var 0) (.var 3) (.var 2)))
          (.all
            (.imp (isMvRelForm (.var 0) (.var 3) (.var 2))
              (.bex (.var 1) (subsetForm (.var 0) (.var 1))))))))

/-- Rathjen's five-clause algebraic weak inaccessibility formula on a set $I$. -/
@[expose] def isAlgWinaccForm (I : SetTerm) : SetForm :=
  .and (isRegularSetForm I)
    (.and (.mem .omegaSet I)
      (.and (isUnionClosedForm I)
        (.and (isOmegaMeetClosedForm I) (hasMvFullnessForm I))))

/-- Closed Regular Extension Axiom $\mathsf{REA}$. -/
@[expose] def reaAxiomForm : SetForm :=
  .all (.ex (.and (.mem (.var 1) (.var 0)) (isRegularSetForm (.var 0))))

/-- Closed Union Regular Extension Axiom $\mathsf{REA}_{\bigcup}$. -/
@[expose] def reaUnionAxiomForm : SetForm :=
  .all (.ex (.and (.mem (.var 1) (.var 0)) (isUnionRegularSetForm (.var 0))))

/-- Closed Weakly Inaccessible Extension Axiom $\mathsf{wINACC}$. -/
@[expose] def winaccAxiomForm : SetForm :=
  .all (.ex (.and (.mem (.var 1) (.var 0)) (isAlgWinaccForm (.var 0))))

/-- Closed $\Pi^0_1$ sentence $\forall n \in \omega,\; p(n) = 0$ in `SetForm`. -/
@[expose] def czfPi01Form (p : PrimrecTerm) : SetForm :=
  .ball .omegaSet (.eq (.natPrimrec p (.var 0)) .natZero)

/-- Formula asserting that a single-valued $\omega$-indexed function $f$ witnesses a Relativized
Dependent Choices chain starting at $b_0$ along $(\varphi, \psi)$. -/
@[expose] def rdcSequenceForm (φ ψ : SetForm) (b₀ : SetTerm) : SetForm :=
  let b2 := b₀.shift 2 0
  let φ_x := ((φ.shift 1 0).shift 1 2).shift 1 2
  let ψ_xy := (ψ.shift 1 2).shift 1 2
  let isSingleValued : SetForm :=
    .ball .omegaSet
      (.all (.all
        (.imp
          (.and
            (.bex (.var 3) (isOrderedPairForm (.var 0) (.var 3) (.var 2)))
            (.bex (.var 3) (isOrderedPairForm (.var 0) (.var 3) (.var 1))))
          (.eq (.var 1) (.var 0)))))
  .ex
    (.and
      (.bex (.var 0) (isOrderedPairForm (.var 0) .natZero b2))
      (.and isSingleValued
        (.ball .omegaSet
          (.ex (.ex
            (.and
              (.bex (.var 3) (isOrderedPairForm (.var 0) (.var 3) (.var 2)))
              (.and
                (.bex (.var 3) (isOrderedPairForm (.var 0) (.natSucc (.var 3)) (.var 1)))
                (.and φ_x ψ_xy))))))))

/-- Named subsystems of constructive set theory over $\mathsf{CZF}$. -/
inductive CzfSystem : Type
  /-- Base Aczel constructive set theory $\mathsf{CZF}$. -/
  | czf : CzfSystem
  /-- $\mathsf{CZF} + \mathsf{REA}$. -/
  | czfRea : CzfSystem
  /-- $\mathsf{CZF} + \mathsf{REA}_{\bigcup}$. -/
  | czfReaUnion : CzfSystem
  /-- $\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC}$. -/
  | czfReaUnionRdc : CzfSystem
  /-- $\mathsf{CZF} + \mathsf{wINACC}$. -/
  | czfWinacc : CzfSystem
  /-- $\mathsf{CZF} + \mathsf{wINACC} + \mathsf{RDC}$. -/
  | czfWinaccRdc : CzfSystem
  deriving DecidableEq

namespace CzfSystem

/-- Default `CzfSystem` witness (`CzfSystem.czf`). -/
instance instInhabited : Inhabited CzfSystem := ⟨.czf⟩

/-- Whether `S` includes the Regular Extension Axiom $\mathsf{REA}$. -/
@[expose] def hasRea : CzfSystem → Bool
  | .czfRea => true
  | _ => false

/-- Whether `S` includes the Union Regular Extension Axiom $\mathsf{REA}_{\bigcup}$. -/
@[expose] def hasReaUnion : CzfSystem → Bool
  | .czfReaUnion | .czfReaUnionRdc => true
  | _ => false

/-- Whether `S` includes the Weakly Inaccessible Extension Axiom $\mathsf{wINACC}$. -/
@[expose] def hasWinacc : CzfSystem → Bool
  | .czfWinacc | .czfWinaccRdc => true
  | _ => false

/-- Whether `S` includes the Relativized Dependent Choices scheme $\mathsf{RDC}$. -/
@[expose] def hasRdc : CzfSystem → Bool
  | .czfReaUnionRdc | .czfWinaccRdc => true
  | _ => false

/-- Flagwise subsystem order on `CzfSystem`. -/
instance instLE : LE CzfSystem where
  le S₁ S₂ :=
    (S₁.hasRea → S₂.hasRea) ∧
    (S₁.hasReaUnion → S₂.hasReaUnion) ∧
    (S₁.hasWinacc → S₂.hasWinacc) ∧
    (S₁.hasRdc → S₂.hasRdc)

end CzfSystem

/-- Pure intuitionistic first-order natural-deduction calculus `CzfProves S Γ φ` for constructive
set theory with system flags `S : CzfSystem`. -/
inductive CzfProves (S : CzfSystem) : List SetForm → SetForm → Prop
  | hyp {Γ} {φ} : φ ∈ Γ → CzfProves S Γ φ
  | bot_elim {Γ} {φ} : CzfProves S Γ .bot → CzfProves S Γ φ
  | and_intro {Γ} {φ ψ} : CzfProves S Γ φ → CzfProves S Γ ψ → CzfProves S Γ (.and φ ψ)
  | and_elim_left {Γ} {φ ψ} : CzfProves S Γ (.and φ ψ) → CzfProves S Γ φ
  | and_elim_right {Γ} {φ ψ} : CzfProves S Γ (.and φ ψ) → CzfProves S Γ ψ
  | or_inl {Γ} {φ ψ} : CzfProves S Γ φ → CzfProves S Γ (.or φ ψ)
  | or_inr {Γ} {φ ψ} : CzfProves S Γ ψ → CzfProves S Γ (.or φ ψ)
  | or_elim {Γ} {φ ψ χ} :
      CzfProves S Γ (.or φ ψ) → CzfProves S (φ :: Γ) χ → CzfProves S (ψ :: Γ) χ → CzfProves S Γ χ
  | imp_intro {Γ} {φ ψ} : CzfProves S (φ :: Γ) ψ → CzfProves S Γ (.imp φ ψ)
  | imp_elim {Γ} {φ ψ} : CzfProves S Γ (.imp φ ψ) → CzfProves S Γ φ → CzfProves S Γ ψ
  | all_intro {Γ} {φ} : CzfProves S (Γ.map (·.shift 1 0)) φ → CzfProves S Γ (.all φ)
  | all_elim {Γ} {φ} (t : SetTerm) : CzfProves S Γ (.all φ) → CzfProves S Γ (φ.subst0 t)
  | ex_intro {Γ} {φ} (t : SetTerm) : CzfProves S Γ (φ.subst0 t) → CzfProves S Γ (.ex φ)
  | ex_elim {Γ} {φ ψ} :
      CzfProves S Γ (.ex φ) → CzfProves S (φ :: Γ.map (·.shift 1 0)) (ψ.shift 1 0) → CzfProves S Γ ψ
  | ball_def {Γ} {dom} {φ} :
      CzfProves S Γ (.iff (.ball dom φ) (.all (.imp (.mem (.var 0) (dom.shift 1 0)) φ)))
  | bex_def {Γ} {dom} {φ} :
      CzfProves S Γ (.iff (.bex dom φ) (.ex (.and (.mem (.var 0) (dom.shift 1 0)) φ)))
  | eq_refl {Γ} (t : SetTerm) : CzfProves S Γ (.eq t t)
  | eq_subst {Γ} {t₁ t₂} (φ : SetForm) :
      CzfProves S Γ (.eq t₁ t₂) → CzfProves S Γ (φ.subst0 t₁) → CzfProves S Γ (φ.subst0 t₂)
  | ax_ext {Γ} :
      CzfProves S Γ (.all (.all (.imp
        (.all (.iff (.mem (.var 0) (.var 2)) (.mem (.var 0) (.var 1))))
        (.eq (.var 1) (.var 0)))))
  | ax_empty {Γ} (t : SetTerm) : CzfProves S Γ (.neg (.mem t .emptySet))
  | ax_pairing {Γ} (a b : SetTerm) :
      CzfProves S Γ (.ex (.all (.iff (.mem (.var 0) (.var 1))
        (.or (.eq (.var 0) (a.shift 2 0)) (.eq (.var 0) (b.shift 2 0))))))
  | ax_union {Γ} (a : SetTerm) :
      CzfProves S Γ (.ex (.all (.iff (.mem (.var 0) (.var 1))
        (.bex (a.shift 2 0) (.mem (.var 1) (.var 0))))))
  | ax_omega_zero {Γ} : CzfProves S Γ (.mem .natZero .omegaSet)
  | ax_omega_succ {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.mem (.natSucc t) .omegaSet))
  | ax_nat_zero_ne_succ {Γ} (t : SetTerm) : CzfProves S Γ (.neg (.eq (.natSucc t) .natZero))
  | ax_nat_zero_eq_empty {Γ} : CzfProves S Γ (.eq .natZero .emptySet)
  | ax_nat_succ_mem {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet)
        (.all (.iff (.mem (.var 0) (.natSucc (t.shift 1 0)))
          (.or (.mem (.var 0) (t.shift 1 0)) (.eq (.var 0) (t.shift 1 0))))))
  | ax_nat_succ_inj {Γ} (t₁ t₂ : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem t₁ .omegaSet) (.mem t₂ .omegaSet))
        (.imp (.eq (.natSucc t₁) (.natSucc t₂)) (.eq t₁ t₂)))
  | ax_omega_ind {Γ} (φ : SetForm) :
      CzfProves S Γ (.imp (φ.subst0 .natZero)
        (.imp (.ball .omegaSet (.imp φ ((φ.shift 1 1).subst0 (.natSucc (.var 0)))))
          (.ball .omegaSet φ)))
  | ax_omega_pair {Γ} (a b : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem a .omegaSet) (.mem b .omegaSet))
        (.mem (.natPair a b) .omegaSet))
  | ax_omega_fst {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.mem (.natFst t) .omegaSet))
  | ax_omega_snd {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.mem (.natSnd t) .omegaSet))
  | ax_omega_primrec {Γ} (p : PrimrecTerm) (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.mem (.natPrimrec p t) .omegaSet))
  | ax_nat_fst_pair {Γ} (a b : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem a .omegaSet) (.mem b .omegaSet))
        (.eq (.natFst (.natPair a b)) a))
  | ax_nat_snd_pair {Γ} (a b : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem a .omegaSet) (.mem b .omegaSet))
        (.eq (.natSnd (.natPair a b)) b))
  | ax_nat_pair_eta {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.eq (.natPair (.natFst t) (.natSnd t)) t))
  | ax_nat_pair_numeral {Γ} (m n : ℕ) :
      CzfProves S Γ (.eq (.natPair (.numeral m) (.numeral n)) (.numeral (Nat.pair m n)))
  | ax_nat_pair_szudzik {Γ} (a b : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem a .omegaSet) (.mem b .omegaSet))
        (.eq (.natPair a b) (.natPrimrec szudzikPairPrimrec (.natPair a b))))
  | ax_delta0_sep {Γ} (a : SetTerm) (φ : SetForm) :
      φ.IsDelta0 = true →
      CzfProves S Γ (.ex (.all (.iff (.mem (.var 0) (.var 1))
        (.and (.mem (.var 0) (a.shift 2 0)) (φ.shift 1 1)))))
  | ax_strong_coll {Γ} (a : SetTerm) (ψ : SetForm) :
      CzfProves S Γ (.imp
        (.ball a (.ex ψ))
        (.ex (.and
          (.ball (a.shift 1 0) (.bex (.var 1) (ψ.shift 1 2)))
          (.ball (.var 0) (.bex (a.shift 2 0) ((ψ.shift 1 2).swapAt 0))))))
  | ax_subset_coll {Γ} (a b : SetTerm) :
      CzfProves S Γ (.ex
        (.and
          (.ball (.var 0) (isMvRelForm (.var 0) (a.shift 2 0) (b.shift 2 0)))
          (.all (.imp (isMvRelForm (.var 0) (a.shift 2 0) (b.shift 2 0))
            (.bex (.var 1) (subsetForm (.var 0) (.var 1)))))))
  | ax_set_ind {Γ} (φ : SetForm) :
      CzfProves S Γ (.imp (.all (.imp (.ball (.var 0) (φ.shift 1 1)) φ)) (.all φ))
  | ax_primrec_zero {Γ} (t : SetTerm) : CzfProves S Γ (.eq (.natPrimrec .zero t) .natZero)
  | ax_primrec_succ {Γ} (t : SetTerm) : CzfProves S Γ (.eq (.natPrimrec .succ t) (.natSucc t))
  | ax_primrec_id {Γ} (t : SetTerm) :
      CzfProves S Γ (.imp (.mem t .omegaSet) (.eq (.natPrimrec .id t) t))
  | ax_primrec_fst {Γ} (t : SetTerm) : CzfProves S Γ (.eq (.natPrimrec .fst t) (.natFst t))
  | ax_primrec_snd {Γ} (t : SetTerm) : CzfProves S Γ (.eq (.natPrimrec .snd t) (.natSnd t))
  | ax_primrec_pair {Γ} (f g : PrimrecTerm) (t : SetTerm) :
      CzfProves S Γ (.eq (.natPrimrec (.pair f g) t)
        (.natPair (.natPrimrec f t) (.natPrimrec g t)))
  | ax_primrec_comp {Γ} (f g : PrimrecTerm) (t : SetTerm) :
      CzfProves S Γ (.eq (.natPrimrec (.comp f g) t) (.natPrimrec f (.natPrimrec g t)))
  | ax_primrec_prec_zero {Γ} (g h : PrimrecTerm) (x : SetTerm) :
      CzfProves S Γ (.imp (.mem x .omegaSet)
        (.eq (.natPrimrec (.prec g h) (.natPair x .natZero)) (.natPrimrec g x)))
  | ax_primrec_prec_succ {Γ} (g h : PrimrecTerm) (x y : SetTerm) :
      CzfProves S Γ (.imp (.and (.mem x .omegaSet) (.mem y .omegaSet))
        (.eq (.natPrimrec (.prec g h) (.natPair x (.natSucc y)))
          (.natPrimrec h (.natPair x (.natPair y (.natPrimrec (.prec g h) (.natPair x y)))))))
  | ax_rea {Γ} : S.hasRea = true → CzfProves S Γ reaAxiomForm
  | ax_reaUnion {Γ} : S.hasReaUnion = true → CzfProves S Γ reaUnionAxiomForm
  | ax_winacc {Γ} : S.hasWinacc = true → CzfProves S Γ winaccAxiomForm
  | ax_rdc {Γ} (φ ψ : SetForm) (b₀ : SetTerm) :
      S.hasRdc = true →
      CzfProves S Γ (.imp
        (.and (.all (.imp φ (.ex (.and (φ.shift 1 1) ψ)))) (φ.subst0 b₀))
        (rdcSequenceForm φ ψ b₀))

private theorem CzfProves.translateWeaken {S₁ S₂ : CzfSystem}
    (hRea : S₁.hasRea = true → ∀ Δ, CzfProves S₂ Δ reaAxiomForm)
    (hReaU : S₁.hasReaUnion = true → ∀ Δ, CzfProves S₂ Δ reaUnionAxiomForm)
    (hWin : S₁.hasWinacc = true → ∀ Δ, CzfProves S₂ Δ winaccAxiomForm)
    (hRdc : S₁.hasRdc = true → S₂.hasRdc = true)
    {Γ Δ : List SetForm} (hsub : ∀ χ ∈ Γ, χ ∈ Δ) {φ : SetForm}
    (hd : CzfProves S₁ Γ φ) : CzfProves S₂ Δ φ := by
  induction hd generalizing Δ with
  | hyp hm => exact .hyp (hsub _ hm)
  | bot_elim _ ih => exact .bot_elim (ih hsub)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 hsub) (ih2 hsub)
  | and_elim_left _ ih => exact .and_elim_left (ih hsub)
  | and_elim_right _ ih => exact .and_elim_right (ih hsub)
  | or_inl _ ih => exact .or_inl (ih hsub)
  | or_inr _ ih => exact .or_inr (ih hsub)
  | or_elim _ _ _ ih0 ih1 ih2 =>
    have hcons : ∀ θ, ∀ χ ∈ θ :: _, χ ∈ θ :: Δ := fun _ ↦
      List.forall_mem_cons.2 ⟨List.mem_cons_self, fun _ h ↦ List.mem_cons_of_mem _ (hsub _ h)⟩
    exact .or_elim (ih0 hsub) (ih1 (hcons _)) (ih2 (hcons _))
  | imp_intro _ ih =>
    exact .imp_intro (ih (List.forall_mem_cons.2
      ⟨List.mem_cons_self, fun _ h ↦ List.mem_cons_of_mem _ (hsub _ h)⟩))
  | imp_elim _ _ ih1 ih2 => exact .imp_elim (ih1 hsub) (ih2 hsub)
  | all_intro _ ih =>
    refine .all_intro (ih fun _ h ↦ ?_)
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (hsub θ hθ)
  | all_elim t _ ih => exact .all_elim t (ih hsub)
  | ex_intro t _ ih => exact .ex_intro t (ih hsub)
  | ex_elim _ _ ih1 ih2 =>
    refine .ex_elim (ih1 hsub) (ih2 (List.forall_mem_cons.2 ⟨List.mem_cons_self, fun _ h ↦ ?_⟩))
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hsub θ hθ))
  | eq_subst φ _ _ ih1 ih2 => exact .eq_subst φ (ih1 hsub) (ih2 hsub)
  | ax_rea hr => exact hRea hr Δ
  | ax_reaUnion hu => exact hReaU hu Δ
  | ax_winacc hw => exact hWin hw Δ
  | ax_rdc φ ψ b₀ hrdc => exact .ax_rdc φ ψ b₀ (hRdc hrdc)
  | _ =>
    first
    | exact .ball_def | exact .bex_def | exact .eq_refl _ | exact .ax_ext | exact .ax_empty _
    | exact .ax_pairing _ _ | exact .ax_union _ | exact .ax_omega_zero | exact .ax_omega_succ _
    | exact .ax_nat_zero_ne_succ _ | exact .ax_nat_zero_eq_empty | exact .ax_nat_succ_mem _
    | exact .ax_nat_succ_inj _ _ | exact .ax_omega_ind _ | exact .ax_omega_pair _ _
    | exact .ax_omega_fst _ | exact .ax_omega_snd _ | exact .ax_omega_primrec _ _
    | exact .ax_nat_fst_pair _ _ | exact .ax_nat_snd_pair _ _ | exact .ax_nat_pair_eta _
    | exact .ax_nat_pair_numeral _ _ | exact .ax_nat_pair_szudzik _ _
    | exact .ax_delta0_sep _ _ ‹_› | exact .ax_strong_coll _ _ | exact .ax_subset_coll _ _
    | exact .ax_set_ind _ | exact .ax_primrec_zero _ | exact .ax_primrec_succ _
    | exact .ax_primrec_id _ | exact .ax_primrec_fst _ | exact .ax_primrec_snd _
    | exact .ax_primrec_pair _ _ _ | exact .ax_primrec_comp _ _ _
    | exact .ax_primrec_prec_zero _ _ _ | exact .ax_primrec_prec_succ _ _ _ _

private theorem CzfProves.weaken {S : CzfSystem} {Γ Δ : List SetForm} {φ : SetForm}
    (hsub : ∀ χ ∈ Γ, χ ∈ Δ) (hd : CzfProves S Γ φ) : CzfProves S Δ φ :=
  hd.translateWeaken (fun h _ ↦ .ax_rea h) (fun h _ ↦ .ax_reaUnion h)
    (fun h _ ↦ .ax_winacc h) id hsub

private theorem CzfProves.translateAxioms {S₁ S₂ : CzfSystem}
    (hRea : S₁.hasRea = true → CzfProves S₂ [] reaAxiomForm)
    (hReaU : S₁.hasReaUnion = true → CzfProves S₂ [] reaUnionAxiomForm)
    (hWin : S₁.hasWinacc = true → CzfProves S₂ [] winaccAxiomForm)
    (hRdc : S₁.hasRdc = true → S₂.hasRdc = true)
    {Γ : List SetForm} {φ : SetForm} (hd : CzfProves S₁ Γ φ) : CzfProves S₂ Γ φ :=
  hd.translateWeaken (fun h _ ↦ (hRea h).weaken (by simp))
    (fun h _ ↦ (hReaU h).weaken (by simp)) (fun h _ ↦ (hWin h).weaken (by simp))
    hRdc fun _ h ↦ h

/-- Flag monotonicity for `CzfProves`. -/
theorem CzfProves.mono {S₁ S₂ : CzfSystem} (hS : S₁ ≤ S₂) {Γ : List SetForm} {φ : SetForm}
    (hd : CzfProves S₁ Γ φ) : CzfProves S₂ Γ φ :=
  hd.translateAxioms (fun h ↦ .ax_rea (hS.1 h)) (fun h ↦ .ax_reaUnion (hS.2.1 h))
    (fun h ↦ .ax_winacc (hS.2.2.1 h)) hS.2.2.2

/-- Every `CzfSystem` packages into a `Pi01Theory` via `czfPi01Form`. -/
@[expose] def CzfSystem.toPi01Theory (S : CzfSystem) : Pi01Theory where
  provesPi01Set := {p | CzfProves S [] (czfPi01Form p)}
  provesPi01_zero := by
    have hiff := CzfProves.ball_def (S := S) (Γ := []) (dom := .omegaSet)
      (φ := .eq (.natPrimrec .zero (.var 0)) .natZero)
    exact .imp_elim (.and_elim_right hiff) (.all_intro (.imp_intro (.ax_primrec_zero (.var 0))))

/-- Syntactic equivalence between `S.toPi01Theory.ProvesBot` and derivability of `.bot`. -/
@[simp]
theorem CzfSystem.toPi01Theory_provesBot (S : CzfSystem) :
    S.toPi01Theory.ProvesBot ↔ CzfProves S [] .bot := by
  refine ⟨fun h1 ↦ ?_, fun hbot ↦ .bot_elim hbot⟩
  have hiff := CzfProves.ball_def (S := S) (Γ := []) (dom := .omegaSet)
    (φ := .eq (.natPrimrec .constOne (.var 0)) .natZero)
  have hall := CzfProves.imp_elim (CzfProves.and_elim_left hiff) h1
  have h0 := CzfProves.all_elim .natZero hall
  have h0' : CzfProves S []
      (.imp (.mem .natZero .omegaSet) (.eq (.natPrimrec .constOne .natZero) .natZero)) := h0
  have heq_const : CzfProves S []
      ((SetForm.eq (.var 0) .natZero).subst0 (.natPrimrec (.comp .succ .zero) .natZero)) :=
    .imp_elim h0' .ax_omega_zero
  have hcomp := CzfProves.ax_primrec_comp (S := S) (Γ := []) .succ .zero .natZero
  have heq1 : CzfProves S []
      ((SetForm.eq (.var 0) .natZero).subst0 (.natPrimrec .succ (.natPrimrec .zero .natZero))) :=
    CzfProves.eq_subst (.eq (.var 0) .natZero) hcomp heq_const
  have heq2 : CzfProves S [] (.eq (.natSucc (.natPrimrec .zero .natZero)) .natZero) :=
    CzfProves.eq_subst (.eq (.var 0) .natZero)
      (.ax_primrec_succ (.natPrimrec .zero .natZero)) heq1
  exact .imp_elim (.ax_nat_zero_ne_succ _) heq2

/-- Syntactic derivation of `reaAxiomForm` from `reaUnionAxiomForm` in `CzfProves`. -/
theorem czfProves_rea_of_reaUnion {S : CzfSystem} {Γ : List SetForm}
    (hu : CzfProves S [] reaUnionAxiomForm) : CzfProves S Γ reaAxiomForm := by
  refine CzfProves.weaken (fun _ h ↦ False.elim (List.not_mem_nil h)) (.all_intro ?_)
  have hex : CzfProves S []
      (.ex (.and (.mem (.var 1) (.var 0)) (isUnionRegularSetForm (.var 0)))) :=
    CzfProves.all_elim (.var 0) hu
  refine .ex_elim hex ?_
  let hyp0 : SetForm := .and (.mem (.var 1) (.var 0)) (isUnionRegularSetForm (.var 0))
  have hh : CzfProves S [hyp0] hyp0 := .hyp List.mem_cons_self
  exact CzfProves.ex_intro (φ := .and (.mem (.var 2) (.var 0)) (isRegularSetForm (.var 0)))
    (.var 0) (.and_intro (.and_elim_left hh) (.and_elim_left (.and_elim_right hh)))

/-- Syntactic derivation of `reaUnionAxiomForm` from `winaccAxiomForm` in `CzfProves`. -/
theorem czfProves_reaUnion_of_winacc {S : CzfSystem} {Γ : List SetForm}
    (hw : CzfProves S [] winaccAxiomForm) : CzfProves S Γ reaUnionAxiomForm := by
  refine CzfProves.weaken (fun _ h ↦ False.elim (List.not_mem_nil h)) (.all_intro ?_)
  have hex : CzfProves S []
      (.ex (.and (.mem (.var 1) (.var 0)) (isAlgWinaccForm (.var 0)))) :=
    CzfProves.all_elim (.var 0) hw
  refine .ex_elim hex ?_
  let hyp0 : SetForm := .and (.mem (.var 1) (.var 0)) (isAlgWinaccForm (.var 0))
  have hh : CzfProves S [hyp0] hyp0 := .hyp List.mem_cons_self
  have halg := CzfProves.and_elim_right hh
  have hunion := CzfProves.and_elim_left (.and_elim_right (.and_elim_right halg))
  exact CzfProves.ex_intro (φ := .and (.mem (.var 2) (.var 0)) (isUnionRegularSetForm (.var 0)))
    (.var 0) (.and_intro (.and_elim_left hh) (.and_intro (.and_elim_left halg) hunion))

/-- Syntactic $\Pi^0_1$ reducibility of $\mathsf{CZF} + \mathsf{REA}$ to
$\mathsf{CZF} + \mathsf{REA}_{\bigcup}$. -/
theorem czfRea_pi01Reducible_czfReaUnion :
    Pi01Reducible CzfSystem.czfRea.toPi01Theory CzfSystem.czfReaUnion.toPi01Theory :=
  fun _ hp ↦ CzfProves.translateAxioms (S₁ := .czfRea) (S₂ := .czfReaUnion)
    (fun _ ↦ czfProves_rea_of_reaUnion (.ax_reaUnion rfl))
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun h ↦ absurd h Bool.false_ne_true) hp

/-- Syntactic $\Pi^0_1$ reducibility of $\mathsf{CZF} + \mathsf{REA}_{\bigcup}$ to
$\mathsf{CZF} + \mathsf{wINACC}$. -/
theorem czfReaUnion_pi01Reducible_czfWinacc :
    Pi01Reducible CzfSystem.czfReaUnion.toPi01Theory CzfSystem.czfWinacc.toPi01Theory :=
  fun _ hp ↦ CzfProves.translateAxioms (S₁ := .czfReaUnion) (S₂ := .czfWinacc)
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun _ ↦ czfProves_reaUnion_of_winacc (.ax_winacc rfl))
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun h ↦ absurd h Bool.false_ne_true) hp

/-- Syntactic $\Pi^0_1$ reducibility of $\mathsf{CZF} + \mathsf{wINACC}$ to
$\mathsf{CZF} + \mathsf{wINACC} + \mathsf{RDC}$. -/
theorem czfWinacc_pi01Reducible_czfWinaccRdc :
    Pi01Reducible CzfSystem.czfWinacc.toPi01Theory CzfSystem.czfWinaccRdc.toPi01Theory :=
  fun _ hp ↦ CzfProves.mono (S₁ := .czfWinacc) (S₂ := .czfWinaccRdc)
    ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
     fun _ ↦ rfl, fun h ↦ absurd h Bool.false_ne_true⟩ hp

/-- Syntactic $\Pi^0_1$ reducibility of $\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC}$ to
$\mathsf{CZF} + \mathsf{wINACC} + \mathsf{RDC}$. -/
theorem czfReaUnionRdc_pi01Reducible_czfWinaccRdc :
    Pi01Reducible CzfSystem.czfReaUnionRdc.toPi01Theory CzfSystem.czfWinaccRdc.toPi01Theory :=
  fun _ hp ↦ CzfProves.translateAxioms (S₁ := .czfReaUnionRdc) (S₂ := .czfWinaccRdc)
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun _ ↦ czfProves_reaUnion_of_winacc (.ax_winacc rfl))
    (fun h ↦ absurd h Bool.false_ne_true)
    (fun _ ↦ rfl) hp

/-! #### Classical $\mathsf{ZFC}$ Soundness of
$\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC}$ -/

private noncomputable def natToZF (n : ℕ) : ZFSet.{0} :=
  (n : Ordinal.{0}).toZFSet

private noncomputable def zfToNat (z : ZFSet.{0}) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, natToZF n = z then Classical.choose h else 0

private theorem natToZF_injective : Function.Injective natToZF :=
  fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)

private noncomputable def natOmegaZF : ZFSet.{0} :=
  ZFSet.range natToZF

private theorem natToZF_mem_omega (n : ℕ) : natToZF n ∈ natOmegaZF :=
  ZFSet.mem_range.2 ⟨n, rfl⟩

private theorem zfToNat_natToZF (n : ℕ) : zfToNat (natToZF n) = n := by
  classical
  have hex : ∃ m : ℕ, natToZF m = natToZF n := ⟨n, rfl⟩
  simp only [zfToNat, hex, ↓reduceDIte]
  exact natToZF_injective (Classical.choose_spec hex)

private theorem natToZF_zfToNat {z : ZFSet.{0}} (hz : z ∈ natOmegaZF) :
    natToZF (zfToNat z) = z := by
  classical
  obtain ⟨n, hn⟩ := ZFSet.mem_range.1 hz
  have hex : ∃ m : ℕ, natToZF m = z := ⟨n, hn⟩
  simp only [zfToNat, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private def consEnv {α : Type*} (v : α) (env : ℕ → α) : ℕ → α
  | 0 => v
  | i + 1 => env i

private def prependEnv {α : Type*} : List α → (ℕ → α) → (ℕ → α)
  | [], env => env
  | v :: vs, env => consEnv v (prependEnv vs env)

private def swapEnvAt {α : Type*} (c : ℕ) (env : ℕ → α) (i : ℕ) : α :=
  if i = c then env (c + 1)
  else if i = c + 1 then env c
  else env i

private noncomputable def evalSetTermZF (env : ℕ → ZFSet.{0}) : SetTerm → ZFSet.{0}
  | .var i => env i
  | .emptySet => ∅
  | .omegaSet => natOmegaZF
  | .natZero => natToZF 0
  | .natSucc t => natToZF (zfToNat (evalSetTermZF env t) + 1)
  | .natPair a b =>
    natToZF (Nat.pair (zfToNat (evalSetTermZF env a)) (zfToNat (evalSetTermZF env b)))
  | .natFst t => natToZF (zfToNat (evalSetTermZF env t)).unpair.1
  | .natSnd t => natToZF (zfToNat (evalSetTermZF env t)).unpair.2
  | .natPrimrec p t => natToZF (p.eval (zfToNat (evalSetTermZF env t)))

private def HoldsSetFormZF (env : ℕ → ZFSet.{0}) : SetForm → Prop
  | .bot => False
  | .eq t₁ t₂ => evalSetTermZF env t₁ = evalSetTermZF env t₂
  | .mem t₁ t₂ => evalSetTermZF env t₁ ∈ evalSetTermZF env t₂
  | .and φ ψ => HoldsSetFormZF env φ ∧ HoldsSetFormZF env ψ
  | .or φ ψ => HoldsSetFormZF env φ ∨ HoldsSetFormZF env ψ
  | .imp φ ψ => HoldsSetFormZF env φ → HoldsSetFormZF env ψ
  | .ball dom body => ∀ x ∈ evalSetTermZF env dom, HoldsSetFormZF (consEnv x env) body
  | .bex dom body => ∃ x ∈ evalSetTermZF env dom, HoldsSetFormZF (consEnv x env) body
  | .all body => ∀ x : ZFSet.{0}, HoldsSetFormZF (consEnv x env) body
  | .ex body => ∃ x : ZFSet.{0}, HoldsSetFormZF (consEnv x env) body

private theorem prependEnv_add {α : Type*} (ws : List α) (env : ℕ → α) (i : ℕ) :
    prependEnv ws env (i + ws.length) = env i := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem prependEnv_lt {α : Type*} :
    ∀ (ws : List α) (env₁ env₂ : ℕ → α) {i : ℕ}, i < ws.length →
      prependEnv ws env₁ i = prependEnv ws env₂ i
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ws, env₁, env₂, _ + 1, hi =>
    prependEnv_lt ws env₁ env₂ (Nat.lt_of_succ_lt_succ hi)

private theorem evalSetTermZF_shift :
    ∀ (t : SetTerm) (ws : List ZFSet.{0}) (v : ZFSet.{0}) (env : ℕ → ZFSet.{0}),
      evalSetTermZF (prependEnv ws (consEnv v env)) (t.shift 1 ws.length) =
        evalSetTermZF (prependEnv ws env) t
  | .var i, ws, _, env => by
    dsimp only [SetTerm.shift]
    split_ifs with hlt
    · dsimp only [evalSetTermZF]; exact prependEnv_lt ws _ _ hlt
    · dsimp only [evalSetTermZF]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      have h1 : ws.length + k + 1 = (k + 1) + ws.length := by omega
      have h2 : ws.length + k = k + ws.length := by omega
      rw [h1, h2, prependEnv_add, prependEnv_add]; rfl
  | .emptySet, _, _, _ | .omegaSet, _, _, _ | .natZero, _, _, _ => rfl
  | .natSucc t, ws, v, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift t]
  | .natPair a b, ws, v, env => by
    simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift a, evalSetTermZF_shift b]
  | .natFst t, ws, v, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift t]
  | .natSnd t, ws, v, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift t]
  | .natPrimrec p t, ws, v, env => by
    simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift t]

private theorem evalSetTermZF_shift_len :
    ∀ (t : SetTerm) (ws : List ZFSet.{0}) (env : ℕ → ZFSet.{0}),
      evalSetTermZF (prependEnv ws env) (t.shift ws.length 0) = evalSetTermZF env t
  | .var i, ws, env => by
    dsimp only [SetTerm.shift]
    have h0 : ¬ i < 0 := Nat.not_lt_zero i
    simp only [h0, ↓reduceIte, evalSetTermZF, prependEnv_add]
  | .emptySet, _, _ | .omegaSet, _, _ | .natZero, _, _ => rfl
  | .natSucc t, ws, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift_len t]
  | .natPair a b, ws, env => by
    simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift_len a, evalSetTermZF_shift_len b]
  | .natFst t, ws, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift_len t]
  | .natSnd t, ws, env => by simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift_len t]
  | .natPrimrec p t, ws, env => by
    simp [SetTerm.shift, evalSetTermZF, evalSetTermZF_shift_len t]

private theorem holdsSetFormZF_shift :
    ∀ (φ : SetForm) (ws : List ZFSet.{0}) (v : ZFSet.{0}) (env : ℕ → ZFSet.{0}),
      HoldsSetFormZF (prependEnv ws (consEnv v env)) (φ.shift 1 ws.length) ↔
        HoldsSetFormZF (prependEnv ws env) φ
  | .bot, _, _, _ => Iff.rfl
  | .eq t₁ t₂, ws, v, env => by simp [SetForm.shift, HoldsSetFormZF, evalSetTermZF_shift]
  | .mem t₁ t₂, ws, v, env => by simp [SetForm.shift, HoldsSetFormZF, evalSetTermZF_shift]
  | .and φ ψ, ws, v, env =>
    and_congr (holdsSetFormZF_shift φ ws v env) (holdsSetFormZF_shift ψ ws v env)
  | .or φ ψ, ws, v, env =>
    or_congr (holdsSetFormZF_shift φ ws v env) (holdsSetFormZF_shift ψ ws v env)
  | .imp φ ψ, ws, v, env =>
    imp_congr (holdsSetFormZF_shift φ ws v env) (holdsSetFormZF_shift ψ ws v env)
  | .ball dom body, ws, v, env => by
    dsimp only [SetForm.shift, HoldsSetFormZF]
    rw [evalSetTermZF_shift dom ws v env]
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ holdsSetFormZF_shift body (x :: ws) v env
  | .bex dom body, ws, v, env => by
    dsimp only [SetForm.shift, HoldsSetFormZF]
    rw [evalSetTermZF_shift dom ws v env]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ holdsSetFormZF_shift body (x :: ws) v env
  | .all body, ws, v, env => forall_congr' fun x ↦ holdsSetFormZF_shift body (x :: ws) v env
  | .ex body, ws, v, env => exists_congr fun x ↦ holdsSetFormZF_shift body (x :: ws) v env

private theorem evalSetTermZF_substAt :
    ∀ (t : SetTerm) (ws : List ZFSet.{0}) (s : SetTerm) (env : ℕ → ZFSet.{0}),
      evalSetTermZF (prependEnv ws env) (t.substAt ws.length s) =
        evalSetTermZF (prependEnv ws (consEnv (evalSetTermZF env s) env)) t
  | .var i, ws, s, env => by
    dsimp only [SetTerm.substAt]
    split_ifs with hlt heq
    · dsimp only [evalSetTermZF]; exact prependEnv_lt ws _ _ hlt
    · subst heq
      rw [evalSetTermZF_shift_len s ws env]
      dsimp only [evalSetTermZF]
      have h0 : ws.length = 0 + ws.length := by omega
      rw [h0, prependEnv_add]; rfl
    · dsimp only [evalSetTermZF]
      have hgt : ws.length < i := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
      have h1 : ws.length + 1 + k - 1 = k + ws.length := by omega
      have h2 : ws.length + 1 + k = (k + 1) + ws.length := by omega
      rw [h1, h2, prependEnv_add, prependEnv_add]; rfl
  | .emptySet, _, _, _ | .omegaSet, _, _, _ | .natZero, _, _, _ => rfl
  | .natSucc t, ws, s, env => by simp [SetTerm.substAt, evalSetTermZF, evalSetTermZF_substAt t]
  | .natPair a b, ws, s, env => by
    simp [SetTerm.substAt, evalSetTermZF, evalSetTermZF_substAt a, evalSetTermZF_substAt b]
  | .natFst t, ws, s, env => by simp [SetTerm.substAt, evalSetTermZF, evalSetTermZF_substAt t]
  | .natSnd t, ws, s, env => by simp [SetTerm.substAt, evalSetTermZF, evalSetTermZF_substAt t]
  | .natPrimrec p t, ws, s, env => by
    simp [SetTerm.substAt, evalSetTermZF, evalSetTermZF_substAt t]

private theorem holdsSetFormZF_substAt :
    ∀ (φ : SetForm) (ws : List ZFSet.{0}) (s : SetTerm) (env : ℕ → ZFSet.{0}),
      HoldsSetFormZF (prependEnv ws env) (φ.substAt ws.length s) ↔
        HoldsSetFormZF (prependEnv ws (consEnv (evalSetTermZF env s) env)) φ
  | .bot, _, _, _ => Iff.rfl
  | .eq t₁ t₂, ws, s, env => by simp [SetForm.substAt, HoldsSetFormZF, evalSetTermZF_substAt]
  | .mem t₁ t₂, ws, s, env => by simp [SetForm.substAt, HoldsSetFormZF, evalSetTermZF_substAt]
  | .and φ ψ, ws, s, env =>
    and_congr (holdsSetFormZF_substAt φ ws s env) (holdsSetFormZF_substAt ψ ws s env)
  | .or φ ψ, ws, s, env =>
    or_congr (holdsSetFormZF_substAt φ ws s env) (holdsSetFormZF_substAt ψ ws s env)
  | .imp φ ψ, ws, s, env =>
    imp_congr (holdsSetFormZF_substAt φ ws s env) (holdsSetFormZF_substAt ψ ws s env)
  | .ball dom body, ws, s, env => by
    dsimp only [SetForm.substAt, HoldsSetFormZF]
    rw [evalSetTermZF_substAt dom ws s env]
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ holdsSetFormZF_substAt body (x :: ws) s env
  | .bex dom body, ws, s, env => by
    dsimp only [SetForm.substAt, HoldsSetFormZF]
    rw [evalSetTermZF_substAt dom ws s env]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ holdsSetFormZF_substAt body (x :: ws) s env
  | .all body, ws, s, env => forall_congr' fun x ↦ holdsSetFormZF_substAt body (x :: ws) s env
  | .ex body, ws, s, env => exists_congr fun x ↦ holdsSetFormZF_substAt body (x :: ws) s env

private theorem evalSetTermZF_swapAt :
    ∀ (t : SetTerm) (c : ℕ) (env : ℕ → ZFSet.{0}),
      evalSetTermZF env (t.swapAt c) = evalSetTermZF (swapEnvAt c env) t
  | .var i, c, env => by dsimp only [SetTerm.swapAt, evalSetTermZF, swapEnvAt]; split_ifs <;> rfl
  | .emptySet, _, _ | .omegaSet, _, _ | .natZero, _, _ => rfl
  | .natSucc t, c, env => by simp [SetTerm.swapAt, evalSetTermZF, evalSetTermZF_swapAt t]
  | .natPair a b, c, env => by
    simp [SetTerm.swapAt, evalSetTermZF, evalSetTermZF_swapAt a, evalSetTermZF_swapAt b]
  | .natFst t, c, env => by simp [SetTerm.swapAt, evalSetTermZF, evalSetTermZF_swapAt t]
  | .natSnd t, c, env => by simp [SetTerm.swapAt, evalSetTermZF, evalSetTermZF_swapAt t]
  | .natPrimrec p t, c, env => by simp [SetTerm.swapAt, evalSetTermZF, evalSetTermZF_swapAt t]

private theorem evalSetTermZF_shift1 (t : SetTerm) (w : ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    evalSetTermZF (consEnv w env) (t.shift 1 0) = evalSetTermZF env t :=
  evalSetTermZF_shift t [] w env

private theorem evalSetTermZF_shift2 (t : SetTerm) (w₁ w₂ : ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    evalSetTermZF (consEnv w₁ (consEnv w₂ env)) (t.shift 2 0) = evalSetTermZF env t :=
  evalSetTermZF_shift_len t [w₁, w₂] env

private theorem consEnv_swapEnvAt {α : Type*} (x : α) (c : ℕ) (env : ℕ → α) :
    consEnv x (swapEnvAt c env) = swapEnvAt (c + 1) (consEnv x env) := by
  funext i
  cases i with
  | zero => simp [consEnv, swapEnvAt]
  | succ _ =>
    dsimp only [consEnv, swapEnvAt]
    split_ifs
    all_goals try omega
    all_goals rfl

private theorem holdsSetFormZF_swapAt :
    ∀ (φ : SetForm) (c : ℕ) (env : ℕ → ZFSet.{0}),
      HoldsSetFormZF env (φ.swapAt c) ↔ HoldsSetFormZF (swapEnvAt c env) φ
  | .bot, _, _ => Iff.rfl
  | .eq t₁ t₂, c, env => by simp [SetForm.swapAt, HoldsSetFormZF, evalSetTermZF_swapAt]
  | .mem t₁ t₂, c, env => by simp [SetForm.swapAt, HoldsSetFormZF, evalSetTermZF_swapAt]
  | .and φ ψ, c, env =>
    and_congr (holdsSetFormZF_swapAt φ c env) (holdsSetFormZF_swapAt ψ c env)
  | .or φ ψ, c, env =>
    or_congr (holdsSetFormZF_swapAt φ c env) (holdsSetFormZF_swapAt ψ c env)
  | .imp φ ψ, c, env =>
    imp_congr (holdsSetFormZF_swapAt φ c env) (holdsSetFormZF_swapAt ψ c env)
  | .ball dom body, c, env => by
    dsimp only [SetForm.swapAt, HoldsSetFormZF]
    rw [evalSetTermZF_swapAt]
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ by
      rw [holdsSetFormZF_swapAt body (c + 1), consEnv_swapEnvAt]
  | .bex dom body, c, env => by
    dsimp only [SetForm.swapAt, HoldsSetFormZF]
    rw [evalSetTermZF_swapAt]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
      rw [holdsSetFormZF_swapAt body (c + 1), consEnv_swapEnvAt]
  | .all body, c, env =>
    forall_congr' fun x ↦ by rw [holdsSetFormZF_swapAt body (c + 1), consEnv_swapEnvAt]
  | .ex body, c, env =>
    exists_congr fun x ↦ by rw [holdsSetFormZF_swapAt body (c + 1), consEnv_swapEnvAt]

private theorem holds_isOrderedPairForm_iff (env : ℕ → ZFSet.{0}) (p x y : SetTerm) :
    HoldsSetFormZF env (isOrderedPairForm p x y) ↔
      evalSetTermZF env p = ZFSet.pair (evalSetTermZF env x) (evalSetTermZF env y) := by
  let vx := evalSetTermZF env x
  let vy := evalSetTermZF env y
  have hx2 : ∀ u w, evalSetTermZF (consEnv w (consEnv u env)) (x.shift 2 0) = vx :=
    fun u w ↦ evalSetTermZF_shift2 x w u env
  have hy2 : ∀ u w, evalSetTermZF (consEnv w (consEnv u env)) (y.shift 2 0) = vy :=
    fun u w ↦ evalSetTermZF_shift2 y w u env
  dsimp only [isOrderedPairForm, HoldsSetFormZF, SetForm.iff]
  simp only [evalSetTermZF, consEnv, hx2, hy2]
  constructor
  · rintro ⟨⟨s1, hs1p, hs1⟩, ⟨s2, hs2p, hs2⟩, hcov⟩
    have hs1_eq : s1 = {vx} := by
      ext z; exact ⟨fun hz ↦ ZFSet.mem_singleton.2 ((hs1 z).1 hz),
        fun hz ↦ (hs1 z).2 (ZFSet.mem_singleton.1 hz)⟩
    have hs2_eq : s2 = {vx, vy} := by
      ext z; exact ⟨fun hz ↦ ZFSet.mem_insert_iff.2 (((hs2 z).1 hz).imp id ZFSet.mem_singleton.2),
        fun hz ↦ (hs2 z).2 ((ZFSet.mem_insert_iff.1 hz).imp id ZFSet.mem_singleton.1)⟩
    ext u
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rcases hcov u hu with h1 | h2
      · left; ext z; exact ⟨fun hz ↦ ZFSet.mem_singleton.2 ((h1 z).1 hz),
          fun hz ↦ (h1 z).2 (ZFSet.mem_singleton.1 hz)⟩
      · right; ext z; exact ⟨fun hz ↦ ZFSet.mem_insert_iff.2
          (((h2 z).1 hz).imp id ZFSet.mem_singleton.2),
          fun hz ↦ (h2 z).2 ((ZFSet.mem_insert_iff.1 hz).imp id ZFSet.mem_singleton.1)⟩
    · rcases hu with rfl | rfl
      · exact hs1_eq ▸ hs1p
      · exact hs2_eq ▸ hs2p
  · intro heq
    change evalSetTermZF env p = ZFSet.pair vx vy at heq
    rw [heq]
    refine ⟨⟨{vx}, by simp [ZFSet.pair], fun z ↦ by simp⟩,
      ⟨{vx, vy}, by simp [ZFSet.pair], fun z ↦ by simp⟩, fun u hu ↦ ?_⟩
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inl fun z ↦ by simp
    · exact Or.inr fun z ↦ by simp

private theorem holds_reaUnionAxiomForm (env : ℕ → ZFSet.{0}) :
    HoldsSetFormZF env reaUnionAxiomForm := by
  classical
  dsimp only [reaUnionAxiomForm, HoldsSetFormZF]
  intro x
  let κ : Cardinal.{0} :=
    Order.succ (max Cardinal.aleph0 ({x} : ZFSet.{0}).transitiveClosure.card)
  have hκ_inf : Cardinal.aleph0 ≤ κ := (le_max_left _ _).trans (Order.le_succ _)
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  let A : ZFSet.{0} := ZFSet.hereditarilyLt κ
  have hxA : x ∈ A := by
    rw [ZFSet.mem_hereditarilyLt_iff]
    have hsub : x.transitiveClosure ⊆ ({x} : ZFSet.{0}).transitiveClosure := by
      rw [ZFSet.transitiveClosure_singleton]
      exact fun z hz ↦ ZFSet.mem_insert_of_mem x hz
    exact (ZFSet.card_mono hsub).trans_lt ((le_max_right _ _).trans_lt (Order.lt_succ _))
  refine ⟨A, hxA,
    ⟨?_, ⟨∅, ZFSet.empty_mem_hereditarilyLt hκ_inf, id⟩,
    fun a haA R _ htot ↦ ?_⟩, fun a haA ↦ ?_⟩
  · intro u huA z hzu
    exact (ZFSet.isTransitive_hereditarilyLt κ) u huA hzu
  · have htot' : ∀ u ∈ a, ∃ y ∈ A, ZFSet.pair u y ∈ R := by
      intro u hua
      obtain ⟨y, hyA, p, hpR, hp_eq⟩ := htot u hua
      rw [holds_isOrderedPairForm_iff] at hp_eq
      dsimp only [evalSetTermZF, consEnv] at hp_eq
      exact ⟨y, hyA, hp_eq ▸ hpR⟩
    let g : ZFSet.{0} → ZFSet.{0} := fun u ↦
      if hu : u ∈ a then Classical.choose (htot' u hu) else ∅
    have hg_eq : ∀ {u : ZFSet.{0}} (hu : u ∈ a), g u = Classical.choose (htot' u hu) := by
      intro u hu; dsimp only [g]; simp only [hu, ↓reduceDIte]
    have hg_mem : ∀ u ∈ a, {g u} ∈ A := by
      intro u hu
      have hyA : g u ∈ A := hg_eq hu ▸ (Classical.choose_spec (htot' u hu)).1
      exact ZFSet.singleton_mem_hereditarilyLt hκ_inf hyA
    let c : ZFSet.{0} := ZFSet.iUnion fun u : a ↦ ({g u.1} : ZFSet.{0})
    have hcA : c ∈ A := hκ_reg.iUnion_mem_hereditarilyLt haA (fun u ↦ {g u}) hg_mem
    refine ⟨c, hcA, fun u hua ↦ ?_, fun y hyc ↦ ?_⟩
    · have hua' : u ∈ a := hua
      have hgu_c : g u ∈ c := by
        change g u ∈ ZFSet.iUnion fun i : a ↦ ({g i.1} : ZFSet.{0})
        exact ZFSet.mem_iUnion.2 ⟨⟨u, hua'⟩, ZFSet.mem_singleton.2 rfl⟩
      have hpR : ZFSet.pair u (g u) ∈ R :=
        hg_eq hua' ▸ (Classical.choose_spec (htot' u hua')).2
      refine ⟨g u, hgu_c, ZFSet.pair u (g u), hpR, ?_⟩
      rw [holds_isOrderedPairForm_iff]; rfl
    · have hyc' : y ∈ ZFSet.iUnion (fun i : a ↦ ({g i.1} : ZFSet.{0})) := hyc
      obtain ⟨⟨u, hua⟩, hy_sing⟩ := ZFSet.mem_iUnion.1 hyc'
      rw [ZFSet.mem_singleton] at hy_sing
      subst hy_sing
      have hpR : ZFSet.pair u (g u) ∈ R :=
        hg_eq hua ▸ (Classical.choose_spec (htot' u hua)).2
      refine ⟨u, hua, ZFSet.pair u (g u), hpR, ?_⟩
      rw [holds_isOrderedPairForm_iff]; rfl
  · refine ⟨ZFSet.sUnion a, ZFSet.sUnion_mem_hereditarilyLt haA, fun z ↦ ?_⟩
    simp only [SetForm.iff, HoldsSetFormZF, evalSetTermZF, consEnv, ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hya, hzy⟩ ↦ ⟨y, hya, hzy⟩, fun ⟨y, hya, hzy⟩ ↦ ⟨y, hya, hzy⟩⟩

private theorem holds_czfProves {S : CzfSystem} (hnowin : S.hasWinacc = false)
    {Γ : List SetForm} {φ : SetForm} (hd : CzfProves S Γ φ) (env : ℕ → ZFSet.{0})
    (hΓ : ∀ χ ∈ Γ, HoldsSetFormZF env χ) : HoldsSetFormZF env φ := by
  classical
  induction hd generalizing env with
  | hyp hm => exact hΓ _ hm
  | bot_elim _ ih => exact False.elim (ih env hΓ)
  | and_intro _ _ ih1 ih2 => exact ⟨ih1 env hΓ, ih2 env hΓ⟩
  | and_elim_left _ ih => exact (ih env hΓ).1
  | and_elim_right _ ih => exact (ih env hΓ).2
  | or_inl _ ih => exact Or.inl (ih env hΓ)
  | or_inr _ ih => exact Or.inr (ih env hΓ)
  | or_elim _ _ _ ih0 ih1 ih2 =>
    rcases ih0 env hΓ with h | h
    · exact ih1 env (List.forall_mem_cons.2 ⟨h, hΓ⟩)
    · exact ih2 env (List.forall_mem_cons.2 ⟨h, hΓ⟩)
  | imp_intro _ ih => exact fun h ↦ ih env (List.forall_mem_cons.2 ⟨h, hΓ⟩)
  | imp_elim _ _ ih1 ih2 => exact (ih1 env hΓ) (ih2 env hΓ)
  | all_intro _ ih =>
    intro x
    refine ih (consEnv x env) fun _ h ↦ ?_
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsSetFormZF_shift θ [] x env).2 (hΓ θ hθ)
  | all_elim t _ ih =>
    exact (holdsSetFormZF_substAt _ [] t env).2 (ih env hΓ (evalSetTermZF env t))
  | ex_intro t _ ih =>
    exact ⟨evalSetTermZF env t, (holdsSetFormZF_substAt _ [] t env).1 (ih env hΓ)⟩
  | ex_elim _ _ ih1 ih2 =>
    obtain ⟨x, hx⟩ := ih1 env hΓ
    refine (holdsSetFormZF_shift _ [] x env).1 (ih2 (consEnv x env) ?_)
    refine List.forall_mem_cons.2 ⟨hx, fun _ h ↦ ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsSetFormZF_shift θ [] x env).2 (hΓ θ hθ)
  | @ball_def _ dom _ =>
    dsimp only [SetForm.iff, HoldsSetFormZF]
    refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
    · rwa [evalSetTermZF_shift1 dom x env] at hx
    · rwa [evalSetTermZF_shift1 dom x env]
  | @bex_def _ dom _ =>
    dsimp only [SetForm.iff, HoldsSetFormZF]
    refine ⟨fun ⟨x, hx, hb⟩ ↦ ⟨x, ?_, hb⟩, fun ⟨x, hx, hb⟩ ↦ ⟨x, ?_, hb⟩⟩
    · rwa [evalSetTermZF_shift1 dom x env]
    · rwa [evalSetTermZF_shift1 dom x env] at hx
  | eq_refl _ => rfl
  | eq_subst φ _ _ ih1 ih2 =>
    have heq := ih1 env hΓ
    have h1 := (holdsSetFormZF_substAt φ [] _ env).1 (ih2 env hΓ)
    rw [heq] at h1
    exact (holdsSetFormZF_substAt φ [] _ env).2 h1
  | ax_ext => intro x y hiff; ext z; exact ⟨(hiff z).1, (hiff z).2⟩
  | ax_empty _ => exact ZFSet.notMem_empty _
  | ax_pairing a b =>
    let va := evalSetTermZF env a
    let vb := evalSetTermZF env b
    refine ⟨{va, vb}, fun z ↦ ?_⟩
    have ha := evalSetTermZF_shift2 a z {va, vb} env
    have hb := evalSetTermZF_shift2 b z {va, vb} env
    simp only [SetForm.iff, HoldsSetFormZF, evalSetTermZF, consEnv, ha, hb,
      ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨id, id⟩
  | ax_union a =>
    let va := evalSetTermZF env a
    refine ⟨ZFSet.sUnion va, fun z ↦ ?_⟩
    have ha := evalSetTermZF_shift2 a z (ZFSet.sUnion va) env
    simp only [SetForm.iff, HoldsSetFormZF, evalSetTermZF, consEnv, ha, ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨y, hy, hz⟩⟩
  | ax_omega_zero => exact natToZF_mem_omega 0
  | ax_omega_succ _ | ax_omega_pair _ _ | ax_omega_fst _ | ax_omega_snd _
  | ax_omega_primrec _ _ => intro _; exact natToZF_mem_omega _
  | ax_nat_zero_ne_succ _ => intro heq; exact Nat.succ_ne_zero _ (natToZF_injective heq)
  | ax_nat_zero_eq_empty => exact Ordinal.toZFSet_zero
  | ax_nat_succ_mem t =>
    intro ht x
    have hshift := evalSetTermZF_shift1 t x env
    dsimp only [SetForm.iff, HoldsSetFormZF, evalSetTermZF, consEnv]
    rw [hshift]
    let n := zfToNat (evalSetTermZF env t)
    have hnt : natToZF n = evalSetTermZF env t := natToZF_zfToNat ht
    rw [← hnt, zfToNat_natToZF]
    change (x ∈ natToZF (n + 1) → x ∈ natToZF n ∨ x = natToZF n) ∧
      (x ∈ natToZF n ∨ x = natToZF n → x ∈ natToZF (n + 1))
    simp only [natToZF, Ordinal.mem_toZFSet_iff, Nat.cast_succ]
    have hiff : ∀ a : Ordinal.{0}, a < (n : Ordinal.{0}) + 1 ↔ a < (n : Ordinal.{0}) ∨ a = n :=
      fun a ↦ by rw [← Order.succ_eq_add_one, Order.lt_succ_iff_eq_or_lt, or_comm]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ((hiff a).1 ha).imp (fun hlt ↦ ⟨a, hlt, rfl⟩) (by rintro rfl; rfl)
    · rintro (⟨a, ha, rfl⟩ | rfl)
      · exact ⟨a, (hiff a).2 (Or.inl ha), rfl⟩
      · exact ⟨n, (hiff n).2 (Or.inr rfl), rfl⟩
  | ax_nat_succ_inj _ _ =>
    rintro ⟨h1, h2⟩ heq
    dsimp only [HoldsSetFormZF]
    rw [← natToZF_zfToNat h1, ← natToZF_zfToNat h2, Nat.succ.inj (natToZF_injective heq)]
  | ax_omega_ind φ =>
    intro h0 hstep
    have hnat : ∀ n : ℕ, HoldsSetFormZF (consEnv (natToZF n) env) φ := by
      intro n
      induction n with
      | zero => exact (holdsSetFormZF_substAt φ [] .natZero env).1 h0
      | succ k ih =>
        have hs := (holdsSetFormZF_substAt (φ.shift 1 1) [] (.natSucc (.var 0))
          (consEnv (natToZF k) env)).1 (hstep (natToZF k) (natToZF_mem_omega k) ih)
        dsimp only [evalSetTermZF, consEnv] at hs
        rw [zfToNat_natToZF] at hs
        exact (holdsSetFormZF_shift φ [natToZF (k + 1)] (natToZF k) env).1 hs
    intro x hx
    rw [← natToZF_zfToNat hx]
    exact hnat (zfToNat x)
  | ax_nat_fst_pair _ _ =>
    rintro ⟨ha, _⟩; dsimp only [HoldsSetFormZF, evalSetTermZF]
    rw [zfToNat_natToZF, Nat.unpair_pair, natToZF_zfToNat ha]
  | ax_nat_snd_pair _ _ =>
    rintro ⟨_, hb⟩; dsimp only [HoldsSetFormZF, evalSetTermZF]
    rw [zfToNat_natToZF, Nat.unpair_pair, natToZF_zfToNat hb]
  | ax_nat_pair_eta _ =>
    intro ht; dsimp only [HoldsSetFormZF, evalSetTermZF]
    rw [zfToNat_natToZF, zfToNat_natToZF, Nat.pair_unpair, natToZF_zfToNat ht]
  | ax_nat_pair_numeral m n =>
    have hnum : ∀ k, evalSetTermZF env (.numeral k) = natToZF k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ j ih =>
        dsimp only [SetTerm.numeral, evalSetTermZF]
        rw [ih, zfToNat_natToZF]
    dsimp only [HoldsSetFormZF, evalSetTermZF]
    rw [hnum m, hnum n, hnum (Nat.pair m n), zfToNat_natToZF, zfToNat_natToZF]
  | ax_nat_pair_szudzik _ _ =>
    intro _; dsimp only [HoldsSetFormZF, evalSetTermZF]
    rw [zfToNat_natToZF, eval_szudzikPairPrimrec]
  | ax_delta0_sep a φ _ =>
    let va := evalSetTermZF env a
    let s := va.sep (fun z ↦ HoldsSetFormZF (consEnv z env) φ)
    refine ⟨s, fun z ↦ ?_⟩
    have ha := evalSetTermZF_shift2 a z s env
    have hφ : HoldsSetFormZF (consEnv z (consEnv s env)) (φ.shift 1 1) ↔
        HoldsSetFormZF (consEnv z env) φ :=
      holdsSetFormZF_shift φ [z] s env
    simp only [SetForm.iff, HoldsSetFormZF, evalSetTermZF, consEnv, ha, hφ, s, ZFSet.mem_sep]
    exact ⟨id, id⟩
  | ax_strong_coll a ψ =>
    intro htot
    let va := evalSetTermZF env a
    let g : ZFSet.{0} → ZFSet.{0} := fun x ↦
      if hx : x ∈ va then Classical.choose (htot x hx) else ∅
    have hg_eq : ∀ {x : ZFSet.{0}} (hx : x ∈ va), g x = Classical.choose (htot x hx) := by
      intro x hx; dsimp only [g]; simp only [hx, ↓reduceDIte]
    let b : ZFSet.{0} := ZFSet.range fun x : va ↦ g x.1
    refine ⟨b, ?_, ?_⟩
    · dsimp only [HoldsSetFormZF]
      rw [evalSetTermZF_shift1 a b env]
      intro x hx
      have hgb : g x ∈ b := ZFSet.mem_range.2 ⟨⟨x, hx⟩, rfl⟩
      have hgx : HoldsSetFormZF (consEnv (g x) (consEnv x env)) ψ :=
        hg_eq hx ▸ Classical.choose_spec (htot x hx)
      exact ⟨g x, hgb, (holdsSetFormZF_shift ψ [g x, x] b env).2 hgx⟩
    · intro y hyb
      obtain ⟨⟨x, hx⟩, rfl⟩ := ZFSet.mem_range.1 hyb
      have ha2 := evalSetTermZF_shift2 a (g x) b env
      dsimp only [HoldsSetFormZF]; rw [ha2]
      refine ⟨x, hx, ?_⟩
      rw [holdsSetFormZF_swapAt]
      have hswap : swapEnvAt 0 (consEnv x (consEnv (g x) (consEnv b env))) =
          consEnv (g x) (consEnv x (consEnv b env)) := by
        funext i; cases i with
        | zero => rfl
        | succ j => cases j <;> rfl
      rw [hswap]
      have hgx : HoldsSetFormZF (consEnv (g x) (consEnv x env)) ψ :=
        hg_eq hx ▸ Classical.choose_spec (htot x hx)
      exact (holdsSetFormZF_shift ψ [g x, x] b env).2 hgx
  | ax_subset_coll a b =>
    let va := evalSetTermZF env a
    let vb := evalSetTermZF env b
    let c : ZFSet.{0} := (ZFSet.powerset (ZFSet.prod va vb)).sep fun r ↦
      ∀ u ∈ va, ∃ v ∈ vb, ZFSet.pair u v ∈ r
    have hmv_iff : ∀ (r w : ZFSet.{0}),
        HoldsSetFormZF (consEnv r (consEnv w env))
          (isMvRelForm (.var 0) (a.shift 2 0) (b.shift 2 0)) ↔ r ∈ c := by
      intro r w
      have ha0 : evalSetTermZF (consEnv r (consEnv w env)) (a.shift 2 0) = va :=
        evalSetTermZF_shift2 a r w env
      have ha2 : ∀ u, evalSetTermZF (consEnv u (consEnv r (consEnv w env)))
          ((a.shift 2 0).shift 1 0) = va := fun u ↦
        (evalSetTermZF_shift1 (a.shift 2 0) u _).trans ha0
      have hb2a : ∀ u x, evalSetTermZF (consEnv x (consEnv u (consEnv r (consEnv w env))))
          ((b.shift 2 0).shift 2 0) = vb := fun u x ↦
        (evalSetTermZF_shift2 (b.shift 2 0) x u _).trans (evalSetTermZF_shift2 b r w env)
      have hb1 : ∀ u, evalSetTermZF (consEnv u (consEnv r (consEnv w env)))
          ((b.shift 2 0).shift 1 0) = vb := fun u ↦
        (evalSetTermZF_shift1 (b.shift 2 0) u _).trans (evalSetTermZF_shift2 b r w env)
      dsimp only [isMvRelForm, HoldsSetFormZF]
      simp only [holds_isOrderedPairForm_iff, evalSetTermZF, consEnv, ha0, ha2, hb2a, hb1]
      rw [ZFSet.mem_sep, ZFSet.mem_powerset]
      constructor
      · rintro ⟨hd, ht⟩
        refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := hd p hp
          exact ZFSet.pair_mem_prod.2 ⟨hu, hv⟩
        · obtain ⟨v, hv, _, hp, rfl⟩ := ht u hu
          exact ⟨v, hv, hp⟩
      · rintro ⟨hs, ht⟩
        refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.1 (hs hp)
          exact ⟨u, hu, v, hv, rfl⟩
        · obtain ⟨v, hv, hp⟩ := ht u hu
          exact ⟨v, hv, ZFSet.pair u v, hp, rfl⟩
    exact ⟨c, fun s hs ↦ (hmv_iff s c).2 hs, fun r hr ↦ ⟨r, (hmv_iff r c).1 hr, fun _ hz ↦ hz⟩⟩
  | ax_set_ind φ =>
    intro hind x
    refine ZFSet.mem_wf.induction x fun u ih ↦ hind u fun y hy ↦ ?_
    exact (holdsSetFormZF_shift φ [y] u env).2 (ih y hy)
  | ax_primrec_zero _ | ax_primrec_succ _ | ax_primrec_fst _ | ax_primrec_snd _ => rfl
  | ax_primrec_id _ => exact fun hz ↦ natToZF_zfToNat hz
  | ax_primrec_pair _ _ _ | ax_primrec_comp _ _ _ =>
    dsimp only [HoldsSetFormZF, evalSetTermZF]; simp [zfToNat_natToZF]
  | ax_primrec_prec_zero _ _ _ =>
    intro _; dsimp only [HoldsSetFormZF, evalSetTermZF]; simp [zfToNat_natToZF]
  | ax_primrec_prec_succ _ _ _ _ =>
    rintro ⟨_, _⟩; dsimp only [HoldsSetFormZF, evalSetTermZF]; simp [zfToNat_natToZF]
  | ax_rea _ =>
    intro x
    obtain ⟨A, hxA, hreg, _⟩ := holds_reaUnionAxiomForm env x
    exact ⟨A, hxA, hreg⟩
  | ax_reaUnion _ => exact holds_reaUnionAxiomForm env
  | ax_winacc hw => rw [hnowin] at hw; exact absurd hw Bool.false_ne_true
  | ax_rdc φ ψ b₀ _ =>
    rintro ⟨hstep, hb0⟩
    let vb₀ := evalSetTermZF env b₀
    let P : ZFSet.{0} → Prop := fun x ↦ HoldsSetFormZF (consEnv x env) φ
    let R : ZFSet.{0} → ZFSet.{0} → Prop := fun x y ↦ HoldsSetFormZF (consEnv y (consEnv x env)) ψ
    have hb0' : P vb₀ := (holdsSetFormZF_substAt φ [] b₀ env).1 hb0
    have hstep' : ∀ x, P x → ∃ y, P y ∧ R x y := by
      intro x hx
      obtain ⟨y, hyφ, hyψ⟩ := hstep x hx
      exact ⟨y, (holdsSetFormZF_shift φ [y] x env).1 hyφ, hyψ⟩
    let seqSub : ℕ → { x : ZFSet.{0} // P x } :=
      Nat.rec ⟨vb₀, hb0'⟩ fun _ prev ↦
        ⟨Classical.choose (hstep' prev.1 prev.2),
         (Classical.choose_spec (hstep' prev.1 prev.2)).1⟩
    let seq : ℕ → ZFSet.{0} := fun k ↦ (seqSub k).1
    have hseqR : ∀ k : ℕ, R (seq k) (seq (k + 1)) := fun k ↦
      (Classical.choose_spec (hstep' (seqSub k).1 (seqSub k).2)).2
    let f : ZFSet.{0} := ZFSet.range fun k : ℕ ↦ ZFSet.pair (natToZF k) (seq k)
    refine ⟨f, ?_, ?_, ?_⟩
    · refine ⟨ZFSet.pair (natToZF 0) vb₀, ZFSet.mem_range.2 ⟨0, rfl⟩, ?_⟩
      rw [holds_isOrderedPairForm_iff]
      have hb2 := evalSetTermZF_shift2 b₀ (ZFSet.pair (natToZF 0) vb₀) f env
      dsimp only [evalSetTermZF, consEnv] at hb2 ⊢
      rw [hb2]
    · intro n _ y₁ y₂ ⟨⟨p, hp, hpeq⟩, ⟨q, hq, hqeq⟩⟩
      rw [holds_isOrderedPairForm_iff] at hpeq hqeq
      obtain ⟨k₁, hk₁⟩ := ZFSet.mem_range.1 hp
      obtain ⟨k₂, hk₂⟩ := ZFSet.mem_range.1 hq
      dsimp only [evalSetTermZF, consEnv] at hpeq hqeq
      have h1 := ZFSet.pair_inj.1 (hk₁.trans hpeq)
      have h2 := ZFSet.pair_inj.1 (hk₂.trans hqeq)
      have hk : k₁ = k₂ := natToZF_injective (h1.1.trans h2.1.symm)
      exact h1.2.symm.trans (hk ▸ h2.2)
    · intro z hz
      let k := zfToNat z
      have hzk : natToZF k = z := natToZF_zfToNat hz
      refine ⟨seq k, seq (k + 1), ?_, ?_, ?_, ?_⟩
      · refine ⟨ZFSet.pair z (seq k), ZFSet.mem_range.2 ⟨k, by rw [hzk]⟩, ?_⟩
        rw [holds_isOrderedPairForm_iff]; rfl
      · refine ⟨ZFSet.pair (natToZF (k + 1)) (seq (k + 1)), ZFSet.mem_range.2 ⟨k + 1, rfl⟩, ?_⟩
        rw [holds_isOrderedPairForm_iff]; rfl
      · have h1 := holdsSetFormZF_shift ((φ.shift 1 0).shift 1 2) [seq (k + 1), seq k] z
          (consEnv f env)
        have h2 := holdsSetFormZF_shift (φ.shift 1 0) [seq (k + 1), seq k] f env
        have h3 := holdsSetFormZF_shift φ [] (seq (k + 1)) (consEnv (seq k) env)
        exact h1.2 (h2.2 (h3.2 (seqSub k).2))
      · have h1 := holdsSetFormZF_shift (ψ.shift 1 2) [seq (k + 1), seq k] z (consEnv f env)
        have h2 := holdsSetFormZF_shift ψ [seq (k + 1), seq k] f env
        exact h1.2 (h2.2 (hseqR k))

/-- Classical $\mathsf{ZFC}$ (`ZFSet.{0}`) witnesses $\Pi^0_1$-soundness of
$\mathsf{CZF} + \mathsf{REA}_{\bigcup} + \mathsf{RDC}$. -/
theorem czfReaUnionRdc_isPi01Sound : CzfSystem.czfReaUnionRdc.toPi01Theory.IsPi01Sound := by
  intro p hp n
  have h := holds_czfProves rfl hp (fun _ ↦ ∅) (by simp)
  have hn := h (natToZF n) (natToZF_mem_omega n)
  dsimp only [HoldsSetFormZF, evalSetTermZF, consEnv] at hn
  rw [zfToNat_natToZF] at hn
  exact natToZF_injective hn

/-- $\Pi^0_1$-soundness of $\mathsf{CZF} + \mathsf{REA}$. -/
theorem czfRea_isPi01Sound : CzfSystem.czfRea.toPi01Theory.IsPi01Sound :=
  fun p hp ↦ czfReaUnionRdc_isPi01Sound p
    (CzfProves.mono (S₁ := .czfReaUnion) (S₂ := .czfReaUnionRdc)
      ⟨fun h ↦ absurd h Bool.false_ne_true, fun _ ↦ rfl,
       fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩
      (czfRea_pi01Reducible_czfReaUnion p hp))

/-- Syntactic consistency of $\mathsf{CZF} + \mathsf{REA}$. -/
theorem czfRea_isConsistent : CzfSystem.czfRea.toPi01Theory.IsConsistent :=
  czfRea_isPi01Sound.isConsistent

/-- Base $\mathsf{CZF}$ is syntactically $\Pi^0_1$-reducible to $\mathsf{CZF} + \mathsf{REA}$. -/
theorem czf_pi01Reducible_czfRea :
    Pi01Reducible CzfSystem.czf.toPi01Theory CzfSystem.czfRea.toPi01Theory :=
  fun _ hp ↦ CzfProves.mono (S₁ := .czf) (S₂ := .czfRea)
    ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true⟩ hp

/-- Sharpness counterexample: an inconsistent extension is not $\Pi^0_1$-reducible to
$\mathsf{CZF} + \mathsf{REA}$. -/
theorem not_pi01Reducible_inconsistent_czfRea :
    ¬ Pi01Reducible inconsistentPi01Theory CzfSystem.czfRea.toPi01Theory :=
  not_pi01Reducible_inconsistent_of_isConsistent czfRea_isConsistent

/-- Non-vacuity witness: the empty domain $M = \emptyset$ cannot satisfy the existential
regular-extension condition $\forall x,\; \exists A \in M,\; x \in A$. -/
theorem not_reaOnEmptyDomain :
    ¬ ∀ x : ZFSet.{0}, ∃ A ∈ (∅ : ZFSet.{0}), x ∈ A := by
  intro h
  obtain ⟨_, hA, _⟩ := h ∅
  exact ZFSet.notMem_empty _ hA

/-- Syntactic $\Pi^0_1$ derivation in $\mathsf{CZF}$ of the Cantor-pair projection identity
$\forall n \in \omega,\; \pi_1(\langle 0, n \rangle) = 0$. -/
theorem czfProves_pi01_fst_pair_zero :
    CzfProves .czf [] (czfPi01Form (.comp .fst (.pair .zero .id))) := by
  refine .imp_elim (.and_elim_right .ball_def) (.all_intro (.imp_intro ?_))
  let Γ : List SetForm := [.mem (.var 0) .omegaSet]
  have h0 : CzfProves .czf Γ (.mem (.var 0) .omegaSet) := .hyp List.mem_cons_self
  let lhs1 : SetTerm := .natPrimrec (.comp .fst (.pair .zero .id)) (.var 1)
  have e1 : CzfProves .czf Γ (.eq (.natPrimrec (.comp .fst (.pair .zero .id)) (.var 0))
      (.natPrimrec .fst (.natPrimrec (.pair .zero .id) (.var 0)))) :=
    .ax_primrec_comp .fst (.pair .zero .id) (.var 0)
  have e2 := CzfProves.eq_subst (.eq lhs1 (.var 0))
    (.ax_primrec_fst (.natPrimrec (.pair .zero .id) (.var 0))) e1
  have e3 := CzfProves.eq_subst (.eq lhs1 (.natFst (.var 0)))
    (.ax_primrec_pair .zero .id (.var 0)) e2
  have hfst := CzfProves.imp_elim (.ax_nat_fst_pair (.natPrimrec .zero (.var 0))
      (.natPrimrec .id (.var 0)))
    (.and_intro (.imp_elim (.ax_omega_primrec .zero (.var 0)) h0)
      (.imp_elim (.ax_omega_primrec .id (.var 0)) h0))
  have e4 := CzfProves.eq_subst (.eq lhs1 (.var 0)) hfst e3
  exact CzfProves.eq_subst (.eq lhs1 (.var 0)) (.ax_primrec_zero (.var 0)) e4

/-- Syntactic $\Pi^0_1$ derivation in $\mathsf{CZF}$ of the primitive-recursion identity
$\forall n \in \omega,\; \mathrm{prec}(0, 0)(n) = 0$ via induction on $\omega$ and Cantor-pair
surjectivity. -/
theorem czfProves_pi01_prec_zero :
    CzfProves .czf [] (czfPi01Form (.prec .zero .zero)) := by
  refine .imp_elim (.and_elim_right .ball_def) (.all_intro (.imp_intro ?_))
  let Γ : List SetForm := [.mem (.var 0) .omegaSet]
  have h0 : CzfProves .czf Γ (.mem (.var 0) .omegaSet) := .hyp List.mem_cons_self
  let p : PrimrecTerm := .prec .zero .zero
  let φ : SetForm := .eq (.natPrimrec p (.natPair (.natFst (.var 1)) (.var 0))) .natZero
  have hbase : CzfProves .czf Γ (φ.subst0 .natZero) :=
    CzfProves.eq_subst (.eq (.natPrimrec p (.natPair (.natFst (.var 1)) .natZero)) (.var 0))
      (.ax_primrec_zero (.natFst (.var 0)))
      (.imp_elim (.ax_primrec_prec_zero .zero .zero (.natFst (.var 0)))
        (.imp_elim (.ax_omega_fst (.var 0)) h0))
  have hstep : CzfProves .czf Γ
      (.ball .omegaSet (.imp φ ((φ.shift 1 1).subst0 (.natSucc (.var 0))))) := by
    refine .imp_elim (.and_elim_right .ball_def) (.all_intro (.imp_intro (.imp_intro ?_)))
    let Δ : List SetForm := [φ, .mem (.var 0) .omegaSet, .mem (.var 1) .omegaSet]
    have hy : CzfProves .czf Δ (.mem (.var 0) .omegaSet) :=
      .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hx : CzfProves .czf Δ (.mem (.var 1) .omegaSet) :=
      .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hfst1 := CzfProves.imp_elim (.ax_omega_fst (.var 1)) hx
    exact CzfProves.eq_subst
      (.eq (.natPrimrec p (.natPair (.natFst (.var 2)) (.natSucc (.var 1)))) (.var 0))
      (.ax_primrec_zero (.natPair (.natFst (.var 1))
        (.natPair (.var 0) (.natPrimrec p (.natPair (.natFst (.var 1)) (.var 0))))))
      (.imp_elim (.ax_primrec_prec_succ .zero .zero (.natFst (.var 1)) (.var 0))
        (.and_intro hfst1 hy))
  have hind : CzfProves .czf Γ (.ball .omegaSet φ) :=
    .imp_elim (.imp_elim (.ax_omega_ind φ) hbase) hstep
  have hpair : CzfProves .czf Γ (φ.subst0 (.natSnd (.var 0))) :=
    .imp_elim (.all_elim (.natSnd (.var 0)) (.imp_elim (.and_elim_left .ball_def) hind))
      (.imp_elim (.ax_omega_snd (.var 0)) h0)
  exact CzfProves.eq_subst (.eq (.natPrimrec p (.var 0)) .natZero)
    (.imp_elim (.ax_nat_pair_eta (.var 0)) h0) hpair

end PaperLib.ConstructiveStrength
