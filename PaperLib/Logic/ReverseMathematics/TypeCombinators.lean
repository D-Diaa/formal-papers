module

public import PaperLib.Logic.ReverseMathematics.SimpleTypeModel

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Combinator Abstraction, Arithmetic Operators, and Kohlenbach's Search Equivalence

This module develops a public combinator, de Bruijn lambda-abstraction, and primitive-recursive
arithmetic operator API on extensional finite-type structures `TypeStructure` satisfying
`HasCombinators`, `HasArithOps`, and `ModelsQFIA`:

- **Combinators and de Bruijn bracket abstraction (`CombTerm`)**: public combinators `combK`,
  `combS`, `combI`, `combB`, `combC`, `combW` together with `CombEnv` and `CombTerm.lam`
  eliminating manual SKI plumbing when defining higher-order functionals inside `TypeStructure`;
- **Primitive-recursive base operators (`ArithOperators`)**: `opZero`, `opOne`, `opAdd`, `opMul`,
  `opExp2`, `opEqInd`, `opLeInd`, `opNatRec0`, boolean/conditional ops (`opNot01`, `opBool`,
  `opAnd01`, `opOr01`, `opImp01`, `opIte01`), subtraction (`opPred`, `opSub`), `opMax`, `opMin`,
  bounded least-witness search (`opBddMin`, `opBddEx`, `opBddAll`), Euclidean division and Cantor
  pairing (`opDiv2`, `opMod2`, `opDivM`, `opModM`, `opMPair`, `opMUnpair1`, `opMUnpair2`), and
  base-$2^K$ sequence lookup (`opSeqAt`, `opSeqPrefix`);
- **Kohlenbach Proposition 3.9 (`KohlenbachProp39`)**: over `TypeStructure.IsRCA0Omega`, Kleene's
  $(\exists^2)$ (`ModelsExists2`), weak search $(\mu_0)$ (`ModelsMu0`), and Feferman's least-zero
  search $(\mu)$ (`ModelsMu`) are pairwise equivalent (`IsRCA0Omega.modelsExists2_tfae_modelsMu`).

## Main declarations

- `TypeStructure.combK`, `TypeStructure.combS`, `TypeStructure.combI`, `TypeStructure.combB`,
  `TypeStructure.combC`, `TypeStructure.combW`, `TypeStructure.CombEnv`,
  `TypeStructure.CombTerm`, `TypeStructure.CombTerm.eval`, `TypeStructure.CombTerm.lam`,
  `TypeStructure.CombTerm.eval_lam`, `TypeStructure.CombTerm.compile`.
- `TypeStructure.opZero`, `TypeStructure.opOne`, `TypeStructure.opAdd`, `TypeStructure.opMul`,
  `TypeStructure.opExp2`, `TypeStructure.opEqInd`, `TypeStructure.opLeInd`,
  `TypeStructure.opNatRec0`, `TypeStructure.ModelsQFIA.ind_bool`, `TypeStructure.opNot01`,
  `TypeStructure.opBool`, `TypeStructure.opAnd01`, `TypeStructure.opOr01`, `TypeStructure.opImp01`,
  `TypeStructure.opIte01`, `TypeStructure.opPred`, `TypeStructure.opSub`, `TypeStructure.opMax`,
  `TypeStructure.opMin`, `TypeStructure.opBddMin`, `TypeStructure.opBddEx`,
  `TypeStructure.opBddAll`, `TypeStructure.opMod2`, `TypeStructure.opDiv2`, `TypeStructure.opDivM`,
  `TypeStructure.opModM`, `TypeStructure.opMPair`, `TypeStructure.opMUnpair1`,
  `TypeStructure.opMUnpair2`, `TypeStructure.opSeqAt`, `TypeStructure.opSeqPrefix`.
- `TypeStructure.modelsMu0_of_modelsExists2`, `TypeStructure.modelsMu_of_modelsMu0`,
  `TypeStructure.IsRCA0Omega.modelsExists2_iff_modelsMu0`,
  `TypeStructure.IsRCA0Omega.modelsMu0_iff_modelsMu`,
  `TypeStructure.IsRCA0Omega.modelsExists2_iff_modelsMu`,
  `TypeStructure.IsRCA0Omega.modelsExists2_tfae_modelsMu`.

## Source correspondence

- General finite-type combinator and primitive-recursive arithmetic infrastructure over
  `TypeStructure` (`SimpleTypeModel`), together with Proposition 3.9 of U. Kohlenbach,
  *Higher order reverse mathematics* (2005).
-/

@[expose] public section

open scoped SimpleType

namespace TypeStructure

section Combinators

/-- Public $\mathbf{K}$ combinator extracted from `M.HasCombinators`. -/
noncomputable def combK {M : TypeStructure} (hC : M.HasCombinators) (σ τ : SimpleType) :
    M.carrier (σ ⇒ τ ⇒ σ) :=
  Classical.choose (hC.1 σ τ)

/-- Reduction law for `combK`. -/
@[simp, grind =]
theorem app_combK {M : TypeStructure} (hC : M.HasCombinators) {σ τ : SimpleType}
    (x : M.carrier σ) (y : M.carrier τ) :
    M.app (M.app (combK hC σ τ) x) y = x :=
  Classical.choose_spec (hC.1 σ τ) x y

/-- Public $\mathbf{S}$ combinator extracted from `M.HasCombinators`. -/
noncomputable def combS {M : TypeStructure} (hC : M.HasCombinators) (σ τ ρ : SimpleType) :
    M.carrier ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  Classical.choose (hC.2 σ τ ρ)

/-- Reduction law for `combS`. -/
@[simp, grind =]
theorem app_combS {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (x : M.carrier (σ ⇒ τ ⇒ ρ)) (y : M.carrier (σ ⇒ τ)) (z : M.carrier σ) :
    M.app (M.app (M.app (combS hC σ τ ρ) x) y) z = M.app (M.app x z) (M.app y z) :=
  Classical.choose_spec (hC.2 σ τ ρ) x y z

/-- Identity combinator $\mathbf{I}_\sigma = \mathbf{S}\;\mathbf{K}\;\mathbf{K}$. -/
noncomputable def combI {M : TypeStructure} (hC : M.HasCombinators) (σ : SimpleType) :
    M.carrier (σ ⇒ σ) :=
  M.app (M.app (combS hC σ (σ ⇒ σ) σ) (combK hC σ (σ ⇒ σ))) (combK hC σ σ)

/-- Reduction law for `combI`. -/
@[simp, grind =]
theorem app_combI {M : TypeStructure} (hC : M.HasCombinators) {σ : SimpleType}
    (x : M.carrier σ) : M.app (combI hC σ) x = x := by
  rw [combI, app_combS, app_combK]

/-- Composition combinator $\mathbf{B}_{\sigma,\tau,\rho}$ ($g \circ f$). -/
noncomputable def combB {M : TypeStructure} (hC : M.HasCombinators)
    (σ τ ρ : SimpleType) : M.carrier ((τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  M.app (M.app (combS hC (τ ⇒ ρ) (σ ⇒ τ ⇒ ρ) ((σ ⇒ τ) ⇒ σ ⇒ ρ))
    (M.app (combK hC ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) (τ ⇒ ρ)) (combS hC σ τ ρ)))
    (combK hC (τ ⇒ ρ) σ)

/-- Reduction law for `combB`. -/
@[simp, grind =]
theorem app_combB {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (g : M.carrier (τ ⇒ ρ)) (f : M.carrier (σ ⇒ τ)) (x : M.carrier σ) :
    M.app (M.app (M.app (combB hC σ τ ρ) g) f) x = M.app g (M.app f x) := by
  rw [combB, app_combS, app_combK, app_combS, app_combK]

/-- Argument-flip combinator $\mathbf{C}_{\alpha,\beta,\gamma}$. -/
noncomputable def combC {M : TypeStructure} (hC : M.HasCombinators)
    (α β γ : SimpleType) : M.carrier ((α ⇒ β ⇒ γ) ⇒ β ⇒ α ⇒ γ) :=
  let s := combS hC α β γ
  let b2 := combB hC β (α ⇒ β) (α ⇒ γ)
  let b1 := combB hC (α ⇒ β ⇒ γ) ((α ⇒ β) ⇒ α ⇒ γ) ((β ⇒ α ⇒ β) ⇒ β ⇒ α ⇒ γ)
  let kk2 := M.app (combK hC (β ⇒ α ⇒ β) (α ⇒ β ⇒ γ)) (combK hC β α)
  M.app (M.app (combS hC (α ⇒ β ⇒ γ) (β ⇒ α ⇒ β) (β ⇒ α ⇒ γ)) (M.app (M.app b1 b2) s)) kk2

/-- Reduction law for `combC`. -/
@[simp, grind =]
theorem app_combC {M : TypeStructure} (hC : M.HasCombinators) {α β γ : SimpleType}
    (f : M.carrier (α ⇒ β ⇒ γ)) (y : M.carrier β) (x : M.carrier α) :
    M.app (M.app (M.app (combC hC α β γ) f) y) x = M.app (M.app f x) y := by
  rw [combC, app_combS, app_combK, app_combB, app_combB, app_combS, app_combK]

/-- Duplication combinator $\mathbf{W}_{\sigma,\tau}$ ($f\;x\;x$). -/
noncomputable def combW {M : TypeStructure} (hC : M.HasCombinators) (σ τ : SimpleType) :
    M.carrier ((σ ⇒ σ ⇒ τ) ⇒ σ ⇒ τ) :=
  M.app (M.app (combC hC (σ ⇒ σ ⇒ τ) (σ ⇒ σ) (σ ⇒ τ)) (combS hC σ σ τ)) (combI hC σ)

/-- Reduction law for `combW`. -/
@[simp, grind =]
theorem app_combW {M : TypeStructure} (hC : M.HasCombinators) {σ τ : SimpleType}
    (f : M.carrier (σ ⇒ σ ⇒ τ)) (x : M.carrier σ) :
    M.app (M.app (combW hC σ τ) f) x = M.app (M.app f x) x := by
  rw [combW, app_combC, app_combS, app_combI]

/-- Environment of values in `M` indexed by a context `Γ : List SimpleType`. -/
abbrev CombEnv (M : TypeStructure) : List SimpleType → Type
  | [] => PUnit
  | σ :: Γ => M.carrier σ × CombEnv M Γ

/-- De Bruijn combinator terms over `M : TypeStructure` for bracket abstraction. -/
inductive CombTerm (M : TypeStructure) : List SimpleType → SimpleType → Type
  /-- Variable at index $0$. -/
  | here {σ : SimpleType} {Γ : List SimpleType} : CombTerm M (σ :: Γ) σ
  /-- Weakening / variable shift. -/
  | there {σ τ : SimpleType} {Γ : List SimpleType} :
      CombTerm M Γ τ → CombTerm M (σ :: Γ) τ
  /-- Constant inhabitant of `M.carrier σ`. -/
  | val {Γ : List SimpleType} {σ : SimpleType} : M.carrier σ → CombTerm M Γ σ
  /-- Term application. -/
  | app {Γ : List SimpleType} {σ τ : SimpleType} :
      CombTerm M Γ (σ ⇒ τ) → CombTerm M Γ σ → CombTerm M Γ τ

namespace CombTerm

/-- Default inhabitant of `CombTerm M Γ σ` whenever `M.carrier σ` is inhabited. -/
instance instInhabited {M : TypeStructure} {Γ : List SimpleType} {σ : SimpleType}
    [hI : Inhabited (M.carrier σ)] : Inhabited (CombTerm M Γ σ) := ⟨.val hI.default⟩

/-- Evaluates a de Bruijn combinator term in `CombEnv M Γ`. -/
def eval {M : TypeStructure} :
    {Γ : List SimpleType} → {σ : SimpleType} → CombTerm M Γ σ → CombEnv M Γ → M.carrier σ
  | _, _, .here, (a, _) => a
  | _, _, .there t, (_, env) => t.eval env
  | _, _, .val c, _ => c
  | _, _, .app f x, env => M.app (f.eval env) (x.eval env)

@[simp, grind =] theorem eval_here {M : TypeStructure} {σ : SimpleType} {Γ : List SimpleType}
    (p : CombEnv M (σ :: Γ)) :
    (here : CombTerm M (σ :: Γ) σ).eval p = p.1 := rfl

@[simp, grind =] theorem eval_there {M : TypeStructure} {σ τ : SimpleType} {Γ : List SimpleType}
    (t : CombTerm M Γ τ) (p : CombEnv M (σ :: Γ)) :
    (there t : CombTerm M (σ :: Γ) τ).eval p = t.eval p.2 := rfl

@[simp, grind =] theorem eval_val {M : TypeStructure} {Γ : List SimpleType} {σ : SimpleType}
    (c : M.carrier σ) (env : CombEnv M Γ) :
    (val c : CombTerm M Γ σ).eval env = c := rfl

@[simp, grind =] theorem eval_app {M : TypeStructure} {Γ : List SimpleType} {σ τ : SimpleType}
    (f : CombTerm M Γ (σ ⇒ τ)) (x : CombTerm M Γ σ) (env : CombEnv M Γ) :
    (app f x).eval env = M.app (f.eval env) (x.eval env) := rfl

/-- SKI bracket abstraction eliminating the head context variable `σ`. -/
noncomputable def lam {M : TypeStructure} (hC : M.HasCombinators) {σ : SimpleType} :
    {τ : SimpleType} → {Γ : List SimpleType} →
    CombTerm M (σ :: Γ) τ → CombTerm M Γ (σ ⇒ τ)
  | _, _, .here => .val (combI hC σ)
  | τ, _, .there t => .app (.val (combK hC τ σ)) t
  | τ, _, .val c => .val (M.app (combK hC τ σ) c)
  | τ, _, .app (σ := ρ) f x =>
    .app (.app (.val (combS hC σ ρ τ)) (f.lam hC)) (x.lam hC)

/-- Fundamental $\beta$-reduction theorem for `CombTerm.lam`. -/
@[simp, grind =]
theorem eval_lam {M : TypeStructure} (hC : M.HasCombinators) {σ : SimpleType} :
    {τ : SimpleType} → {Γ : List SimpleType} →
    (t : CombTerm M (σ :: Γ) τ) → (env : CombEnv M Γ) → (a : M.carrier σ) →
    M.app ((t.lam hC).eval env) a = t.eval (a, env)
  | _, _, .here, _, a => by simp only [lam, eval_val, app_combI, eval_here]
  | _, _, .there t, env, a => by simp only [lam, eval_app, eval_val, app_combK, eval_there]
  | _, _, .val c, _, a => by simp only [lam, eval_val, app_combK]
  | _, _, .app f x, env, a => by
    simp only [lam, eval_app, eval_val, app_combS, eval_lam hC f env a, eval_lam hC x env a]

/-- Evaluates a twice-abstracted de Bruijn term. -/
@[grind =]
theorem eval_lam2 {M : TypeStructure} (hC : M.HasCombinators) {σ₀ σ₁ τ : SimpleType}
    {Γ : List SimpleType} (t : CombTerm M (σ₁ :: σ₀ :: Γ) τ) (env : CombEnv M Γ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) :
    M.app (M.app (((t.lam hC).lam hC).eval env) a) b = t.eval (b, a, env) := by
  rw [eval_lam hC (t.lam hC) env a, eval_lam hC t (a, env) b]

/-- Compiles a closed term `CombTerm M [] σ` to an element of `M.carrier σ`. -/
def compile {M : TypeStructure} {σ : SimpleType} (t : CombTerm M [] σ) : M.carrier σ :=
  t.eval PUnit.unit

@[simp, grind =]
theorem compile_lam {M : TypeStructure} (hC : M.HasCombinators) {σ τ : SimpleType}
    (t : CombTerm M [σ] τ) (a : M.carrier σ) :
    M.app (t.lam hC).compile a = t.eval (a, PUnit.unit) :=
  eval_lam hC t PUnit.unit a

@[grind =]
theorem compile_lam2 {M : TypeStructure} (hC : M.HasCombinators) {σ₀ σ₁ τ : SimpleType}
    (t : CombTerm M [σ₁, σ₀] τ) (a : M.carrier σ₀) (b : M.carrier σ₁) :
    M.app (M.app ((t.lam hC).lam hC).compile a) b = t.eval (b, a, PUnit.unit) :=
  eval_lam2 hC t PUnit.unit a b

@[grind =]
theorem compile_lam3 {M : TypeStructure} (hC : M.HasCombinators) {σ₀ σ₁ σ₂ τ : SimpleType}
    (t : CombTerm M [σ₂, σ₁, σ₀] τ) (a : M.carrier σ₀) (b : M.carrier σ₁)
    (c : M.carrier σ₂) :
    M.app (M.app (M.app (((t.lam hC).lam hC).lam hC).compile a) b) c =
      t.eval (c, b, a, PUnit.unit) := by
  simp only [compile, eval_lam]

/-- Index-$1$ de Bruijn variable. -/
def v1 {M : TypeStructure} {σ₀ σ₁ : SimpleType} {Γ : List SimpleType} :
    CombTerm M (σ₀ :: σ₁ :: Γ) σ₁ :=
  .there .here

/-- Index-$2$ de Bruijn variable. -/
def v2 {M : TypeStructure} {σ₀ σ₁ σ₂ : SimpleType} {Γ : List SimpleType} :
    CombTerm M (σ₀ :: σ₁ :: σ₂ :: Γ) σ₂ :=
  .there (.there .here)

/-- Index-$3$ de Bruijn variable. -/
def v3 {M : TypeStructure} {σ₀ σ₁ σ₂ σ₃ : SimpleType} {Γ : List SimpleType} :
    CombTerm M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: Γ) σ₃ :=
  .there (.there (.there .here))

/-- Index-$4$ de Bruijn variable. -/
def v4 {M : TypeStructure} {σ₀ σ₁ σ₂ σ₃ σ₄ : SimpleType} {Γ : List SimpleType} :
    CombTerm M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: σ₄ :: Γ) σ₄ :=
  .there (.there (.there (.there .here)))

@[simp, grind =] theorem eval_v1 {M : TypeStructure} {σ₀ σ₁ : SimpleType} {Γ : List SimpleType}
    (p : CombEnv M (σ₀ :: σ₁ :: Γ)) :
    (v1 : CombTerm M (σ₀ :: σ₁ :: Γ) σ₁).eval p = p.2.1 := rfl

@[simp, grind =] theorem eval_v2 {M : TypeStructure} {σ₀ σ₁ σ₂ : SimpleType}
    {Γ : List SimpleType} (p : CombEnv M (σ₀ :: σ₁ :: σ₂ :: Γ)) :
    (v2 : CombTerm M (σ₀ :: σ₁ :: σ₂ :: Γ) σ₂).eval p = p.2.2.1 := rfl

@[simp, grind =] theorem eval_v3 {M : TypeStructure} {σ₀ σ₁ σ₂ σ₃ : SimpleType}
    {Γ : List SimpleType} (p : CombEnv M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: Γ)) :
    (v3 : CombTerm M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: Γ) σ₃).eval p = p.2.2.2.1 := rfl

@[simp, grind =] theorem eval_v4 {M : TypeStructure} {σ₀ σ₁ σ₂ σ₃ σ₄ : SimpleType}
    {Γ : List SimpleType} (p : CombEnv M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: σ₄ :: Γ)) :
    (v4 : CombTerm M (σ₀ :: σ₁ :: σ₂ :: σ₃ :: σ₄ :: Γ) σ₄).eval p = p.2.2.2.2.1 := rfl

end CombTerm

end Combinators

section ArithOperators

/-- Zero constant `opZero : M.carrier .base` extracted from `HasArithOps`. -/
noncomputable def opZero {M : TypeStructure} (hA : M.HasArithOps) : M.carrier .base :=
  Classical.choose hA.1

@[grind =]
theorem toNat_opZero {M : TypeStructure} (hA : M.HasArithOps) : M.toNat (opZero hA) = 0 :=
  Classical.choose_spec hA.1

@[simp, grind =]
theorem opZero_eq_ofNat {M : TypeStructure} (hA : M.HasArithOps) :
    opZero hA = M.ofNat 0 :=
  M.toNat_inj.mp (by rw [toNat_opZero, M.toNat_ofNat])

/-- One constant `opOne : M.carrier .base` extracted from `HasArithOps`. -/
noncomputable def opOne {M : TypeStructure} (hA : M.HasArithOps) : M.carrier .base :=
  Classical.choose hA.2.1

@[grind =]
theorem toNat_opOne {M : TypeStructure} (hA : M.HasArithOps) : M.toNat (opOne hA) = 1 :=
  Classical.choose_spec hA.2.1

@[simp, grind =]
theorem opOne_eq_ofNat {M : TypeStructure} (hA : M.HasArithOps) :
    opOne hA = M.ofNat 1 :=
  M.toNat_inj.mp (by rw [toNat_opOne, M.toNat_ofNat])

/-- Addition operator `opAdd` extracted from `HasArithOps`. -/
noncomputable def opAdd {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  Classical.choose hA.2.2.1

@[grind =]
theorem toNat_app_opAdd {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opAdd hA) (M.ofNat x)) (M.ofNat y)) = x + y :=
  Classical.choose_spec hA.2.2.1 x y

@[simp, grind =]
theorem app_opAdd {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.app (M.app (opAdd hA) (M.ofNat x)) (M.ofNat y) = M.ofNat (x + y) :=
  M.toNat_inj.mp (by rw [toNat_app_opAdd, M.toNat_ofNat])

/-- Multiplication operator `opMul` extracted from `HasArithOps`. -/
noncomputable def opMul {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  Classical.choose hA.2.2.2.1

@[grind =]
theorem toNat_app_opMul {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opMul hA) (M.ofNat x)) (M.ofNat y)) = x * y :=
  Classical.choose_spec hA.2.2.2.1 x y

@[simp, grind =]
theorem app_opMul {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.app (M.app (opMul hA) (M.ofNat x)) (M.ofNat y) = M.ofNat (x * y) :=
  M.toNat_inj.mp (by rw [toNat_app_opMul, M.toNat_ofNat])

/-- Base-$2$ exponentiation operator `opExp2` extracted from `HasArithOps`. -/
noncomputable def opExp2 {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  Classical.choose hA.2.2.2.2.1

@[simp, grind =]
theorem evalNat1_opExp2 {M : TypeStructure} (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opExp2 hA) x = ExpArith.exp2 x :=
  Classical.choose_spec hA.2.2.2.2.1 x

@[simp, grind =]
theorem app_opExp2 {M : TypeStructure} (hA : M.HasArithOps) (x : M.natCarrier) :
    M.app (opExp2 hA) (M.ofNat x) = M.ofNat (ExpArith.exp2 x) :=
  M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opExp2, M.toNat_ofNat])

/-- Equality indicator operator `opEqInd` extracted from `HasArithOps`. -/
noncomputable def opEqInd {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  Classical.choose hA.2.2.2.2.2.1

theorem eval_opEqInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).1

@[simp, grind =]
theorem eval_opEqInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x = y :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).2

/-- Inequality indicator operator `opLeInd` extracted from `HasArithOps`. -/
noncomputable def opLeInd {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  Classical.choose hA.2.2.2.2.2.2.1

theorem eval_opLeInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).1

@[simp, grind =]
theorem eval_opLeInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x ≤ y :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).2

/-- Type-$0$ primitive recursor `opNatRec0` extracted from `HasArithOps`. -/
noncomputable def opNatRec0 {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
  Classical.choose hA.2.2.2.2.2.2.2

@[simp, grind =]
theorem eval_opNatRec0_zero {M : TypeStructure} (hA : M.HasArithOps) (z : M.carrier .base)
    (step : M.carrier (.base ⇒ .base ⇒ .base)) :
    M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat 0) = z :=
  (Classical.choose_spec hA.2.2.2.2.2.2.2 z step).1

@[simp, grind =]
theorem eval_opNatRec0_succ {M : TypeStructure} (hA : M.HasArithOps) (z : M.carrier .base)
    (step : M.carrier (.base ⇒ .base ⇒ .base)) (n : M.natCarrier) :
    M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat (n + 1)) =
      M.app (M.app step (M.ofNat n)) (M.app (M.app (M.app (opNatRec0 hA) z) step) (M.ofNat n)) :=
  (Classical.choose_spec hA.2.2.2.2.2.2.2 z step).2 n

/-- In an `ExpArith` carrier, any nonzero `a` satisfies `1 ≤ a`. -/
theorem one_le_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀} (ha : a ≠ 0) : 1 ≤ a := by
  simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne (zero_le : (0 : M₀) ≤ a) (Ne.symm ha))

/-- In an `ExpArith` carrier, any `a ≤ 1` with `a ≠ 0` equals `1`. -/
theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

/-- In an `ExpArith` carrier, any `a ≤ 1` with `a ≠ 1` equals `0`. -/
theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : (0 : M₀) ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne

/-- In an `ExpArith` carrier, for `a, b ≤ 1`, `a * b = 0 ↔ a = 0 ∨ b = 0`. -/
theorem mul_eq_zero_of_le_one {M₀ : Type*} [ExpArith M₀] {a b : M₀}
    (ha : a ≤ 1) (hb : b ≤ 1) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun hmul ↦ by_contra fun hnor ↦ ?_, fun h ↦ h.elim (fun h ↦ by rw [h, zero_mul])
    (fun h ↦ by rw [h, mul_zero])⟩
  push Not at hnor
  rw [eq_one_of_le_one_of_ne_zero ha hnor.1, eq_one_of_le_one_of_ne_zero hb hnor.2, one_mul] at hmul
  exact one_ne_zero hmul

/-- In an `ExpArith` carrier, for `a, b ≤ 1`, `a * b = 1 ↔ a = 1 ∧ b = 1`. -/
theorem mul_eq_one_of_le_one {M₀ : Type*} [ExpArith M₀] {a b : M₀}
    (ha : a ≤ 1) (hb : b ≤ 1) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun hm ↦ ⟨by_contra fun ha1 ↦ ?_, by_contra fun hb1 ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2, one_mul]⟩
  · rw [eq_zero_of_le_one_of_ne_one ha ha1, zero_mul] at hm; exact zero_ne_one hm
  · rw [eq_zero_of_le_one_of_ne_one hb hb1, mul_zero] at hm; exact zero_ne_one hm

@[simp, grind =]
theorem eval_opEqInd_eq_zero_iff {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) = 0 ↔ x ≠ y :=
  ⟨fun h0 heq ↦ by rw [(eval_opEqInd_eq_one_iff hA x y).mpr heq] at h0; exact one_ne_zero h0,
   fun hne ↦ eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA x y)
     (mt (eval_opEqInd_eq_one_iff hA x y).mp hne)⟩

@[simp, grind =]
theorem eval_opLeInd_eq_zero_iff {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) = 0 ↔ y < x := by
  rw [← not_le]
  exact ⟨fun h0 hle ↦ by rw [(eval_opLeInd_eq_one_iff hA x y).mpr hle] at h0; exact one_ne_zero h0,
    fun hne ↦ eq_zero_of_le_one_of_ne_one (eval_opLeInd_le hA x y)
      (mt (eval_opLeInd_eq_one_iff hA x y).mp hne)⟩

/-- Boolean-valued quantifier-free induction derived from `ModelsQFIA`. -/
theorem ModelsQFIA.ind_bool {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (hle : ∀ t, M.evalNat1 P t ≤ 1)
    (Q : M.natCarrier → Prop) (hQ : ∀ t, M.evalNat1 P t = 1 ↔ Q t)
    (hb : Q 0) (hs : ∀ t, Q t → Q (t + 1)) : ∀ t, Q t := by
  let P' := ((CombTerm.app (.app (.val (opEqInd hA)) (.app (.val P) .here))
    (.val (M.ofNat 0))).lam hC).compile
  have hP' : ∀ x, M.evalNat1 P' x = 0 ↔ Q x := fun x ↦ by
    simp only [P', M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    rw [← M.ofNat_toNat (M.app P (M.ofNat x)), eval_opEqInd_eq_zero_iff, ← M.evalNat1_def,
      ← hQ x]
    exact ⟨fun hne ↦ eq_one_of_le_one_of_ne_zero (hle x) hne, fun h1 ↦ h1 ▸ one_ne_zero⟩
  exact fun t ↦ (hP' t).mp
    (hQF P' ((hP' 0).mpr hb) (fun x hx ↦ (hP' (x + 1)).mpr (hs x ((hP' x).mp hx))) t)

/-- Zero-test / boolean negation on `0`/`1`: `opNot01 x = 1` iff `x = 0`, else `0`. -/
noncomputable def opNot01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  ((CombTerm.app (.app (.val (opEqInd hA)) .here) (.val (M.ofNat 0))).lam hC).compile

/-- Upper bound `opNot01 x ≤ 1`. -/
theorem evalNat1_opNot01_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.natCarrier) : M.evalNat1 (opNot01 hC hA) x ≤ 1 := by
  simp only [opNot01, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  exact eval_opEqInd_le hA x 0

@[simp, grind =]
theorem evalNat1_opNot01_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opNot01 hC hA) x = 1 ↔ x = 0 := by
  simp only [opNot01, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, eval_opEqInd_eq_one_iff]

@[simp, grind =]
theorem evalNat1_opNot01_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opNot01 hC hA) x = 0 ↔ x ≠ 0 := by
  simp only [opNot01, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, eval_opEqInd_eq_zero_iff]

/-- Positive-test boolean normalization: `opBool x = 1` iff `x ≠ 0`, else `0`. -/
noncomputable def opBool {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  ((CombTerm.app (.val (opNot01 hC hA)) (.app (.val (opNot01 hC hA)) .here)).lam hC).compile

/-- Upper bound `opBool x ≤ 1`. -/
theorem evalNat1_opBool_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.natCarrier) : M.evalNat1 (opBool hC hA) x ≤ 1 := by
  simp only [opBool, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  rw [← M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat x))]
  exact evalNat1_opNot01_le hC hA _

@[simp, grind =]
theorem evalNat1_opBool_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opBool hC hA) x = 1 ↔ x ≠ 0 := by
  simp only [opBool, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  rw [← M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat x)), ← M.evalNat1_def,
    evalNat1_opNot01_eq_one_iff, ← M.evalNat1_def]
  exact evalNat1_opNot01_eq_zero_iff hC hA x

@[simp, grind =]
theorem evalNat1_opBool_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x : M.natCarrier) :
    M.evalNat1 (opBool hC hA) x = 0 ↔ x = 0 := by
  simp only [opBool, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here]
  rw [← M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat x)), ← M.evalNat1_def,
    evalNat1_opNot01_eq_zero_iff, ne_eq, ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff, not_not]

/-- Boolean conjunction `opAnd01 a b = 1` iff `a ≠ 0 ∧ b ≠ 0`, else `0`. -/
noncomputable def opAnd01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opMul hA)) (.app (.val (opBool hC hA)) CombTerm.v1))
      (.app (.val (opBool hC hA)) .here)).compile

/-- Upper bound `opAnd01 a b ≤ 1`. -/
theorem toNat_app_opAnd01_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) ≤ 1 := by
  simp only [opAnd01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (opBool hC hA) (M.ofNat a)),
    ← M.ofNat_toNat (M.app (opBool hC hA) (M.ofNat b)), toNat_app_opMul, ← M.evalNat1_def,
    ← M.evalNat1_def]
  exact (mul_le_mul' (evalNat1_opBool_le hC hA a) (evalNat1_opBool_le hC hA b)).trans_eq
    (one_mul 1)

@[simp, grind =]
theorem toNat_app_opAnd01_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 ↔ a ≠ 0 ∧ b ≠ 0 := by
  simp only [opAnd01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (opBool hC hA) (M.ofNat a)),
    ← M.ofNat_toNat (M.app (opBool hC hA) (M.ofNat b)), toNat_app_opMul, ← M.evalNat1_def,
    ← M.evalNat1_def, mul_eq_one_of_le_one (evalNat1_opBool_le hC hA a)
      (evalNat1_opBool_le hC hA b), evalNat1_opBool_eq_one_iff, evalNat1_opBool_eq_one_iff]

/-- Boolean disjunction `opOr01 a b = 1` iff `a ≠ 0 ∨ b ≠ 0`, else `0`. -/
noncomputable def opOr01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opBool hC hA)) (.app (.app (.val (opAdd hA)) CombTerm.v1) .here)).compile

/-- Upper bound `opOr01 a b ≤ 1`. -/
theorem toNat_app_opOr01_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat a)) (M.ofNat b)) ≤ 1 := by
  simp only [opOr01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
  rw [← M.evalNat1_def]
  exact evalNat1_opBool_le hC hA (a + b)

@[simp, grind =]
theorem toNat_app_opOr01_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 ↔ a ≠ 0 ∨ b ≠ 0 := by
  simp only [opOr01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
  rw [← M.evalNat1_def, evalNat1_opBool_eq_one_iff, ne_eq, add_eq_zero, not_and_or]

/-- Boolean implication `opImp01 a b = 1` iff `(a ≠ 0 → b ≠ 0)`, else `0`. -/
noncomputable def opImp01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opOr01 hC hA)) (.app (.val (opNot01 hC hA)) CombTerm.v1)) .here).compile

/-- Upper bound `opImp01 a b ≤ 1`. -/
theorem toNat_app_opImp01_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opImp01 hC hA) (M.ofNat a)) (M.ofNat b)) ≤ 1 := by
  simp only [opImp01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat a))]
  exact toNat_app_opOr01_le hC hA _ b

@[simp, grind =]
theorem toNat_app_opImp01_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opImp01 hC hA) (M.ofNat a)) (M.ofNat b)) = 1 ↔
      (a ≠ 0 → b ≠ 0) := by
  simp only [opImp01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (opNot01 hC hA) (M.ofNat a)), toNat_app_opOr01_eq_one_iff,
    ← M.evalNat1_def, ne_eq, evalNat1_opNot01_eq_zero_iff, not_not]
  tauto

/-- Conditional operator `opIte01 c a b` returning `a` when `c ≠ 0` and `b` when `c = 0`. -/
noncomputable def opIte01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let body : CombTerm M [.base, .base, .base] .base :=
    .app (.app (.val (opAdd hA))
      (.app (.app (.val (opMul hA)) (.app (.val (opBool hC hA)) CombTerm.v2)) CombTerm.v1))
      (.app (.app (.val (opMul hA)) (.app (.val (opNot01 hC hA)) CombTerm.v2)) .here)
  (((body.lam hC).lam hC).lam hC).compile

@[simp, grind =]
theorem toNat_app_opIte01_of_ne_zero {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) {c : M.natCarrier} (hc : c ≠ 0) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opIte01 hC hA) (M.ofNat c)) (M.ofNat a)) (M.ofNat b)) = a := by
  simp only [opIte01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2]
  have h1 : M.app (opBool hC hA) (M.ofNat c) = M.ofNat 1 :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, (evalNat1_opBool_eq_one_iff hC hA c).mpr hc,
      M.toNat_ofNat])
  have h0 : M.app (opNot01 hC hA) (M.ofNat c) = M.ofNat 0 :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, (evalNat1_opNot01_eq_zero_iff hC hA c).mpr hc,
      M.toNat_ofNat])
  rw [h1, h0, app_opMul, app_opMul, toNat_app_opAdd, one_mul, zero_mul, add_zero]

@[simp, grind =]
theorem toNat_app_opIte01_zero {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opIte01 hC hA) (M.ofNat 0)) (M.ofNat a)) (M.ofNat b)) = b := by
  simp only [opIte01, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2]
  have h0 : M.app (opBool hC hA) (M.ofNat 0) = M.ofNat 0 :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, (evalNat1_opBool_eq_zero_iff hC hA 0).mpr rfl,
      M.toNat_ofNat])
  have h1 : M.app (opNot01 hC hA) (M.ofNat 0) = M.ofNat 1 :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, (evalNat1_opNot01_eq_one_iff hC hA 0).mpr rfl,
      M.toNat_ofNat])
  rw [h0, h1, app_opMul, app_opMul, toNat_app_opAdd, zero_mul, one_mul, zero_add]

/-- Predecessor operator `opPred`: `0 ↦ 0` and `n + 1 ↦ n`. -/
noncomputable def opPred {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  M.app (M.app (opNatRec0 hA) (M.ofNat 0)) (combK hC .base .base)

@[simp, grind =]
theorem evalNat1_opPred_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.evalNat1 (opPred hC hA) 0 = 0 := by
  rw [M.evalNat1_def, opPred, eval_opNatRec0_zero, M.toNat_ofNat]

@[simp, grind =]
theorem evalNat1_opPred_succ {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (n : M.natCarrier) : M.evalNat1 (opPred hC hA) (n + 1) = n := by
  rw [M.evalNat1_def, opPred, eval_opNatRec0_succ, app_combK, M.toNat_ofNat]

/-- Truncated subtraction `opSub x y = ExpArith.subM x y`. -/
noncomputable def opSub {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  let step : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (combK hC (.base ⇒ .base) .base) (opPred hC hA)
  ((CombTerm.app (.app (.app (.val (opNatRec0 hA)) CombTerm.v1) (.val step)) .here).lam hC |>.lam
    hC).compile

@[simp, grind =]
theorem toNat_app_opSub_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.natCarrier) :
    M.toNat (M.app (M.app (opSub hC hA) (M.ofNat x)) (M.ofNat 0)) = x := by
  simp only [opSub, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, eval_opNatRec0_zero, M.toNat_ofNat]

@[simp, grind =]
theorem toNat_app_opSub_succ {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opSub hC hA) (M.ofNat x)) (M.ofNat (y + 1))) =
      M.evalNat1 (opPred hC hA)
        (M.toNat (M.app (M.app (opSub hC hA) (M.ofNat x)) (M.ofNat y))) := by
  simp only [opSub, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, eval_opNatRec0_succ, app_combK]
  rw [M.evalNat1_def, M.ofNat_toNat]

/-- Under `ModelsQFIA`, `opSub x y` coincides with truncated subtraction `ExpArith.subM x y`. -/
theorem toNat_app_opSub_eq_subM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opSub hC hA) (M.ofNat x)) (M.ofNat y)) = ExpArith.subM x y := by
  let subOp := M.app (opSub hC hA) (M.ofNat x)
  let chk := ((CombTerm.app (.app (.app (.val (opIte01 hC hA))
    (.app (.app (.val (opLeInd hA)) (.val (M.ofNat x))) .here))
    (.app (.app (.val (opEqInd hA)) (.app (.val subOp) .here)) (.val (M.ofNat 0))))
    (.app (.app (.val (opEqInd hA))
      (.app (.app (.val (opAdd hA)) (.app (.val subOp) .here)) .here))
      (.val (M.ofNat x)))).lam hC).compile
  have hchk : ∀ t, M.evalNat1 chk t ≤ 1 ∧
      (M.evalNat1 chk t = 1 ↔
        (x ≤ t → M.evalNat1 subOp t = 0) ∧ (t < x → M.evalNat1 subOp t + t = x)) := fun t ↦ by
    simp only [chk, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    have hsub_rw : M.app subOp (M.ofNat t) = M.ofNat (M.evalNat1 subOp t) := (M.ofNat_toNat _).symm
    by_cases hxt : x ≤ t
    · have hle1 : M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat t) = M.ofNat 1 :=
        M.toNat_inj.mp (by rw [(eval_opLeInd_eq_one_iff hA x t).mpr hxt, M.toNat_ofNat])
      rw [hle1, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.app subOp (M.ofNat t))) (M.ofNat 0)),
        ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) (M.ofNat x)),
        toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, hsub_rw, M.toNat_ofNat]
      refine ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ 0).trans ?_⟩
      exact ⟨fun h0 ↦ ⟨fun _ ↦ h0, fun hlt ↦ absurd hxt (not_le_of_gt hlt)⟩, fun h ↦ h.1 hxt⟩
    · have hle0 : M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat t) = M.ofNat 0 :=
        M.toNat_inj.mp (by
          rw [(eval_opLeInd_eq_zero_iff hA x t).mpr (not_le.mp hxt), M.toNat_ofNat])
      rw [hle0, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.app subOp (M.ofNat t))) (M.ofNat 0)),
        ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) (M.ofNat x)),
        toNat_app_opIte01_zero, hsub_rw, app_opAdd, M.toNat_ofNat]
      refine ⟨eval_opEqInd_le hA _ _, (eval_opEqInd_eq_one_iff hA _ x).trans ?_⟩
      exact ⟨fun hadd ↦ ⟨fun hle ↦ absurd hle hxt, fun _ ↦ hadd⟩, fun h ↦ h.2 (not_le.mp hxt)⟩
  have hall := hQF.ind_bool hC hA chk (fun t ↦ (hchk t).1)
    (fun t ↦ (x ≤ t → M.evalNat1 subOp t = 0) ∧ (t < x → M.evalNat1 subOp t + t = x))
    (fun t ↦ (hchk t).2)
    ⟨fun hle ↦ by rw [M.evalNat1_def, show subOp = M.app (opSub hC hA) (M.ofNat x) from rfl,
        toNat_app_opSub_zero]; exact le_antisymm hle zero_le,
      fun _ ↦ by rw [M.evalNat1_def, show subOp = M.app (opSub hC hA) (M.ofNat x) from rfl,
        toNat_app_opSub_zero, add_zero]⟩
    fun t ih ↦ by
      have hstep : M.evalNat1 subOp (t + 1) = M.evalNat1 (opPred hC hA) (M.evalNat1 subOp t) := by
        simp only [M.evalNat1_def, subOp, toNat_app_opSub_succ]
      refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · rcases lt_or_eq_of_le hle with hlt | rfl
        · rw [hstep, ih.1 (ExpArith.lt_add_one_iff.mp hlt), evalNat1_opPred_zero]
        · have hsub : M.evalNat1 subOp t + t = t + 1 := ih.2 (ExpArith.lt_add_one t)
          have h1 : M.evalNat1 subOp t = 1 :=
            ExpArith.add_right_cancel' (c := t) (by simpa [add_comm] using hsub)
          rw [hstep, h1, show (1 : M.natCarrier) = 0 + 1 from (zero_add 1).symm,
            evalNat1_opPred_succ]
      · have htx : t < x := lt_trans (ExpArith.lt_add_one t) hlt
        have hsum : M.evalNat1 subOp t + t = x := ih.2 htx
        have hpos : 0 < M.evalNat1 subOp t := by
          by_contra h0; have hz : M.evalNat1 subOp t = 0 := le_antisymm (not_lt.mp h0) zero_le
          rw [hz, zero_add] at hsum; exact not_lt_of_ge (hsum ▸ le_self_add) hlt
        obtain ⟨p, hp⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hpos))
        have hpred : M.evalNat1 (opPred hC hA) (M.evalNat1 subOp t) = p := by
          rw [hp, add_comm 1 p]; exact evalNat1_opPred_succ hC hA p
        rw [hstep, hpred]
        calc p + (t + 1) = (p + 1) + t := by ring
          _ = M.evalNat1 subOp t + t := by rw [add_comm 1 p] at hp; rw [hp]
          _ = x := hsum
  by_cases hxy : x ≤ y
  · change M.evalNat1 subOp y = ExpArith.subM x y
    rw [(hall y).1 hxy, ExpArith.subM_eq_zero_of_le hxy]
  · have hlt : y < x := not_le.mp hxy
    exact ((ExpArith.subM_eq_iff (le_of_lt hlt)).mpr
      ((add_comm y (M.evalNat1 subOp y)).trans ((hall y).2 hlt))).symm

/-- Maximum operator `opMax` on `M.natCarrier`. -/
noncomputable def opMax {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  ((CombTerm.app (.app (.app (.val (opIte01 hC hA))
    (.app (.app (.val (opLeInd hA)) CombTerm.v1) .here)) .here) CombTerm.v1).lam hC |>.lam
    hC).compile

@[simp, grind =]
theorem toNat_app_opMax {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opMax hC hA) (M.ofNat a)) (M.ofNat b)) = max a b := by
  simp only [opMax, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  by_cases hab : a ≤ b
  · have h1 : M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b) = M.ofNat 1 :=
      M.toNat_inj.mp (by rw [(eval_opLeInd_eq_one_iff hA a b).mpr hab, M.toNat_ofNat])
    rw [h1, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, max_eq_right hab]
  · have h0 : M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b) = M.ofNat 0 :=
      M.toNat_inj.mp (by rw [(eval_opLeInd_eq_zero_iff hA a b).mpr (not_le.mp hab), M.toNat_ofNat])
    rw [h0, toNat_app_opIte01_zero, max_eq_left (le_of_not_ge hab)]

/-- Minimum operator `opMin` on `M.natCarrier`. -/
noncomputable def opMin {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  ((CombTerm.app (.app (.app (.val (opIte01 hC hA))
    (.app (.app (.val (opLeInd hA)) CombTerm.v1) .here)) CombTerm.v1) .here).lam hC |>.lam
    hC).compile

@[simp, grind =]
theorem toNat_app_opMin {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (a b : M.natCarrier) :
    M.toNat (M.app (M.app (opMin hC hA) (M.ofNat a)) (M.ofNat b)) = min a b := by
  simp only [opMin, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  by_cases hab : a ≤ b
  · have h1 : M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b) = M.ofNat 1 :=
      M.toNat_inj.mp (by rw [(eval_opLeInd_eq_one_iff hA a b).mpr hab, M.toNat_ofNat])
    rw [h1, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, min_eq_left hab]
  · have h0 : M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b) = M.ofNat 0 :=
      M.toNat_inj.mp (by rw [(eval_opLeInd_eq_zero_iff hA a b).mpr (not_le.mp hab), M.toNat_ofNat])
    rw [h0, toNat_app_opIte01_zero, min_eq_right (le_of_not_ge hab)]

/-- Bounded least-zero search `opBddMin P n`: returns the least `t ≤ n` with `P t = 0`, or `n` if
no `t ≤ n` has `P t = 0`. -/
noncomputable def opBddMin {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let step : CombTerm M [.base ⇒ .base] (.base ⇒ .base ⇒ .base) :=
    CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.val (opIte01 hC hA))
        (.app (.val (opNot01 hC hA)) (.app CombTerm.v2 .here)))
        .here)
        (.app (.app (.val (opAdd hA)) CombTerm.v1) (.val (M.ofNat 1)))
  (CombTerm.lam hC (CombTerm.lam hC
    (.app (.app (.app (.val (opNatRec0 hA)) (.val (M.ofNat 0))) (.there step))
      .here))).compile

private theorem opBddMin_step_zero {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (P : M.carrier (.base ⇒ .base)) :
    M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat 0)) = 0 := by
  simp only [opBddMin, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, eval_opNatRec0_zero, M.toNat_ofNat]

private theorem opBddMin_step_succ {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (P : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
    M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat (k + 1))) =
      if M.evalNat1 P (M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat k))) = 0 then
        M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat k))
      else k + 1 := by
  classical
  set cur := M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat k))
  have hrec : M.app (M.app (opBddMin hC hA) P) (M.ofNat (k + 1)) =
      M.app (M.app (M.app (opIte01 hC hA)
        (M.app (opNot01 hC hA) (M.app P (M.ofNat cur)))) (M.ofNat cur)) (M.ofNat (k + 1)) := by
    simp only [opBddMin, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_there, eval_opNatRec0_succ,
      CombTerm.eval_v1, CombTerm.eval_v2]
    have hcur : M.app (M.app (M.app (opNatRec0 hA) (M.ofNat 0))
        ((CombTerm.lam hC (CombTerm.lam hC
          (.app (.app (.app (.val (opIte01 hC hA))
            (.app (.val (opNot01 hC hA)) (.app CombTerm.v2 .here))) .here)
            (.app (.app (.val (opAdd hA)) CombTerm.v1) (.val (M.ofNat 1)))))).eval
          ((P, PUnit.unit) : CombEnv M [.base ⇒ .base]))) (M.ofNat k) = M.ofNat cur := by
      refine M.toNat_inj.mp ?_
      simp only [cur, opBddMin, CombTerm.compile_lam, CombTerm.eval_lam, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_there, M.toNat_ofNat]
    rw [hcur, app_opAdd]
  rw [hrec]
  by_cases hP : M.evalNat1 P cur = 0
  · have hnot : M.app (opNot01 hC hA) (M.app P (M.ofNat cur)) = M.ofNat 1 :=
      M.toNat_inj.mp (by rw [← M.ofNat_toNat (M.app P (M.ofNat cur)), ← M.evalNat1_def,
        ← M.evalNat1_def, (evalNat1_opNot01_eq_one_iff hC hA _).mpr hP, M.toNat_ofNat])
    rw [hnot, toNat_app_opIte01_of_ne_zero hC hA one_ne_zero]; split_ifs; rfl
  · have hnot : M.app (opNot01 hC hA) (M.app P (M.ofNat cur)) = M.ofNat 0 :=
      M.toNat_inj.mp (by rw [← M.ofNat_toNat (M.app P (M.ofNat cur)), ← M.evalNat1_def,
        ← M.evalNat1_def, (evalNat1_opNot01_eq_zero_iff hC hA _).mpr hP, M.toNat_ofNat])
    rw [hnot, toNat_app_opIte01_zero]; split_ifs; rfl

/-- Specification of `opBddMin` under `ModelsQFIA`: `opBddMin P n ≤ n`, every `t < opBddMin P n`
has `P t ≠ 0`, `P (opBddMin P n) = 0 ↔ ∃ t ≤ n, P t = 0`, and if `P (opBddMin P n) ≠ 0` then
`opBddMin P n = n`. -/
theorem opBddMin_spec {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    let m := M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat n))
    m ≤ n ∧ (∀ t < m, M.evalNat1 P t ≠ 0) ∧
      (M.evalNat1 P m = 0 ↔ ∃ t ≤ n, M.evalNat1 P t = 0) ∧
      (M.evalNat1 P m ≠ 0 → m = n) := by
  let bFun := M.app (opBddMin hC hA) P
  let chk1 := ((CombTerm.app (.app (.val (opAnd01 hC hA))
    (.app (.app (.val (opLeInd hA)) (.app (.val bFun) .here)) .here))
    (.app (.app (.val (opOr01 hC hA))
      (.app (.val (opNot01 hC hA)) (.app (.val P) (.app (.val bFun) .here))))
      (.app (.app (.val (opEqInd hA)) (.app (.val bFun) .here)) .here))).lam hC).compile
  have hchk1 : ∀ k, M.evalNat1 chk1 k ≤ 1 ∧
      (M.evalNat1 chk1 k = 1 ↔ M.evalNat1 bFun k ≤ k ∧
        (M.evalNat1 P (M.evalNat1 bFun k) = 0 ∨ M.evalNat1 bFun k = k)) := fun k ↦ by
    simp only [chk1, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    have hb_rw : M.app bFun (M.ofNat k) = M.ofNat (M.evalNat1 bFun k) := (M.ofNat_toNat _).symm
    have hP_rw : M.app P (M.ofNat (M.evalNat1 bFun k)) =
        M.ofNat (M.evalNat1 P (M.evalNat1 bFun k)) := (M.ofNat_toNat _).symm
    rw [hb_rw, hP_rw, M.toNat_ofNat]
    set u1 := M.toNat (M.app (opNot01 hC hA) (M.ofNat (M.evalNat1 P (M.evalNat1 bFun k))))
    set u2 := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 bFun k))) (M.ofNat k))
    have hu1_rw : M.app (opNot01 hC hA) (M.ofNat (M.evalNat1 P (M.evalNat1 bFun k))) =
        M.ofNat u1 := (M.ofNat_toNat _).symm
    have hu2_rw : M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 bFun k))) (M.ofNat k) =
        M.ofNat u2 := (M.ofNat_toNat _).symm
    rw [hu1_rw, hu2_rw]
    set a := M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 bFun k))) (M.ofNat k))
    set b := M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat u1)) (M.ofNat u2))
    rw [show M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 bFun k))) (M.ofNat k) = M.ofNat a from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (opOr01 hC hA) (M.ofNat u1)) (M.ofNat u2) = M.ofNat b from
        (M.ofNat_toNat _).symm]
    refine ⟨toNat_app_opAnd01_le hC hA a b, (toNat_app_opAnd01_eq_one_iff hC hA a b).trans ?_⟩
    have ha_iff : a ≠ 0 ↔ M.evalNat1 bFun k ≤ k := by
      rw [ne_eq, show a = M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 bFun k)))
        (M.ofNat k)) from rfl, eval_opLeInd_eq_zero_iff, not_lt]
    have hb_iff : b ≠ 0 ↔ M.evalNat1 P (M.evalNat1 bFun k) = 0 ∨ M.evalNat1 bFun k = k := by
      have hle_b : b ≤ 1 := toNat_app_opOr01_le hC hA u1 u2
      have h0_iff : b ≠ 0 ↔ b = 1 :=
        ⟨fun hnz ↦ eq_one_of_le_one_of_ne_zero hle_b hnz, fun h1 ↦ h1 ▸ one_ne_zero⟩
      rw [h0_iff, show b = M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat u1)) (M.ofNat u2))
        from rfl, toNat_app_opOr01_eq_one_iff]
      refine or_congr ?_ ?_
      · rw [ne_eq, show u1 = M.evalNat1 (opNot01 hC hA) (M.evalNat1 P (M.evalNat1 bFun k))
          from rfl, evalNat1_opNot01_eq_zero_iff, not_not]
      · rw [ne_eq, show u2 = M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 bFun k)))
          (M.ofNat k)) from rfl, eval_opEqInd_eq_zero_iff, not_not]
    exact and_congr ha_iff hb_iff
  have hb1 : ∀ k, M.evalNat1 bFun k ≤ k ∧
      (M.evalNat1 P (M.evalNat1 bFun k) = 0 ∨ M.evalNat1 bFun k = k) :=
    hQF.ind_bool hC hA chk1 (fun k ↦ (hchk1 k).1)
      (fun k ↦ M.evalNat1 bFun k ≤ k ∧
        (M.evalNat1 P (M.evalNat1 bFun k) = 0 ∨ M.evalNat1 bFun k = k))
      (fun k ↦ (hchk1 k).2)
      ⟨by rw [M.evalNat1_def, show bFun = M.app (opBddMin hC hA) P from rfl,
        opBddMin_step_zero], Or.inr (by
        rw [M.evalNat1_def, show bFun = M.app (opBddMin hC hA) P from rfl, opBddMin_step_zero])⟩
      fun k ⟨ihle, _⟩ ↦ by
        have hsucc : M.evalNat1 bFun (k + 1) =
            if M.evalNat1 P (M.evalNat1 bFun k) = 0 then M.evalNat1 bFun k else k + 1 := by
          change M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat (k + 1))) = _
          exact opBddMin_step_succ hC hA P k
        rw [hsucc]; split_ifs with hP
        · exact ⟨le_trans ihle (le_of_lt (ExpArith.lt_add_one k)), Or.inl hP⟩
        · exact ⟨le_rfl, Or.inr rfl⟩
  have hmin : ∀ t : M.natCarrier, t < M.evalNat1 bFun n → M.evalNat1 P t ≠ 0 := fun t ↦ by
    let chk2 := ((CombTerm.app (.app (.val (opImp01 hC hA))
      (.app (.app (.val (opLeInd hA)) (.val (M.ofNat (t + 1)))) (.app (.val bFun) .here)))
      (.app (.val P) (.val (M.ofNat t)))).lam hC).compile
    have hchk2 : ∀ k, M.evalNat1 chk2 k ≤ 1 ∧
        (M.evalNat1 chk2 k = 1 ↔ (t < M.evalNat1 bFun k → M.evalNat1 P t ≠ 0)) := fun k ↦ by
      simp only [chk2, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here]
      rw [show M.app bFun (M.ofNat k) = M.ofNat (M.evalNat1 bFun k) from (M.ofNat_toNat _).symm,
        show M.app P (M.ofNat t) = M.ofNat (M.evalNat1 P t) from (M.ofNat_toNat _).symm,
        ← M.ofNat_toNat (M.app (M.app (opLeInd hA) (M.ofNat (t + 1))) _), M.toNat_ofNat]
      refine ⟨toNat_app_opImp01_le hC hA _ _, (toNat_app_opImp01_eq_one_iff hC hA _ _).trans ?_⟩
      rw [ne_eq, eval_opLeInd_eq_zero_iff, not_lt, ExpArith.add_one_le_iff, M.toNat_ofNat]
    exact hQF.ind_bool hC hA chk2 (fun k ↦ (hchk2 k).1)
      (fun k ↦ t < M.evalNat1 bFun k → M.evalNat1 P t ≠ 0) (fun k ↦ (hchk2 k).2)
      (fun hlt ↦ by
        rw [M.evalNat1_def, show bFun = M.app (opBddMin hC hA) P from rfl,
          opBddMin_step_zero] at hlt
        exact absurd hlt (not_lt_of_ge zero_le))
      (fun k ih hlt ↦ by
        have hsucc : M.evalNat1 bFun (k + 1) =
            if M.evalNat1 P (M.evalNat1 bFun k) = 0 then M.evalNat1 bFun k else k + 1 := by
          change M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat (k + 1))) = _
          exact opBddMin_step_succ hC hA P k
        rw [hsucc] at hlt; split_ifs at hlt with hP
        · exact ih hlt
        · have hbk : M.evalNat1 bFun k = k := (hb1 k).2.resolve_left hP
          rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hlt) with hltk | rfl
          · exact ih (hbk.symm ▸ hltk)
          · exact hbk ▸ hP) n
  obtain ⟨hle, hdisj⟩ := hb1 n
  refine ⟨hle, hmin, ⟨fun hP ↦ ⟨_, hle, hP⟩, fun ⟨t, htn, hPt⟩ ↦ ?_⟩,
    fun hne ↦ hdisj.resolve_left hne⟩
  by_contra hne
  have heq : M.evalNat1 bFun n = n := hdisj.resolve_left hne
  rcases lt_or_eq_of_le htn with hlt | rfl
  · exact hmin t (heq.symm ▸ hlt) hPt
  · change M.evalNat1 P (M.evalNat1 bFun t) ≠ 0 at hne
    rw [heq] at hne
    exact hne hPt

/-- Bounded existential indicator `opBddEx P n = 1` iff `∃ t ≤ n, P t = 0`, else `0`. -/
noncomputable def opBddEx {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opNot01 hC hA))
      (.app CombTerm.v1 (.app (.app (.val (opBddMin hC hA)) CombTerm.v1) .here))).compile

/-- Upper bound `opBddEx P n ≤ 1`. -/
theorem toNat_app_opBddEx_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddEx hC hA) P) (M.ofNat n)) ≤ 1 := by
  simp only [opBddEx, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app P (M.app (M.app (opBddMin hC hA) P) (M.ofNat n))), ← M.evalNat1_def]
  exact evalNat1_opNot01_le hC hA _

@[simp, grind =]
theorem toNat_app_opBddEx_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddEx hC hA) P) (M.ofNat n)) = 1 ↔
      ∃ t ≤ n, M.evalNat1 P t = 0 := by
  simp only [opBddEx, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat n)),
    ← M.ofNat_toNat (M.app P _), ← M.evalNat1_def, evalNat1_opNot01_eq_one_iff,
    ← M.evalNat1_def]
  exact (opBddMin_spec hC hA hQF P n).2.2.1

@[simp, grind =]
theorem toNat_app_opBddEx_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddEx hC hA) P) (M.ofNat n)) = 0 ↔
      ∀ t ≤ n, M.evalNat1 P t ≠ 0 := by
  have hiff := toNat_app_opBddEx_eq_one_iff hC hA hQF P n
  have hle := toNat_app_opBddEx_le hC hA P n
  exact ⟨fun h0 t ht hPt ↦ zero_ne_one (h0.symm.trans (hiff.mpr ⟨t, ht, hPt⟩)),
    fun hno ↦ eq_zero_of_le_one_of_ne_one hle (mt hiff.mp fun ⟨t, ht, hPt⟩ ↦ hno t ht hPt)⟩

/-- Bounded universal indicator `opBddAll P n = 1` iff `∀ t ≤ n, P t = 0`, else `0`. -/
noncomputable def opBddAll {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let negP : CombTerm M [.base ⇒ .base] (.base ⇒ .base) :=
    CombTerm.lam hC (.app (.val (opNot01 hC hA)) (.app CombTerm.v1 .here))
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.val (opNot01 hC hA)) (.app (.app (.val (opBddEx hC hA)) (.there negP)) .here)).compile

/-- Upper bound `opBddAll P n ≤ 1`. -/
theorem toNat_app_opBddAll_le {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddAll hC hA) P) (M.ofNat n)) ≤ 1 := by
  simp only [opBddAll, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_there]
  rw [← M.ofNat_toNat (M.app (M.app (opBddEx hC hA) _) (M.ofNat n)), ← M.evalNat1_def]
  exact evalNat1_opNot01_le hC hA _

@[simp, grind =]
theorem toNat_app_opBddAll_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddAll hC hA) P) (M.ofNat n)) = 1 ↔
      ∀ t ≤ n, M.evalNat1 P t = 0 := by
  simp only [opBddAll, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_there]
  rw [← M.ofNat_toNat (M.app (M.app (opBddEx hC hA) _) (M.ofNat n)), ← M.evalNat1_def,
    evalNat1_opNot01_eq_one_iff, toNat_app_opBddEx_eq_zero_iff hC hA hQF]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  simp only [M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app P (M.ofNat t)), ← M.evalNat1_def, ← M.evalNat1_def, ne_eq,
    evalNat1_opNot01_eq_zero_iff, M.toNat_ofNat, not_not]

@[simp, grind =]
theorem toNat_app_opBddAll_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) (P : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
    M.toNat (M.app (M.app (opBddAll hC hA) P) (M.ofNat n)) = 0 ↔
      ∃ t ≤ n, M.evalNat1 P t ≠ 0 := by
  have hiff := toNat_app_opBddAll_eq_one_iff hC hA hQF P n
  have hle := toNat_app_opBddAll_le hC hA P n
  exact ⟨fun h0 ↦ by_contra fun hno ↦ by
      push Not at hno; exact zero_ne_one (h0.symm.trans (hiff.mpr hno)),
    fun ⟨t, ht, hPt⟩ ↦ eq_zero_of_le_one_of_ne_one hle fun h1 ↦ hPt (hiff.mp h1 t ht)⟩

/-- Modulo-$2$ parity operator `opMod2`: `0 ↦ 0`, `n + 1 ↦ 1 - opMod2 n`. -/
noncomputable def opMod2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  let step : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (combK hC (.base ⇒ .base) .base) (opNot01 hC hA)
  M.app (M.app (opNatRec0 hA) (M.ofNat 0)) step

/-- Quotient-by-$2$ operator `opDiv2`: `0 ↦ 0`, `n + 1 ↦ opDiv2 n + opMod2 n`. -/
noncomputable def opDiv2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  let step : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (opAdd hA)) .here) (.app (.val (opMod2 hC hA)) CombTerm.v1)).compile
  M.app (M.app (opNatRec0 hA) (M.ofNat 0)) step

/-- Specification of `opDiv2` and `opMod2` under `ModelsQFIA`, matching `ExpArith.divM n 2` and
`ExpArith.modM n 2`. -/
theorem div2_mod2_spec {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (n : M.natCarrier) :
    2 * M.evalNat1 (opDiv2 hC hA) n + M.evalNat1 (opMod2 hC hA) n = n ∧
      M.evalNat1 (opMod2 hC hA) n < 2 ∧
      M.evalNat1 (opDiv2 hC hA) n = ExpArith.divM n 2 ∧
      M.evalNat1 (opMod2 hC hA) n = ExpArith.modM n 2 := by
  let modOp := opMod2 hC hA
  let divOp := opDiv2 hC hA
  let chk := (CombTerm.lam hC <|
    .app (.app (.val (opAnd01 hC hA))
      (.app (.app (.val (opEqInd hA))
        (.app (.app (.val (opAdd hA)) (.app (.app (.val (opMul hA)) (.val (M.ofNat 2)))
          (.app (.val divOp) .here))) (.app (.val modOp) .here))) .here))
      (.app (.app (.val (opLeInd hA)) (.app (.val modOp) .here)) (.val (M.ofNat 1)))).compile
  have hchk : ∀ k, M.evalNat1 chk k ≤ 1 ∧
      (M.evalNat1 chk k = 1 ↔
        2 * M.evalNat1 divOp k + M.evalNat1 modOp k = k ∧ M.evalNat1 modOp k ≤ 1) := fun k ↦ by
    simp only [chk, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    have hd_rw : M.app divOp (M.ofNat k) = M.ofNat (M.evalNat1 divOp k) := (M.ofNat_toNat _).symm
    have hm_rw : M.app modOp (M.ofNat k) = M.ofNat (M.evalNat1 modOp k) := (M.ofNat_toNat _).symm
    rw [hd_rw, hm_rw, app_opMul, app_opAdd, M.toNat_ofNat]
    set u1 := M.toNat (M.app (M.app (opEqInd hA)
      (M.ofNat (2 * M.evalNat1 divOp k + M.evalNat1 modOp k))) (M.ofNat k))
    set u2 := M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 modOp k))) (M.ofNat 1))
    rw [show M.app (M.app (opEqInd hA) (M.ofNat (2 * M.evalNat1 divOp k + M.evalNat1 modOp k)))
        (M.ofNat k) = M.ofNat u1 from (M.ofNat_toNat _).symm,
      show M.app (M.app (opLeInd hA) (M.ofNat (M.evalNat1 modOp k))) (M.ofNat 1) =
        M.ofNat u2 from (M.ofNat_toNat _).symm]
    refine ⟨toNat_app_opAnd01_le hC hA u1 u2, (toNat_app_opAnd01_eq_one_iff hC hA u1 u2).trans ?_⟩
    rw [ne_eq, ne_eq, show u1 = M.toNat (M.app (M.app (opEqInd hA) _) (M.ofNat k)) from rfl,
      show u2 = M.toNat (M.app (M.app (opLeInd hA) _) (M.ofNat 1)) from rfl,
      eval_opEqInd_eq_zero_iff, eval_opLeInd_eq_zero_iff, not_not, not_lt, M.toNat_ofNat]
  have hall := hQF.ind_bool hC hA chk (fun k ↦ (hchk k).1)
    (fun k ↦ 2 * M.evalNat1 divOp k + M.evalNat1 modOp k = k ∧ M.evalNat1 modOp k ≤ 1)
    (fun k ↦ (hchk k).2)
    ⟨by simp only [M.evalNat1_def, divOp, modOp, opDiv2, opMod2, eval_opNatRec0_zero,
        M.toNat_ofNat]; ring,
     by
       simp only [M.evalNat1_def, modOp, opMod2, eval_opNatRec0_zero, M.toNat_ofNat]
       exact zero_le⟩
    fun k ⟨hsum, hle⟩ ↦ by
      have hm_succ : M.evalNat1 modOp (k + 1) =
          M.evalNat1 (opNot01 hC hA) (M.evalNat1 modOp k) := by
        simp only [modOp, opMod2, M.evalNat1_def, eval_opNatRec0_succ, app_combK, M.ofNat_toNat]
      have hd_succ : M.evalNat1 divOp (k + 1) =
          M.evalNat1 divOp k + M.evalNat1 modOp k := by
        change M.toNat (M.app (opDiv2 hC hA) (M.ofNat (k + 1))) = _
        rw [opDiv2, eval_opNatRec0_succ]
        simp only [CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
          CombTerm.eval_v1]
        have hrec_rw : M.app (M.app (M.app (opNatRec0 hA) (M.ofNat 0))
            (CombTerm.lam hC (CombTerm.lam hC (.app (.app (.val (opAdd hA)) .here)
              (.app (.val (opMod2 hC hA)) CombTerm.v1)))).compile) (M.ofNat k) =
            M.ofNat (M.evalNat1 divOp k) := by
          rw [M.evalNat1_def]; exact (M.ofNat_toNat _).symm
        have hm_rw' : M.app (opMod2 hC hA) (M.ofNat k) = M.ofNat (M.evalNat1 modOp k) := by
          rw [M.evalNat1_def]; exact (M.ofNat_toNat _).symm
        rw [hrec_rw, hm_rw', toNat_app_opAdd]
      rw [hm_succ, hd_succ]
      by_cases hm0 : M.evalNat1 modOp k = 0
      · have hm1 : M.evalNat1 (opNot01 hC hA) (M.evalNat1 modOp k) = 1 :=
          (evalNat1_opNot01_eq_one_iff hC hA _).mpr hm0
        rw [hm1, hm0, add_zero]
        exact ⟨by simpa [hm0] using hsum, le_rfl⟩
      · have hm1 : M.evalNat1 modOp k = 1 := eq_one_of_le_one_of_ne_zero hle hm0
        have hnz : M.evalNat1 (opNot01 hC hA) (M.evalNat1 modOp k) = 0 :=
          (evalNat1_opNot01_eq_zero_iff hC hA _).mpr hm0
        rw [hnz, hm1]
        refine ⟨?_, zero_le⟩
        calc 2 * (M.evalNat1 divOp k + 1) + 0
            = (2 * M.evalNat1 divOp k + 1) + 1 := by ring
          _ = (2 * M.evalNat1 divOp k + M.evalNat1 modOp k) + 1 := by rw [hm1]
          _ = k + 1 := by rw [hsum]
  obtain ⟨hsum, hle⟩ := hall n
  have hlt : M.evalNat1 (opMod2 hC hA) n < 2 := by
    rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one_iff.mpr hle
  obtain ⟨hd, hm⟩ := ExpArith.divM_eq_and_modM_eq hsum.symm hlt
  exact ⟨hsum, hlt, hd.symm, hm.symm⟩

@[simp, grind =]
theorem evalNat1_opDiv2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (n : M.natCarrier) :
    M.evalNat1 (opDiv2 hC hA) n = ExpArith.divM n 2 :=
  (div2_mod2_spec hC hA hQF n).2.2.1

@[simp, grind =]
theorem evalNat1_opMod2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (n : M.natCarrier) :
    M.evalNat1 (opMod2 hC hA) n = ExpArith.modM n 2 :=
  (div2_mod2_spec hC hA hQF n).2.2.2

/-- Internal Euclidean division operator `opDivM a b = ExpArith.divM a b` (for `b > 0`). -/
noncomputable def opDivM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  let pred : CombTerm M [.base, .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opLeInd hA))
        (.app (.app (.val (opAdd hA)) CombTerm.v2) (.val (M.ofNat 1))))
        (.app (.app (.val (opMul hA)) CombTerm.v1)
          (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opBddMin hC hA)) pred) CombTerm.v1).compile

/-- Internal Euclidean remainder operator `opModM a b = ExpArith.modM a b` (for `b > 0`). -/
noncomputable def opModM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opSub hC hA)) CombTerm.v1)
      (.app (.app (.val (opMul hA)) .here)
        (.app (.app (.val (opDivM hC hA)) CombTerm.v1) .here))).compile

/-- Uniqueness characterization of `opDivM` and `opModM` whenever `a = b * q + r` with `r < b`.
-/
theorem opDivM_eq_and_opModM_eq {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {a b q r : M.natCarrier} (heq : a = b * q + r) (hr : r < b) :
    M.toNat (M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b)) = q ∧
      M.toNat (M.app (M.app (opModM hC hA) (M.ofNat a)) (M.ofNat b)) = r := by
  have hb_pos : 0 < b := lt_of_le_of_lt zero_le hr
  have hqb : q ≤ a := by
    have hb1 : (1 : M.natCarrier) ≤ b := one_le_of_ne_zero (ne_of_gt hb_pos)
    calc q = 1 * q := (one_mul q).symm
      _ ≤ b * q := mul_le_mul_of_nonneg_right hb1 zero_le
      _ ≤ b * q + r := le_self_add
      _ = a := heq.symm
  let predTerm : CombTerm M [.base, .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opLeInd hA))
        (.app (.app (.val (opAdd hA)) CombTerm.v2) (.val (M.ofNat 1))))
        (.app (.app (.val (opMul hA)) CombTerm.v1)
          (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))
  let P := predTerm.eval (M.ofNat b, M.ofNat a, (PUnit.unit : CombEnv M []))
  have hP_iff : ∀ t, M.evalNat1 P t = 0 ↔ a + 1 ≤ b * (t + 1) := fun t ↦ by
    simp only [P, predTerm, M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opAdd, app_opMul]
    rw [← M.ofNat_toNat (M.app (M.app (opLeInd hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff, ne_eq]
    have hle1 : M.toNat (M.app (M.app (opLeInd hA) (M.ofNat (a + 1))) (M.ofNat (b * (t + 1)))) ≤
        1 := eval_opLeInd_le hA _ _
    constructor
    · intro hnz
      exact (eval_opLeInd_eq_one_iff hA (a + 1) (b * (t + 1))).mp
        (eq_one_of_le_one_of_ne_zero hle1 hnz)
    · intro hle h0
      rw [(eval_opLeInd_eq_one_iff hA (a + 1) (b * (t + 1))).mpr hle] at h0
      exact one_ne_zero h0
  have hqP : M.evalNat1 P q = 0 := (hP_iff q).mpr (ExpArith.add_one_le_iff.mpr (by
    rw [heq, mul_add, mul_one]; exact add_lt_add_right hr (b * q)))
  have hminP : ∀ t < q, M.evalNat1 P t ≠ 0 := fun t ht hPt ↦ by
    have hlt : b * (t + 1) ≤ a := by
      calc b * (t + 1) ≤ b * q :=
            mul_le_mul_of_nonneg_left (ExpArith.add_one_le_iff.mpr ht) zero_le
        _ ≤ b * q + r := le_self_add
        _ = a := heq.symm
    exact not_le_of_gt (ExpArith.lt_add_one a) (le_trans ((hP_iff t).mp hPt) hlt)
  obtain ⟨hm_le, hm_min, hm_iff, _⟩ := opBddMin_spec hC hA hQF P a
  have hm_P : M.evalNat1 P (M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat a))) = 0 :=
    hm_iff.mpr ⟨q, hqb, hqP⟩
  have hdiv_eq : M.toNat (M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b)) = q := by
    have hev : M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b) =
        M.app (M.app (opBddMin hC hA) P) (M.ofNat a) := by
      simp only [opDivM, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_v1]; rfl
    rw [hev]
    rcases lt_trichotomy (M.toNat (M.app (M.app (opBddMin hC hA) P) (M.ofNat a))) q with
      hlt | heq' | hgt
    · exact absurd hm_P (hminP _ hlt)
    · exact heq'
    · exact absurd hqP (hm_min q hgt)
  refine ⟨hdiv_eq, ?_⟩
  simp only [opModM, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  rw [← M.ofNat_toNat (M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b)), hdiv_eq, app_opMul,
    toNat_app_opSub_eq_subM hC hA hQF]
  exact (ExpArith.subM_eq_iff (by rw [heq]; exact le_self_add)).mpr heq.symm

/-- Agreement of `opDivM` with `ExpArith.divM` for positive divisors in models of
$\mathsf{I}\Sigma^0_0$. -/
theorem toNat_app_opDivM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {a b : M.natCarrier} (hb : 0 < b) :
    M.toNat (M.app (M.app (opDivM hC hA) (M.ofNat a)) (M.ofNat b)) = ExpArith.divM a b :=
  (opDivM_eq_and_opModM_eq hC hA hQF (ExpArith.mul_divM_add_modM hI0 hb).symm
    (ExpArith.modM_lt hI0 hb)).1

/-- Agreement of `opModM` with `ExpArith.modM` for positive divisors in models of
$\mathsf{I}\Sigma^0_0$. -/
theorem toNat_app_opModM {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {a b : M.natCarrier} (hb : 0 < b) :
    M.toNat (M.app (M.app (opModM hC hA) (M.ofNat a)) (M.ofNat b)) = ExpArith.modM a b :=
  (opDivM_eq_and_opModM_eq hC hA hQF (ExpArith.mul_divM_add_modM hI0 hb).symm
    (ExpArith.modM_lt hI0 hb)).2

/-- Internal Cantor pairing operator `opMPair x y = ExpArith.mPair x y`. -/
noncomputable def opMPair {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) :=
  let sumXY : CombTerm M [.base, .base] .base := .app (.app (.val (opAdd hA)) CombTerm.v1) .here
  let tri : CombTerm M [.base, .base] .base :=
    .app (.app (.val (opMul hA)) sumXY) (.app (.app (.val (opAdd hA)) sumXY) (.val (M.ofNat 1)))
  (CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opAdd hA)) (.app (.val (opDiv2 hC hA)) tri)) .here).compile

@[simp, grind =]
theorem toNat_app_opMPair {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opMPair hC hA) (M.ofNat x)) (M.ofNat y)) = ExpArith.mPair x y := by
  simp only [opMPair, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, app_opAdd, app_opMul]
  have hdiv : M.app (opDiv2 hC hA) (M.ofNat ((x + y) * (x + y + 1))) =
      M.ofNat (ExpArith.divM ((x + y) * (x + y + 1)) 2) :=
    M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opDiv2 hC hA hQF, M.toNat_ofNat])
  rw [hdiv, toNat_app_opAdd]; rfl

/-- Internal first Cantor projection `opMUnpair1 p = ExpArith.mUnpair1 p`. -/
noncomputable def opMUnpair1 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  let hasY : CombTerm M [.base, .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA)) (.app (.app (.val (opEqInd hA))
      (.app (.app (.val (opMPair hC hA)) CombTerm.v1) .here)) CombTerm.v2)
  let predX : CombTerm M [.base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opBddEx hC hA)) hasY) CombTerm.v1)
  (CombTerm.lam hC <| .app (.app (.val (opBddMin hC hA)) predX) .here).compile

/-- Internal second Cantor projection `opMUnpair2 p = ExpArith.mUnpair2 p`. -/
noncomputable def opMUnpair2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base) :=
  let predY : CombTerm M [.base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA)) (.app (.app (.val (opEqInd hA))
      (.app (.app (.val (opMPair hC hA)) (.app (.val (opMUnpair1 hC hA)) CombTerm.v1)) .here))
      CombTerm.v1)
  (CombTerm.lam hC <| .app (.app (.val (opBddMin hC hA)) predY) .here).compile

/-- Correctness of `opMUnpair1` against `ExpArith.mUnpair1` under `ModelsQFIA` and
$\mathsf{I}\Sigma^0_0$. -/
theorem evalNat1_opMUnpair1 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (p : M.natCarrier) :
    M.evalNat1 (opMUnpair1 hC hA) p = ExpArith.mUnpair1 p := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := ExpArith.exists_mPair_eq hI0 p
  let hasY : CombTerm M [.base, .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA)) (.app (.app (.val (opEqInd hA))
      (.app (.app (.val (opMPair hC hA)) CombTerm.v1) .here)) CombTerm.v2)
  let predX := (CombTerm.lam hC <| .app (.val (opNot01 hC hA))
    (.app (.app (.val (opBddEx hC hA)) hasY) CombTerm.v1)).eval
    ((M.ofNat p, PUnit.unit) : CombEnv M [.base])
  have hpred : ∀ x, M.evalNat1 predX x = 0 ↔ ∃ y ≤ p, ExpArith.mPair x y = p := fun x ↦ by
    simp only [predX, M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app (M.app (opBddEx hC hA) _) (M.ofNat p)), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff, ne_eq]
    have hle := toNat_app_opBddEx_le hC hA
      (hasY.eval ((M.ofNat x, M.ofNat p, PUnit.unit) : CombEnv M [.base, .base])) p
    have h1 := toNat_app_opBddEx_eq_one_iff hC hA hQF
      (hasY.eval ((M.ofNat x, M.ofNat p, PUnit.unit) : CombEnv M [.base, .base])) p
    have h0_iff : ∀ a : M.natCarrier, a ≤ 1 → (a ≠ 0 ↔ a = 1) := fun a ha ↦
      ⟨fun hnz ↦ eq_one_of_le_one_of_ne_zero ha hnz, fun h1' ↦ h1' ▸ one_ne_zero⟩
    change (M.toNat _ ≠ 0 ↔ ∃ y ≤ p, ExpArith.mPair x y = p)
    rw [h0_iff _ hle, h1]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    simp only [hasY, M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2]
    rw [← M.ofNat_toNat (M.app (M.app (opMPair hC hA) _) _), toNat_app_opMPair hC hA hQF,
      ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff, ne_eq]
    have hle' := eval_opEqInd_le hA (ExpArith.mPair x y) p
    change (M.toNat _ ≠ 0 ↔ _)
    rw [h0_iff _ hle', eval_opEqInd_eq_one_iff]
  have hev : M.evalNat1 (opMUnpair1 hC hA) p =
      M.toNat (M.app (M.app (opBddMin hC hA) predX) (M.ofNat p)) := by
    simp only [opMUnpair1, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here]; rfl
  rw [hev]
  obtain ⟨_, _, hm_iff, _⟩ := opBddMin_spec hC hA hQF predX p
  have hxy : ∃ y ≤ p,
      ExpArith.mPair (M.toNat (M.app (M.app (opBddMin hC hA) predX) (M.ofNat p))) y = p :=
    (hpred _).mp (hm_iff.mpr ⟨x₀, hx₀, (hpred x₀).mpr ⟨y₀, hy₀, hxy₀⟩⟩)
  obtain ⟨y, _, hpair⟩ := hxy
  have hx_eq := (ExpArith.mPair_injective hI0 (hpair.trans hxy₀.symm)).1
  exact hx_eq.trans ((ExpArith.mUnpair1_mPair hI0 x₀ y₀).symm.trans
    (congrArg ExpArith.mUnpair1 hxy₀))

/-- Correctness of `opMUnpair2` against `ExpArith.mUnpair2` under `ModelsQFIA` and
$\mathsf{I}\Sigma^0_0$. -/
theorem evalNat1_opMUnpair2 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (p : M.natCarrier) :
    M.evalNat1 (opMUnpair2 hC hA) p = ExpArith.mUnpair2 p := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := ExpArith.exists_mPair_eq hI0 p
  let predY := (CombTerm.lam hC <| .app (.val (opNot01 hC hA)) (.app (.app (.val (opEqInd hA))
    (.app (.app (.val (opMPair hC hA)) (.app (.val (opMUnpair1 hC hA)) CombTerm.v1)) .here))
    CombTerm.v1)).eval ((M.ofNat p, PUnit.unit) : CombEnv M [.base])
  have hpred : ∀ y, M.evalNat1 predY y = 0 ↔
      ExpArith.mPair (ExpArith.mUnpair1 p) y = p := fun y ↦ by
    simp only [predY, M.evalNat1_def, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app (opMUnpair1 hC hA) (M.ofNat p)), ← M.evalNat1_def,
      evalNat1_opMUnpair1 hC hA hQF hI0, ← M.ofNat_toNat (M.app (M.app (opMPair hC hA) _) _),
      toNat_app_opMPair hC hA hQF, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _),
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff, ne_eq]
    have hle' := eval_opEqInd_le hA (ExpArith.mPair (ExpArith.mUnpair1 p) y) p
    constructor
    · intro hnz
      exact (eval_opEqInd_eq_one_iff hA _ _).mp (eq_one_of_le_one_of_ne_zero hle' hnz)
    · intro hpeq h0
      rw [(eval_opEqInd_eq_one_iff hA _ _).mpr hpeq] at h0
      exact one_ne_zero h0
  have hev : M.evalNat1 (opMUnpair2 hC hA) p =
      M.toNat (M.app (M.app (opBddMin hC hA) predY) (M.ofNat p)) := by
    simp only [opMUnpair2, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here]; rfl
  rw [hev]
  obtain ⟨_, _, hm_iff, _⟩ := opBddMin_spec hC hA hQF predY p
  have hx0' : ExpArith.mUnpair1 p = x₀ := by rw [← hxy₀, ExpArith.mUnpair1_mPair hI0]
  have hy := (hpred _).mp (hm_iff.mpr ⟨y₀, hy₀, (hpred y₀).mpr (by rw [hx0', hxy₀])⟩)
  rw [hx0'] at hy
  obtain ⟨_, hyeq⟩ := ExpArith.mPair_injective hI0 (hy.trans hxy₀.symm)
  exact hyeq.trans ((ExpArith.mUnpair2_mPair hI0 x₀ y₀).symm.trans
    (congrArg ExpArith.mUnpair2 hxy₀))

/-- Base-$2^K$ sequence indexing operator `opSeqAt K c i = ExpArith.seqAt K c i`. -/
noncomputable def opSeqAt {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let expKI : CombTerm M [.base, .base, .base] .base :=
    .app (.val (opExp2 hA)) (.app (.app (.val (opMul hA)) CombTerm.v2) .here)
  let expK : CombTerm M [.base, .base, .base] .base :=
    .app (.val (opExp2 hA)) CombTerm.v2
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opModM hC hA))
      (.app (.app (.val (opDivM hC hA)) CombTerm.v1) expKI)) expK).compile

/-- Agreement of `opSeqAt` with `ExpArith.seqAt` under `ModelsQFIA` and $\mathsf{I}\Sigma^0_0$. -/
theorem toNat_app_opSeqAt {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (K c i : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opSeqAt hC hA) (M.ofNat K)) (M.ofNat c)) (M.ofNat i)) =
      ExpArith.seqAt K c i := by
  simp only [opSeqAt, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opMul, app_opExp2]
  rw [← M.ofNat_toNat (M.app (M.app (opDivM hC hA) (M.ofNat c)) _),
    toNat_app_opDivM hC hA hQF hI0 (ExpArith.exp2_pos _),
    toNat_app_opModM hC hA hQF hI0 (ExpArith.exp2_pos _)]
  rfl

/-- Base-$2^K$ sequence prefix operator `opSeqPrefix K c t = ExpArith.seqPrefix K c t`. -/
noncomputable def opSeqPrefix {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base ⇒ .base) :=
  let expKT : CombTerm M [.base, .base, .base] .base :=
    .app (.val (opExp2 hA)) (.app (.app (.val (opMul hA)) CombTerm.v2) .here)
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opModM hC hA)) CombTerm.v1) expKT).compile

/-- Agreement of `opSeqPrefix` with `ExpArith.seqPrefix` under `ModelsQFIA` and
$\mathsf{I}\Sigma^0_0$. -/
theorem toNat_app_opSeqPrefix {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (K c t : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opSeqPrefix hC hA) (M.ofNat K)) (M.ofNat c)) (M.ofNat t)) =
      ExpArith.seqPrefix K c t := by
  simp only [opSeqPrefix, CombTerm.compile_lam3, CombTerm.eval_app,
    CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v2, app_opMul,
    app_opExp2]
  exact toNat_app_opModM hC hA hQF hI0 (ExpArith.exp2_pos _)
end ArithOperators
section KohlenbachProp39
/-- Over `HasCombinators`, `HasArithOps`, and `ModelsQFAC10`, $(\exists^2)$ implies $(\mu_0)$
(Kohlenbach Proposition 3.9). -/
theorem modelsMu0_of_modelsExists2 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hAC : M.ModelsQFAC10) (hE2 : M.ModelsExists2) : M.ModelsMu0 := by
  obtain ⟨E, hE_le, hE_zero⟩ := hE2
  let P : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (opMul hA)) (.app (.val (opNot01 hC hA)) (.app (.val E) CombTerm.v1)))
        (.app (.val (opBool hC hA)) (.app CombTerm.v1 .here))).compile
  have hP_iff : ∀ f n, M.evalNat1 (M.app P f) n = 0 ↔
      (M.evalApp2 E f = 0 → M.evalNat1 f n = 0) := fun f n ↦ by
    simp only [P, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1]
    rw [← M.ofNat_toNat (M.app E f), ← M.ofNat_toNat (M.app f (M.ofNat n)),
      ← M.ofNat_toNat (M.app (opNot01 hC hA) _), ← M.ofNat_toNat (M.app (opBool hC hA) _),
      toNat_app_opMul, ← M.evalNat1_def, ← M.evalNat1_def, ← M.evalApp2_def, ← M.evalNat1_def,
      mul_eq_zero_of_le_one (evalNat1_opNot01_le hC hA _) (evalNat1_opBool_le hC hA _),
      evalNat1_opNot01_eq_zero_iff, evalNat1_opBool_eq_zero_iff, M.toNat_ofNat]
    tauto
  obtain ⟨μ₀, hμ₀⟩ := hAC P fun f ↦ by
    by_cases hEf : M.evalApp2 E f = 0
    · obtain ⟨n, hn⟩ := (hE_zero f).mp hEf
      exact ⟨n, (hP_iff f n).mpr fun _ ↦ hn⟩
    · exact ⟨0, (hP_iff f 0).mpr fun h0 ↦ absurd h0 hEf⟩
  refine ⟨μ₀, fun f hf ↦ ?_⟩
  exact (hP_iff f (M.evalApp2 μ₀ f)).mp (hμ₀ f) ((hE_zero f).mpr hf)

/-- Over `HasCombinators`, `HasArithOps`, and `ModelsQFIA`, $(\mu_0)$ implies Feferman's $(\mu)$
via bounded primitive-recursive search below $\mu_0(f)$. -/
theorem modelsMu_of_modelsMu0 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (hμ₀ : M.ModelsMu0) : M.ModelsMu := by
  obtain ⟨μ₀, hμ₀⟩ := hμ₀
  let μ := (CombTerm.lam hC <|
    .app (.app (.val (opBddMin hC hA)) .here) (.app (.val μ₀) .here)).compile
  refine ⟨μ, fun f hf ↦ ?_⟩
  have hμ₀_zero : M.evalNat1 f (M.evalApp2 μ₀ f) = 0 := hμ₀ f hf
  have hev : M.evalApp2 μ f =
      M.toNat (M.app (M.app (opBddMin hC hA) f) (M.ofNat (M.evalApp2 μ₀ f))) := by
    simp only [μ, M.evalApp2_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, M.ofNat_toNat]
  rw [hev]
  obtain ⟨_, hmin, hiff, _⟩ := opBddMin_spec hC hA hQF f (M.evalApp2 μ₀ f)
  exact ⟨hiff.mpr ⟨M.evalApp2 μ₀ f, le_rfl, hμ₀_zero⟩, hmin⟩

/-- Over `IsRCA0Omega`, $(\exists^2) \leftrightarrow (\mu_0)$. -/
theorem IsRCA0Omega.modelsExists2_iff_modelsMu0 {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ M.ModelsMu0 := by
  obtain ⟨hC, hA, _, hAC10, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact ⟨modelsMu0_of_modelsExists2 hC hA hAC10, ModelsMu0.modelsExists2 hC hA⟩

/-- Over `IsRCA0Omega`, $(\mu_0) \leftrightarrow (\mu)$. -/
theorem IsRCA0Omega.modelsMu0_iff_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsMu0 ↔ M.ModelsMu := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact ⟨modelsMu_of_modelsMu0 hC hA hQF, ModelsMu.modelsMu0⟩

/-- Over `IsRCA0Omega`, $(\exists^2) \leftrightarrow (\mu)$. -/
theorem IsRCA0Omega.modelsExists2_iff_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ M.ModelsMu :=
  hRCA.modelsExists2_iff_modelsMu0.trans hRCA.modelsMu0_iff_modelsMu

/-- Over `IsRCA0Omega`, $(\exists^2)$, $(\mu_0)$, and $(\mu)$ are pairwise equivalent
(Kohlenbach Proposition 3.9). -/
theorem IsRCA0Omega.modelsExists2_tfae_modelsMu {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2, M.ModelsMu0, M.ModelsMu] := by
  tfae_have 1 ↔ 2 := hRCA.modelsExists2_iff_modelsMu0
  tfae_have 2 ↔ 3 := hRCA.modelsMu0_iff_modelsMu
  tfae_finish
end KohlenbachProp39
end TypeStructure
