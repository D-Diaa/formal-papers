module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Pairing
import Mathlib.Order.WellFounded

/-!
# Proof-Theoretic $\Pi^0_1$ Reducibility and Second-Order $\Delta^1_2$-Comprehension

This module develops pure object-level $\Pi^0_1$ proof-theoretic reducibility and the two-sorted
second-order arithmetic system $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$:

- unary primitive recursive function expressions `PaperLib.ConstructiveStrength.PrimrecTerm` over
  Cantor pairing on $\mathbb{N}$, abstract $\Pi^0_1$ deductive theories
  `PaperLib.ConstructiveStrength.Pi01Theory`, syntactic $\Pi^0_1$ reducibility
  `PaperLib.ConstructiveStrength.Pi01Reducible`, and equal proof-theoretic strength
  `PaperLib.ConstructiveStrength.SameProofTheoreticStrength`;
- pure two-sorted second-order arithmetic `PaperLib.ConstructiveStrength.Arith2System` and
  `PaperLib.ConstructiveStrength.Arith2Proves` over `PaperLib.ConstructiveStrength.Arith2Term`
  and `PaperLib.ConstructiveStrength.Arith2Form`, formalizing $\Delta^1_2$-comprehension and bar
  induction ($\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$) together with standard-model soundness
  on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ and empty-family comprehension refutation.

## Main definitions

- `PaperLib.ConstructiveStrength.PrimrecTerm`,
  `PaperLib.ConstructiveStrength.PrimrecTerm.eval`,
  `PaperLib.ConstructiveStrength.szudzikPairPrimrec`,
  `PaperLib.ConstructiveStrength.Pi01Theory`,
  `PaperLib.ConstructiveStrength.Pi01Theory.IsConsistent`,
  `PaperLib.ConstructiveStrength.Pi01Theory.IsPi01Sound`,
  `PaperLib.ConstructiveStrength.Pi01Reducible`,
  `PaperLib.ConstructiveStrength.SameProofTheoreticStrength`,
  `PaperLib.ConstructiveStrength.inconsistentPi01Theory`.
- `PaperLib.ConstructiveStrength.Arith2Term`,
  `PaperLib.ConstructiveStrength.Arith2Form`,
  `PaperLib.ConstructiveStrength.Arith2Form.IsSigma12`,
  `PaperLib.ConstructiveStrength.Arith2Form.IsPi12`,
  `PaperLib.ConstructiveStrength.Arith2System`,
  `PaperLib.ConstructiveStrength.Arith2Proves`,
  `PaperLib.ConstructiveStrength.Arith2System.toPi01Theory`.

## Main results

- `PaperLib.ConstructiveStrength.eval_szudzikPairPrimrec`,
  `PaperLib.ConstructiveStrength.PrimrecTerm.natPrimrec_eval`,
  `PaperLib.ConstructiveStrength.PrimrecTerm.exists_primrecTerm_of_natPrimrec`.
- `PaperLib.ConstructiveStrength.aca0Base_pi01Reducible_delta12CaBi`,
  `PaperLib.ConstructiveStrength.delta12CaBi_isPi01Sound`,
  `PaperLib.ConstructiveStrength.delta12CaBi_isConsistent`,
  `PaperLib.ConstructiveStrength.not_pi01Reducible_inconsistent_delta12CaBi`,
  `PaperLib.ConstructiveStrength.not_arith2Delta12Comp_empty`.

## References

- S. G. Simpson, *Subsystems of Second Order Arithmetic*, Cambridge University Press (2009),
  `doi:10.1017/cbo9780511581007`.
- W. Pohlers, *Proof Theory*, Springer (2008), `doi:10.1007/978-3-540-69319-2`.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Studies in Logic and the Foundations of Mathematics 125, Elsevier (1989),
  ISBN `9780444872951`.

## Tags

proof theory, primitive recursive arithmetic, second-order arithmetic, bar induction
-/

public section

namespace PaperLib.ConstructiveStrength

/-! ### 1. Primitive Recursive Terms and $\Pi^0_1$ Proof-Theoretic Reducibility -/

/-- Unary primitive recursive function expressions over Cantor pairing on $\mathbb{N}$. -/
inductive PrimrecTerm : Type
  /-- Constant zero function $n \mapsto 0$. -/
  | zero : PrimrecTerm
  /-- Successor function $n \mapsto n + 1$. -/
  | succ : PrimrecTerm
  /-- Identity function $n \mapsto n$. -/
  | id : PrimrecTerm
  /-- Left Cantor unpairing projection $n \mapsto \pi_1(n)$. -/
  | fst : PrimrecTerm
  /-- Right Cantor unpairing projection $n \mapsto \pi_2(n)$. -/
  | snd : PrimrecTerm
  /-- Cantor pairing $(f, g) \mapsto (n \mapsto \langle f(n), g(n) \rangle)$. -/
  | pair (f g : PrimrecTerm) : PrimrecTerm
  /-- Composition $(f, g) \mapsto (n \mapsto f(g(n)))$. -/
  | comp (f g : PrimrecTerm) : PrimrecTerm
  /-- Paired primitive recursion on $\pi_2(n)$ with parameter $\pi_1(n)$. -/
  | prec (g h : PrimrecTerm) : PrimrecTerm
  deriving DecidableEq

namespace PrimrecTerm

/-- Default `PrimrecTerm` witness (`PrimrecTerm.zero`). -/
instance instInhabited : Inhabited PrimrecTerm := ⟨.zero⟩

/-- Standard natural-number evaluation of a unary primitive recursive expression. -/
@[expose] def eval : PrimrecTerm → ℕ → ℕ
  | .zero, _ => 0
  | .succ, n => n + 1
  | .id, n => n
  | .fst, n => n.unpair.1
  | .snd, n => n.unpair.2
  | .pair f g, n => Nat.pair (f.eval n) (g.eval n)
  | .comp f g, n => f.eval (g.eval n)
  | .prec g h, n =>
    Nat.rec (g.eval n.unpair.1)
      (fun y ih ↦ h.eval (Nat.pair n.unpair.1 (Nat.pair y ih))) n.unpair.2

/-- Constant-one primitive recursive expression $n \mapsto 1$. -/
@[expose] def constOne : PrimrecTerm := .comp .succ .zero

/-- Unfolding characterization of `PrimrecTerm.constOne`. -/
theorem constOne_def : constOne = .comp .succ .zero := rfl

/-- Evaluation of `PrimrecTerm.zero`. -/
@[simp]
theorem eval_zero (n : ℕ) : PrimrecTerm.zero.eval n = 0 := rfl

/-- Evaluation of `PrimrecTerm.succ`. -/
@[simp]
theorem eval_succ (n : ℕ) : PrimrecTerm.succ.eval n = n + 1 := rfl

/-- Evaluation of `PrimrecTerm.id`. -/
@[simp]
theorem eval_id (n : ℕ) : PrimrecTerm.id.eval n = n := rfl

/-- Evaluation of `PrimrecTerm.fst`. -/
@[simp]
theorem eval_fst (n : ℕ) : PrimrecTerm.fst.eval n = n.unpair.1 := rfl

/-- Evaluation of `PrimrecTerm.snd`. -/
@[simp]
theorem eval_snd (n : ℕ) : PrimrecTerm.snd.eval n = n.unpair.2 := rfl

/-- Evaluation of `PrimrecTerm.pair`. -/
@[simp]
theorem eval_pair (f g : PrimrecTerm) (n : ℕ) :
    (PrimrecTerm.pair f g).eval n = Nat.pair (f.eval n) (g.eval n) := rfl

/-- Evaluation of `PrimrecTerm.comp`. -/
@[simp]
theorem eval_comp (f g : PrimrecTerm) (n : ℕ) :
    (PrimrecTerm.comp f g).eval n = f.eval (g.eval n) := rfl

/-- Evaluation of `PrimrecTerm.prec`. -/
@[simp]
theorem eval_primrecPrec (g h : PrimrecTerm) (n : ℕ) :
    (PrimrecTerm.prec g h).eval n =
      Nat.rec (g.eval n.unpair.1)
        (fun y ih ↦ h.eval (Nat.pair n.unpair.1 (Nat.pair y ih))) n.unpair.2 := rfl

/-- Evaluation of `PrimrecTerm.constOne`. -/
@[simp]
theorem eval_constOne (n : ℕ) : constOne.eval n = 1 := rfl

/-- Constant-$k$ primitive recursive expression $n \mapsto k$. -/
def const : ℕ → PrimrecTerm
  | 0 => .zero
  | k + 1 => .comp .succ (const k)

/-- Evaluation of `PrimrecTerm.const`. -/
@[simp]
theorem eval_const (k n : ℕ) : (const k).eval n = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

/-- Predecessor primitive recursive expression $n \mapsto n - 1$. -/
def pred : PrimrecTerm := .comp (.prec .zero (.comp .fst .snd)) (.pair .zero .id)

/-- Evaluation of `PrimrecTerm.pred`. -/
@[simp]
theorem eval_pred (n : ℕ) : pred.eval n = n - 1 := by
  cases n with
  | zero => rfl
  | succ k => simp [pred]

/-- Paired addition primitive recursive expression $\langle a, b \rangle \mapsto a + b$. -/
def add : PrimrecTerm := .prec .id (.comp .succ (.comp .snd .snd))

/-- Evaluation of `PrimrecTerm.add`. -/
@[simp]
theorem eval_add (n : ℕ) : add.eval n = n.unpair.1 + n.unpair.2 := by
  simp only [add, eval_primrecPrec, eval_id, eval_comp, eval_succ, eval_snd, Nat.unpair_pair]
  induction n.unpair.2 with
  | zero => rfl
  | succ y ih => exact congrArg Nat.succ ih

/-- Paired truncated subtraction primitive recursive expression
$\langle a, b \rangle \mapsto a - b$. -/
def sub : PrimrecTerm := .prec .id (.comp pred (.comp .snd .snd))

/-- Evaluation of `PrimrecTerm.sub`. -/
@[simp]
theorem eval_sub (n : ℕ) : sub.eval n = n.unpair.1 - n.unpair.2 := by
  simp only [sub, eval_primrecPrec, eval_id, eval_comp, eval_pred, eval_snd, Nat.unpair_pair]
  induction n.unpair.2 with
  | zero => rfl
  | succ y ih => dsimp only; rw [ih]; omega

/-- Paired multiplication primitive recursive expression
$\langle a, b \rangle \mapsto a \cdot b$. -/
def mul : PrimrecTerm := .prec .zero (.comp add (.pair (.comp .snd .snd) .fst))

/-- Evaluation of `PrimrecTerm.mul`. -/
@[simp]
theorem eval_mul (n : ℕ) : mul.eval n = n.unpair.1 * n.unpair.2 := by
  simp only [mul, eval_primrecPrec, eval_zero, eval_comp, eval_add, eval_pair, eval_snd,
    eval_fst, Nat.unpair_pair]
  induction n.unpair.2 with
  | zero => simp
  | succ y ih => dsimp only; rw [ih, Nat.mul_succ]

/-- Conditional branching on zero:
$\langle \langle t, e \rangle, c \rangle \mapsto \text{if } c = 0 \text{ then } t \text{ else } e$.
-/
def condZero : PrimrecTerm := .prec .fst (.comp .snd .fst)

/-- Evaluation of `PrimrecTerm.condZero`. -/
@[simp]
theorem eval_condZero (n : ℕ) :
    condZero.eval n = if n.unpair.2 = 0 then n.unpair.1.unpair.1 else n.unpair.1.unpair.2 := by
  cases h : n.unpair.2 with
  | zero => simp [condZero, h]
  | succ y => simp [condZero, h]

/-- Zero-tested conditional combinator `iteZero c t e`: evaluates to `t` when `c = 0` and to `e`
otherwise. -/
def iteZero (c t e : PrimrecTerm) : PrimrecTerm := .comp condZero (.pair (.pair t e) c)

/-- Evaluation of `PrimrecTerm.iteZero`. -/
@[simp]
theorem eval_iteZero (c t e : PrimrecTerm) (n : ℕ) :
    (iteZero c t e).eval n = if c.eval n = 0 then t.eval n else e.eval n := by
  simp [iteZero]

/-- Characteristic expression for $\pi_1(n) \le \pi_2(n)$ ($0$ if true, $1$ otherwise). -/
def leZero : PrimrecTerm := iteZero sub .zero constOne

/-- Evaluation of `PrimrecTerm.leZero`. -/
@[simp]
theorem eval_leZero (n : ℕ) :
    leZero.eval n = if n.unpair.1 ≤ n.unpair.2 then 0 else 1 := by
  simp [leZero, Nat.sub_eq_zero_iff_le]

/-- Characteristic expression for $\pi_1(n) < \pi_2(n)$ ($0$ if true, $1$ otherwise). -/
def ltZero : PrimrecTerm :=
  iteZero (.comp sub (.pair (.comp .succ .fst) .snd)) .zero constOne

/-- Evaluation of `PrimrecTerm.ltZero`. -/
@[simp]
theorem eval_ltZero (n : ℕ) :
    ltZero.eval n = if n.unpair.1 < n.unpair.2 then 0 else 1 := by
  simp [ltZero, Nat.sub_eq_zero_iff_le, Nat.succ_le_iff]

/-- Paired quotient-and-parity expression
$n \mapsto \langle \lfloor n / 2 \rfloor, n \bmod 2 \rangle$. -/
def divMod2 : PrimrecTerm :=
  let q : PrimrecTerm := .comp .fst (.comp .snd .snd)
  let r : PrimrecTerm := .comp .snd (.comp .snd .snd)
  .comp (.prec .zero (iteZero r (.pair q constOne) (.pair (.comp .succ q) .zero)))
    (.pair .zero .id)

/-- Evaluation of `PrimrecTerm.divMod2`. -/
@[simp]
theorem eval_divMod2 (n : ℕ) :
    divMod2.eval n = Nat.pair n.div2 (if n.bodd then 1 else 0) := by
  simp only [divMod2, eval_comp, eval_pair, eval_zero, eval_id, eval_primrecPrec,
    Nat.unpair_pair, eval_iteZero, eval_snd, eval_fst, eval_constOne, eval_succ]
  induction n with
  | zero => simp [Nat.div2_zero, Nat.bodd_zero, Nat.pair]
  | succ y ih =>
    dsimp only
    rw [ih, Nat.unpair_pair, Nat.bodd_succ, Nat.div2_succ]
    cases y.bodd <;> simp

/-- Halving primitive recursive expression $n \mapsto \lfloor n / 2 \rfloor$. -/
def div2 : PrimrecTerm := .comp .fst divMod2

/-- Evaluation of `PrimrecTerm.div2`. -/
@[simp]
theorem eval_div2 (n : ℕ) : div2.eval n = n.div2 := by
  simp [div2]

/-- Parity primitive recursive expression $n \mapsto n \bmod 2$. -/
def bodd : PrimrecTerm := .comp .snd divMod2

/-- Evaluation of `PrimrecTerm.bodd`. -/
@[simp]
theorem eval_bodd (n : ℕ) : bodd.eval n = if n.bodd then 1 else 0 := by
  simp [bodd]

/-- Every `PrimrecTerm` evaluates to a `Nat.Primrec` function on $\mathbb{N}$. -/
theorem natPrimrec_eval (p : PrimrecTerm) : Nat.Primrec p.eval := by
  induction p with
  | zero => exact .zero
  | succ => exact .succ
  | id => exact .id
  | fst => exact .left
  | snd => exact .right
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp f g ihf ihg => exact Nat.Primrec.comp (f := f.eval) (g := g.eval) ihf ihg
  | prec _ _ ihg ihh => exact .prec ihg ihh

/-- Completeness of `PrimrecTerm`: every `Nat.Primrec` function is represented by a
`PrimrecTerm`. -/
theorem exists_primrecTerm_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ p : PrimrecTerm, ∀ n : ℕ, p.eval n = f n := by
  induction hf with
  | zero => exact ⟨.zero, fun _ ↦ rfl⟩
  | succ => exact ⟨.succ, fun _ ↦ rfl⟩
  | left => exact ⟨.fst, fun _ ↦ rfl⟩
  | right => exact ⟨.snd, fun _ ↦ rfl⟩
  | pair _ _ ihf ihg =>
    rcases ihf with ⟨pf, hpf⟩; rcases ihg with ⟨pg, hpg⟩
    exact ⟨.pair pf pg, fun n ↦ by simp [hpf, hpg]⟩
  | comp _ _ ihf ihg =>
    rcases ihf with ⟨pf, hpf⟩; rcases ihg with ⟨pg, hpg⟩
    exact ⟨.comp pf pg, fun n ↦ by simp [hpf, hpg]⟩
  | prec _ _ ihf ihg =>
    rcases ihf with ⟨pf, hpf⟩; rcases ihg with ⟨pg, hpg⟩
    refine ⟨.prec pf pg, fun n ↦ ?_⟩
    simp only [eval_primrecPrec, Nat.unpaired]
    induction n.unpair.2 with
    | zero => exact hpf _
    | succ y ihy => dsimp only; rw [hpg, ihy]

end PrimrecTerm

/-- Explicit computable `PrimrecTerm` encoding Szudzik's pairing function on $\langle a, b \rangle$:
$\text{if } a < b \text{ then } b^2 + a \text{ else } a^2 + a + b$. -/
@[expose] def szudzikPairPrimrec : PrimrecTerm :=
  PrimrecTerm.iteZero PrimrecTerm.ltZero
    (.comp PrimrecTerm.add (.pair (.comp PrimrecTerm.mul (.pair .snd .snd)) .fst))
    (.comp PrimrecTerm.add
      (.pair (.comp PrimrecTerm.add (.pair (.comp PrimrecTerm.mul (.pair .fst .fst)) .fst)) .snd))

/-- Standard evaluation of `szudzikPairPrimrec`: reconstructs every natural number from its
Szudzik projections. -/
@[simp]
theorem eval_szudzikPairPrimrec (n : ℕ) : szudzikPairPrimrec.eval n = n := by
  simp only [szudzikPairPrimrec, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_ltZero,
    PrimrecTerm.eval_comp, PrimrecTerm.eval_add, PrimrecTerm.eval_pair, PrimrecTerm.eval_mul,
    PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, Nat.unpair_pair]
  by_cases h : n.unpair.1 < n.unpair.2 <;>
    simpa [Nat.pair, h] using Nat.pair_unpair n

/-- Deductive theory equipped with its set of syntactically provable closed $\Pi^0_1$ sentences
$\forall n,\; p(n) = 0$. -/
structure Pi01Theory where
  /-- Set of syntactically provable closed $\Pi^0_1$ sentences $\forall n,\; p(n) = 0$. -/
  provesPi01Set : Set PrimrecTerm
  /-- Syntactic provability of the reflexivity sentence $\forall n,\; 0 = 0$. -/
  provesPi01_zero : PrimrecTerm.zero ∈ provesPi01Set

namespace Pi01Theory

/-- Syntactic provability of the closed $\Pi^0_1$ sentence $\forall n,\; p(n) = 0$. -/
@[expose] def ProvesPi01 (T : Pi01Theory) (p : PrimrecTerm) : Prop := p ∈ T.provesPi01Set

/-- Syntactic provability of contradiction, equivalent to proving $\forall n,\; 1 = 0$. -/
@[expose] def ProvesBot (T : Pi01Theory) : Prop := T.ProvesPi01 PrimrecTerm.constOne

/-- Syntactic equivalence between contradiction and $\forall n,\; 1 = 0$. -/
theorem provesBot_iff_constOne (T : Pi01Theory) :
    T.ProvesBot ↔ T.ProvesPi01 PrimrecTerm.constOne := Iff.rfl

/-- Syntactic consistency of a `Pi01Theory`: non-derivability of contradiction. -/
@[expose] def IsConsistent (T : Pi01Theory) : Prop := ¬ T.ProvesBot

/-- Unfolding characterization of `Pi01Theory.IsConsistent`. -/
theorem isConsistent_def (T : Pi01Theory) : T.IsConsistent ↔ ¬ T.ProvesBot := Iff.rfl

/-- $\Pi^0_1$-soundness of a `Pi01Theory` with respect to standard arithmetic on $\mathbb{N}$. -/
@[expose] def IsPi01Sound (T : Pi01Theory) : Prop :=
  ∀ p : PrimrecTerm, T.ProvesPi01 p → ∀ n : ℕ, p.eval n = 0

/-- Unfolding characterization of `Pi01Theory.IsPi01Sound`. -/
theorem isPi01Sound_def (T : Pi01Theory) :
    T.IsPi01Sound ↔ ∀ p : PrimrecTerm, T.ProvesPi01 p → ∀ n : ℕ, p.eval n = 0 := Iff.rfl

/-- Every $\Pi^0_1$-sound theory is syntactically consistent. -/
theorem IsPi01Sound.isConsistent {T : Pi01Theory} (h : T.IsPi01Sound) : T.IsConsistent := by
  intro hbot
  have h1 : PrimrecTerm.constOne.eval 0 = 0 := h _ (T.provesBot_iff_constOne.mp hbot) 0
  simp at h1

end Pi01Theory

/-- Syntactic $\Pi^0_1$ proof-theoretic reducibility $T_1 \le_{\Pi^0_1} T_2$: every closed
$\Pi^0_1$ sentence provable in $T_1$ is provable in $T_2$. -/
@[expose] def Pi01Reducible (T₁ T₂ : Pi01Theory) : Prop :=
  ∀ p : PrimrecTerm, T₁.ProvesPi01 p → T₂.ProvesPi01 p

/-- Unfolding characterization of `Pi01Reducible`. -/
theorem pi01Reducible_def (T₁ T₂ : Pi01Theory) :
    Pi01Reducible T₁ T₂ ↔ ∀ p : PrimrecTerm, T₁.ProvesPi01 p → T₂.ProvesPi01 p := Iff.rfl

/-- Equal proof-theoretic strength ($T_1 \equiv_{\Pi^0_1} T_2$): mutual $\Pi^0_1$ proof-theoretic
reducibility. -/
@[expose] def SameProofTheoreticStrength (T₁ T₂ : Pi01Theory) : Prop :=
  Pi01Reducible T₁ T₂ ∧ Pi01Reducible T₂ T₁

/-- Unfolding characterization of `SameProofTheoreticStrength`. -/
theorem sameProofTheoreticStrength_def (T₁ T₂ : Pi01Theory) :
    SameProofTheoreticStrength T₁ T₂ ↔ Pi01Reducible T₁ T₂ ∧ Pi01Reducible T₂ T₁ := Iff.rfl

/-- Reflexivity of `Pi01Reducible`. -/
theorem Pi01Reducible.refl (T : Pi01Theory) : Pi01Reducible T T :=
  fun _ h ↦ h

/-- Transitivity of `Pi01Reducible`. -/
theorem Pi01Reducible.trans {T₁ T₂ T₃ : Pi01Theory}
    (h₁₂ : Pi01Reducible T₁ T₂) (h₂₃ : Pi01Reducible T₂ T₃) : Pi01Reducible T₁ T₃ :=
  fun p hp ↦ h₂₃ p (h₁₂ p hp)

/-- Relative consistency transfer: if $T_1 \le_{\Pi^0_1} T_2$ and $T_2$ is consistent, then $T_1$
is consistent. -/
theorem Pi01Reducible.isConsistent_of_isConsistent {T₁ T₂ : Pi01Theory}
    (hRed : Pi01Reducible T₁ T₂) (hCon : T₂.IsConsistent) : T₁.IsConsistent :=
  fun hBot₁ ↦ hCon (T₂.provesBot_iff_constOne.mpr (hRed _ (T₁.provesBot_iff_constOne.mp hBot₁)))

/-- Reflexivity of `SameProofTheoreticStrength`. -/
theorem SameProofTheoreticStrength.refl (T : Pi01Theory) : SameProofTheoreticStrength T T :=
  ⟨Pi01Reducible.refl T, Pi01Reducible.refl T⟩

/-- Symmetry of `SameProofTheoreticStrength`. -/
theorem SameProofTheoreticStrength.symm {T₁ T₂ : Pi01Theory}
    (h : SameProofTheoreticStrength T₁ T₂) : SameProofTheoreticStrength T₂ T₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SameProofTheoreticStrength`. -/
theorem SameProofTheoreticStrength.trans {T₁ T₂ T₃ : Pi01Theory}
    (h₁₂ : SameProofTheoreticStrength T₁ T₂) (h₂₃ : SameProofTheoreticStrength T₂ T₃) :
    SameProofTheoreticStrength T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Mutual $\Pi^0_1$ reducibility implies equiconsistency (`T₁.IsConsistent ↔ T₂.IsConsistent`). -/
theorem SameProofTheoreticStrength.isConsistent_iff {T₁ T₂ : Pi01Theory}
    (h : SameProofTheoreticStrength T₁ T₂) : T₁.IsConsistent ↔ T₂.IsConsistent :=
  ⟨h.2.isConsistent_of_isConsistent, h.1.isConsistent_of_isConsistent⟩

/-- Degenerate inconsistent `Pi01Theory` proving every $\Pi^0_1$ sentence, witnessing sharpness of
consistency hypotheses. -/
@[expose] def inconsistentPi01Theory : Pi01Theory where
  provesPi01Set := Set.univ
  provesPi01_zero := trivial

/-- `inconsistentPi01Theory` is inconsistent. -/
theorem not_isConsistent_inconsistentPi01Theory : ¬ inconsistentPi01Theory.IsConsistent :=
  fun h ↦ h trivial

/-- No inconsistent theory is $\Pi^0_1$-reducible to a consistent theory. -/
theorem not_pi01Reducible_inconsistent_of_isConsistent {T : Pi01Theory} (hT : T.IsConsistent) :
    ¬ Pi01Reducible inconsistentPi01Theory T :=
  fun hRed ↦ not_isConsistent_inconsistentPi01Theory (hRed.isConsistent_of_isConsistent hT)

/-! ### 2. Pure Second-Order Arithmetic and $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$ -/

/-- First-order number terms of two-sorted second-order arithmetic over Cantor pairing and
primitive recursive function symbols. -/
inductive Arith2Term : Type
  /-- Number De Bruijn variable $n_i$. -/
  | nvar (i : ℕ) : Arith2Term
  /-- Numeral zero $0$. -/
  | zero : Arith2Term
  /-- Successor $t + 1$. -/
  | succ (t : Arith2Term) : Arith2Term
  /-- Cantor pair $\langle a, b \rangle$. -/
  | pair (a b : Arith2Term) : Arith2Term
  /-- Left Cantor unpairing projection $\pi_1(t)$. -/
  | fst (t : Arith2Term) : Arith2Term
  /-- Right Cantor unpairing projection $\pi_2(t)$. -/
  | snd (t : Arith2Term) : Arith2Term
  /-- Primitive recursive function application $p(t)$. -/
  | primrec (p : PrimrecTerm) (t : Arith2Term) : Arith2Term
  deriving DecidableEq

namespace Arith2Term

/-- Default `Arith2Term` witness (`Arith2Term.zero`). -/
instance instInhabited : Inhabited Arith2Term := ⟨.zero⟩

/-- Standard unary numeral $\overline{n}$ in `Arith2Term`. -/
@[expose] def numeral : ℕ → Arith2Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Shifts number De Bruijn indices `≥ c` by `d` in an `Arith2Term`. -/
@[expose] def shiftNat (d c : ℕ) : Arith2Term → Arith2Term
  | .nvar i => if i < c then .nvar i else .nvar (i + d)
  | .zero => .zero
  | .succ t => .succ (t.shiftNat d c)
  | .pair a b => .pair (a.shiftNat d c) (b.shiftNat d c)
  | .fst t => .fst (t.shiftNat d c)
  | .snd t => .snd (t.shiftNat d c)
  | .primrec p t => .primrec p (t.shiftNat d c)

/-- Substitutes `s` (shifted by `c`) for number De Bruijn variable `c` in an `Arith2Term`. -/
@[expose] def substNatAt : Arith2Term → ℕ → Arith2Term → Arith2Term
  | .nvar i, c, s =>
    if i < c then .nvar i
    else if i = c then s.shiftNat c 0
    else .nvar (i - 1)
  | .zero, _, _ => .zero
  | .succ t, c, s => .succ (t.substNatAt c s)
  | .pair a b, c, s => .pair (a.substNatAt c s) (b.substNatAt c s)
  | .fst t, c, s => .fst (t.substNatAt c s)
  | .snd t, c, s => .snd (t.substNatAt c s)
  | .primrec p t, c, s => .primrec p (t.substNatAt c s)

end Arith2Term

/-- Pure two-sorted formulas of second-order arithmetic with separate De Bruijn contexts for
first-order number variables and second-order set variables $X_j \subseteq \mathbb{N}$. -/
inductive Arith2Form : Type
  /-- Falsum $\bot$. -/
  | bot : Arith2Form
  /-- Number equality $t_1 = t_2$. -/
  | eq (t₁ t₂ : Arith2Term) : Arith2Form
  /-- Second-order set membership $t \in X_j$. -/
  | mem (t : Arith2Term) (j : ℕ) : Arith2Form
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Arith2Form) : Arith2Form
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : Arith2Form) : Arith2Form
  /-- Implication $\varphi \to \psi$. -/
  | imp (φ ψ : Arith2Form) : Arith2Form
  /-- First-order universal quantification $\forall n,\; \mathrm{body}$. -/
  | allNat (body : Arith2Form) : Arith2Form
  /-- First-order existential quantification $\exists n,\; \mathrm{body}$. -/
  | exNat (body : Arith2Form) : Arith2Form
  /-- Second-order universal quantification $\forall X \subseteq \mathbb{N},\; \mathrm{body}$. -/
  | allSet (body : Arith2Form) : Arith2Form
  /-- Second-order existential quantification $\exists X \subseteq \mathbb{N},\; \mathrm{body}$. -/
  | exSet (body : Arith2Form) : Arith2Form
  deriving DecidableEq

namespace Arith2Form

/-- Default `Arith2Form` witness (`Arith2Form.bot`). -/
instance instInhabited : Inhabited Arith2Form := ⟨.bot⟩

/-- Logical negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
@[expose] def neg (φ : Arith2Form) : Arith2Form := .imp φ .bot

/-- Logical bi-implication $\varphi \leftrightarrow \psi$. -/
@[expose] def iff (φ ψ : Arith2Form) : Arith2Form := .and (.imp φ ψ) (.imp ψ φ)

/-- Syntactic arithmetical ($\Pi^1_0$) check: `true` iff no second-order quantifiers occur. -/
@[expose] def IsArith : Arith2Form → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsArith && ψ.IsArith
  | .allNat body | .exNat body => body.IsArith
  | .allSet _ | .exSet _ => false

mutual
/-- Syntactic $\Sigma^1_1$ classification on `Arith2Form`. -/
@[expose] def IsSigma11 : Arith2Form → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ => φ.IsSigma11 && ψ.IsSigma11
  | .imp φ ψ => φ.IsPi11 && ψ.IsSigma11
  | .allNat body | .exNat body | .exSet body => body.IsSigma11
  | .allSet _ => false

/-- Syntactic $\Pi^1_1$ classification on `Arith2Form`. -/
@[expose] def IsPi11 : Arith2Form → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ => φ.IsPi11 && ψ.IsPi11
  | .imp φ ψ => φ.IsSigma11 && ψ.IsPi11
  | .allNat body | .exNat body | .allSet body => body.IsPi11
  | .exSet _ => false
end

mutual
/-- Syntactic $\Sigma^1_2$ classification on `Arith2Form`. -/
@[expose] def IsSigma12 : Arith2Form → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ => φ.IsSigma12 && ψ.IsSigma12
  | .imp φ ψ => φ.IsPi12 && ψ.IsSigma12
  | .allNat body | .exNat body | .exSet body => body.IsSigma12
  | .allSet body => body.IsPi11

/-- Syntactic $\Pi^1_2$ classification on `Arith2Form`. -/
@[expose] def IsPi12 : Arith2Form → Bool
  | .bot | .eq _ _ | .mem _ _ => true
  | .and φ ψ | .or φ ψ => φ.IsPi12 && ψ.IsPi12
  | .imp φ ψ => φ.IsSigma12 && ψ.IsPi12
  | .allNat body | .exNat body | .allSet body => body.IsPi12
  | .exSet body => body.IsSigma11
end

/-- Shifts number De Bruijn indices `≥ c` by `d` in an `Arith2Form`. -/
@[expose] def shiftNat (d c : ℕ) : Arith2Form → Arith2Form
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.shiftNat d c) (t₂.shiftNat d c)
  | .mem t j => .mem (t.shiftNat d c) j
  | .and φ ψ => .and (φ.shiftNat d c) (ψ.shiftNat d c)
  | .or φ ψ => .or (φ.shiftNat d c) (ψ.shiftNat d c)
  | .imp φ ψ => .imp (φ.shiftNat d c) (ψ.shiftNat d c)
  | .allNat body => .allNat (body.shiftNat d (c + 1))
  | .exNat body => .exNat (body.shiftNat d (c + 1))
  | .allSet body => .allSet (body.shiftNat d c)
  | .exSet body => .exSet (body.shiftNat d c)

/-- Substitutes `s` at number cutoff `c` in an `Arith2Form`. -/
@[expose] def substNatAt : Arith2Form → ℕ → Arith2Term → Arith2Form
  | .bot, _, _ => .bot
  | .eq t₁ t₂, c, s => .eq (t₁.substNatAt c s) (t₂.substNatAt c s)
  | .mem t j, c, s => .mem (t.substNatAt c s) j
  | .and φ ψ, c, s => .and (φ.substNatAt c s) (ψ.substNatAt c s)
  | .or φ ψ, c, s => .or (φ.substNatAt c s) (ψ.substNatAt c s)
  | .imp φ ψ, c, s => .imp (φ.substNatAt c s) (ψ.substNatAt c s)
  | .allNat body, c, s => .allNat (body.substNatAt (c + 1) s)
  | .exNat body, c, s => .exNat (body.substNatAt (c + 1) s)
  | .allSet body, c, s => .allSet (body.substNatAt c s)
  | .exSet body, c, s => .exSet (body.substNatAt c s)

/-- Substitutes `s` for number De Bruijn variable `0`. -/
@[expose] def substNat0 (φ : Arith2Form) (s : Arith2Term) : Arith2Form := φ.substNatAt 0 s

/-- Shifts set De Bruijn indices `≥ c` by `d` in an `Arith2Form`. -/
@[expose] def shiftSet (d c : ℕ) : Arith2Form → Arith2Form
  | .bot => .bot
  | .eq t₁ t₂ => .eq t₁ t₂
  | .mem t j => .mem t (if j < c then j else j + d)
  | .and φ ψ => .and (φ.shiftSet d c) (ψ.shiftSet d c)
  | .or φ ψ => .or (φ.shiftSet d c) (ψ.shiftSet d c)
  | .imp φ ψ => .imp (φ.shiftSet d c) (ψ.shiftSet d c)
  | .allNat body => .allNat (body.shiftSet d c)
  | .exNat body => .exNat (body.shiftSet d c)
  | .allSet body => .allSet (body.shiftSet d (c + 1))
  | .exSet body => .exSet (body.shiftSet d (c + 1))

/-- Substitutes set variable `target` at set cutoff `c` in an `Arith2Form`. -/
@[expose] def substSetAt (c target : ℕ) : Arith2Form → Arith2Form
  | .bot => .bot
  | .eq t₁ t₂ => .eq t₁ t₂
  | .mem t j =>
    .mem t (if j < c then j else if j = c then target + c else j - 1)
  | .and φ ψ => .and (φ.substSetAt c target) (ψ.substSetAt c target)
  | .or φ ψ => .or (φ.substSetAt c target) (ψ.substSetAt c target)
  | .imp φ ψ => .imp (φ.substSetAt c target) (ψ.substSetAt c target)
  | .allNat body => .allNat (body.substSetAt c target)
  | .exNat body => .exNat (body.substSetAt c target)
  | .allSet body => .allSet (body.substSetAt (c + 1) target)
  | .exSet body => .exSet (body.substSetAt (c + 1) target)

/-- Substitutes set variable `target` for set De Bruijn variable `0`. -/
@[expose] def substSet0 (φ : Arith2Form) (target : ℕ) : Arith2Form := φ.substSetAt 0 target

end Arith2Form

/-- Second-order well-foundedness formula for the binary relation coded by set variable `rIdx`
via Cantor pairing ($y \prec x \iff \langle y, x \rangle \in X_{\mathrm{rIdx}}$). -/
@[expose] def wfRelForm (rIdx : ℕ) : Arith2Form :=
  .allSet
    (.imp
      (.exNat (.mem (.nvar 0) 0))
      (.exNat
        (.and
          (.mem (.nvar 0) 0)
          (.allNat
            (.imp
              (.mem (.pair (.nvar 0) (.nvar 1)) (rIdx + 1))
              (.neg (.mem (.nvar 0) 0)))))))

/-- Closed $\Pi^0_1$ sentence $\forall n,\; p(n) = 0$ in `Arith2Form`. -/
@[expose] def arith2Pi01Form (p : PrimrecTerm) : Arith2Form :=
  .allNat (.eq (.primrec p (.nvar 0)) .zero)

/-- Subsystems of two-sorted second-order arithmetic. -/
inductive Arith2System : Type
  /-- Arithmetical comprehension base subsystem $\mathsf{ACA}_0$-with-full-induction. -/
  | aca0Base : Arith2System
  /-- Second-order arithmetic $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$. -/
  | delta12CaBi : Arith2System
  deriving DecidableEq

namespace Arith2System

/-- Default `Arith2System` witness (`Arith2System.aca0Base`). -/
instance instInhabited : Inhabited Arith2System := ⟨.aca0Base⟩

/-- Whether `S` includes the $\Delta^1_2$-comprehension scheme $\Delta^1_2\text{-}\mathsf{CA}$. -/
@[expose] def hasDelta12CA : Arith2System → Bool
  | .aca0Base => false
  | .delta12CaBi => true

/-- Whether `S` includes the Bar Induction scheme $\mathsf{BI}$. -/
@[expose] def hasBI : Arith2System → Bool
  | .aca0Base => false
  | .delta12CaBi => true

/-- Flagwise subsystem order on `Arith2System`. -/
instance instLE : LE Arith2System where
  le S₁ S₂ := (S₁.hasDelta12CA → S₂.hasDelta12CA) ∧ (S₁.hasBI → S₂.hasBI)

end Arith2System

/-- Classical natural-deduction calculus `Arith2Proves S Γ φ` for subsystems of second-order
arithmetic parameterized by `S : Arith2System`. -/
inductive Arith2Proves (S : Arith2System) : List Arith2Form → Arith2Form → Prop
  | hyp {Γ : List Arith2Form} {φ : Arith2Form} : φ ∈ Γ → Arith2Proves S Γ φ
  | bot_elim {Γ : List Arith2Form} {φ : Arith2Form} :
      Arith2Proves S Γ .bot → Arith2Proves S Γ φ
  | dne {Γ : List Arith2Form} {φ : Arith2Form} :
      Arith2Proves S Γ (.neg (.neg φ)) → Arith2Proves S Γ φ
  | and_intro {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ φ → Arith2Proves S Γ ψ → Arith2Proves S Γ (.and φ ψ)
  | and_elim_left {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ (.and φ ψ) → Arith2Proves S Γ φ
  | and_elim_right {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ (.and φ ψ) → Arith2Proves S Γ ψ
  | or_inl {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ φ → Arith2Proves S Γ (.or φ ψ)
  | or_inr {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ ψ → Arith2Proves S Γ (.or φ ψ)
  | or_elim {Γ : List Arith2Form} {φ ψ χ : Arith2Form} :
      Arith2Proves S Γ (.or φ ψ) → Arith2Proves S (φ :: Γ) χ → Arith2Proves S (ψ :: Γ) χ →
      Arith2Proves S Γ χ
  | imp_intro {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S (φ :: Γ) ψ → Arith2Proves S Γ (.imp φ ψ)
  | imp_elim {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ (.imp φ ψ) → Arith2Proves S Γ φ → Arith2Proves S Γ ψ
  | allNat_intro {Γ : List Arith2Form} {φ : Arith2Form} :
      Arith2Proves S (Γ.map (Arith2Form.shiftNat 1 0)) φ → Arith2Proves S Γ (.allNat φ)
  | allNat_elim {Γ : List Arith2Form} {φ : Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.allNat φ) → Arith2Proves S Γ (φ.substNat0 t)
  | exNat_intro {Γ : List Arith2Form} {φ : Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (φ.substNat0 t) → Arith2Proves S Γ (.exNat φ)
  | exNat_elim {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ (.exNat φ) →
      Arith2Proves S (φ :: Γ.map (Arith2Form.shiftNat 1 0)) (ψ.shiftNat 1 0) →
      Arith2Proves S Γ ψ
  | allSet_intro {Γ : List Arith2Form} {φ : Arith2Form} :
      Arith2Proves S (Γ.map (Arith2Form.shiftSet 1 0)) φ → Arith2Proves S Γ (.allSet φ)
  | allSet_elim {Γ : List Arith2Form} {φ : Arith2Form} (target : ℕ) :
      Arith2Proves S Γ (.allSet φ) → Arith2Proves S Γ (φ.substSet0 target)
  | exSet_intro {Γ : List Arith2Form} {φ : Arith2Form} (target : ℕ) :
      Arith2Proves S Γ (φ.substSet0 target) → Arith2Proves S Γ (.exSet φ)
  | exSet_elim {Γ : List Arith2Form} {φ ψ : Arith2Form} :
      Arith2Proves S Γ (.exSet φ) →
      Arith2Proves S (φ :: Γ.map (Arith2Form.shiftSet 1 0)) (ψ.shiftSet 1 0) →
      Arith2Proves S Γ ψ
  | eq_refl {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq t t)
  | eq_subst {Γ : List Arith2Form} {t₁ t₂ : Arith2Term} (φ : Arith2Form) :
      Arith2Proves S Γ (.eq t₁ t₂) → Arith2Proves S Γ (φ.substNat0 t₁) →
      Arith2Proves S Γ (φ.substNat0 t₂)
  | ax_zero_ne_succ {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.neg (.eq (.succ t) .zero))
  | ax_succ_inj {Γ : List Arith2Form} (t₁ t₂ : Arith2Term) :
      Arith2Proves S Γ (.imp (.eq (.succ t₁) (.succ t₂)) (.eq t₁ t₂))
  | ax_fst_pair {Γ : List Arith2Form} (a b : Arith2Term) :
      Arith2Proves S Γ (.eq (.fst (.pair a b)) a)
  | ax_snd_pair {Γ : List Arith2Form} (a b : Arith2Term) :
      Arith2Proves S Γ (.eq (.snd (.pair a b)) b)
  | ax_pair_eta {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.pair (.fst t) (.snd t)) t)
  | ax_pair_numeral {Γ : List Arith2Form} (m n : ℕ) :
      Arith2Proves S Γ (.eq (.pair (.numeral m) (.numeral n)) (.numeral (Nat.pair m n)))
  | ax_pair_szudzik {Γ : List Arith2Form} (a b : Arith2Term) :
      Arith2Proves S Γ (.eq (.pair a b) (.primrec szudzikPairPrimrec (.pair a b)))
  | ax_primrec_zero {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec .zero t) .zero)
  | ax_primrec_succ {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec .succ t) (.succ t))
  | ax_primrec_id {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec .id t) t)
  | ax_primrec_fst {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec .fst t) (.fst t))
  | ax_primrec_snd {Γ : List Arith2Form} (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec .snd t) (.snd t))
  | ax_primrec_pair {Γ : List Arith2Form} (f g : PrimrecTerm) (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec (.pair f g) t) (.pair (.primrec f t) (.primrec g t)))
  | ax_primrec_comp {Γ : List Arith2Form} (f g : PrimrecTerm) (t : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec (.comp f g) t) (.primrec f (.primrec g t)))
  | ax_primrec_prec_zero {Γ : List Arith2Form} (g h : PrimrecTerm) (x : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec (.prec g h) (.pair x .zero)) (.primrec g x))
  | ax_primrec_prec_succ {Γ : List Arith2Form} (g h : PrimrecTerm) (x y : Arith2Term) :
      Arith2Proves S Γ (.eq (.primrec (.prec g h) (.pair x (.succ y)))
        (.primrec h (.pair x (.pair y (.primrec (.prec g h) (.pair x y))))))
  | ax_ind {Γ : List Arith2Form} (φ : Arith2Form) :
      Arith2Proves S Γ (.imp (φ.substNat0 .zero)
        (.imp (.allNat (.imp φ ((φ.shiftNat 1 1).substNat0 (.succ (.nvar 0))))) (.allNat φ)))
  | ax_arith_ca {Γ : List Arith2Form} (φ : Arith2Form) :
      φ.IsArith = true →
      Arith2Proves S Γ (.exSet (.allNat (.iff (.mem (.nvar 0) 0) (φ.shiftSet 1 0))))
  | ax_delta12_ca {Γ : List Arith2Form} (σ π : Arith2Form) :
      S.hasDelta12CA = true → σ.IsSigma12 = true → π.IsPi12 = true →
      Arith2Proves S Γ (.imp (.allNat (.iff σ π))
        (.exSet (.allNat (.iff (.mem (.nvar 0) 0) (σ.shiftSet 1 0)))))
  | ax_bi {Γ : List Arith2Form} (rIdx : ℕ) (φ : Arith2Form) :
      S.hasBI = true →
      Arith2Proves S Γ (.imp (wfRelForm rIdx)
        (.imp
          (.allNat
            (.imp
              (.allNat (.imp (.mem (.pair (.nvar 0) (.nvar 1)) rIdx) (φ.shiftNat 1 1)))
              φ))
          (.allNat φ)))

/-- Flag monotonicity for `Arith2Proves`. -/
theorem Arith2Proves.mono {S₁ S₂ : Arith2System} (hS : S₁ ≤ S₂)
    {Γ : List Arith2Form} {φ : Arith2Form} (hd : Arith2Proves S₁ Γ φ) :
    Arith2Proves S₂ Γ φ := by
  induction hd with
  | hyp hm => exact .hyp hm
  | bot_elim _ ih => exact .bot_elim ih
  | dne _ ih => exact .dne ih
  | and_intro _ _ ih1 ih2 => exact .and_intro ih1 ih2
  | and_elim_left _ ih => exact .and_elim_left ih
  | and_elim_right _ ih => exact .and_elim_right ih
  | or_inl _ ih => exact .or_inl ih
  | or_inr _ ih => exact .or_inr ih
  | or_elim _ _ _ ih0 ih1 ih2 => exact .or_elim ih0 ih1 ih2
  | imp_intro _ ih => exact .imp_intro ih
  | imp_elim _ _ ih1 ih2 => exact .imp_elim ih1 ih2
  | allNat_intro _ ih => exact .allNat_intro ih
  | allNat_elim t _ ih => exact .allNat_elim t ih
  | exNat_intro t _ ih => exact .exNat_intro t ih
  | exNat_elim _ _ ih1 ih2 => exact .exNat_elim ih1 ih2
  | allSet_intro _ ih => exact .allSet_intro ih
  | allSet_elim j _ ih => exact .allSet_elim j ih
  | exSet_intro j _ ih => exact .exSet_intro j ih
  | exSet_elim _ _ ih1 ih2 => exact .exSet_elim ih1 ih2
  | eq_refl t => exact .eq_refl t
  | eq_subst φ _ _ ih1 ih2 => exact .eq_subst φ ih1 ih2
  | ax_zero_ne_succ t => exact .ax_zero_ne_succ t
  | ax_succ_inj t₁ t₂ => exact .ax_succ_inj t₁ t₂
  | ax_fst_pair a b => exact .ax_fst_pair a b
  | ax_snd_pair a b => exact .ax_snd_pair a b
  | ax_pair_eta t => exact .ax_pair_eta t
  | ax_pair_numeral m n => exact .ax_pair_numeral m n
  | ax_pair_szudzik a b => exact .ax_pair_szudzik a b
  | ax_primrec_zero t => exact .ax_primrec_zero t
  | ax_primrec_succ t => exact .ax_primrec_succ t
  | ax_primrec_id t => exact .ax_primrec_id t
  | ax_primrec_fst t => exact .ax_primrec_fst t
  | ax_primrec_snd t => exact .ax_primrec_snd t
  | ax_primrec_pair f g t => exact .ax_primrec_pair f g t
  | ax_primrec_comp f g t => exact .ax_primrec_comp f g t
  | ax_primrec_prec_zero g h x => exact .ax_primrec_prec_zero g h x
  | ax_primrec_prec_succ g h x y => exact .ax_primrec_prec_succ g h x y
  | ax_ind φ => exact .ax_ind φ
  | ax_arith_ca φ ha => exact .ax_arith_ca φ ha
  | ax_delta12_ca σ π hd12 hs hp => exact .ax_delta12_ca σ π (hS.1 hd12) hs hp
  | ax_bi rIdx φ hbi => exact .ax_bi rIdx φ (hS.2 hbi)

/-- Every `Arith2System` packages into a `Pi01Theory` via `arith2Pi01Form`. -/
def Arith2System.toPi01Theory (S : Arith2System) : Pi01Theory where
  provesPi01Set := {p | Arith2Proves S [] (arith2Pi01Form p)}
  provesPi01_zero := .allNat_intro (.ax_primrec_zero (.nvar 0))

/-- Syntactic equivalence between `S.toPi01Theory.ProvesBot` and derivability of `.bot`. -/
@[simp]
theorem Arith2System.toPi01Theory_provesBot (S : Arith2System) :
    S.toPi01Theory.ProvesBot ↔ Arith2Proves S [] .bot := by
  refine ⟨fun h1 ↦ ?_, fun hbot ↦ .bot_elim hbot⟩
  have h0 := Arith2Proves.allNat_elim .zero h1
  have h0' : Arith2Proves S []
      ((Arith2Form.eq (.nvar 0) .zero).substNat0 (.primrec (.comp .succ .zero) .zero)) := h0
  have hcomp := Arith2Proves.ax_primrec_comp (S := S) (Γ := []) .succ .zero .zero
  have heq1 : Arith2Proves S []
      ((Arith2Form.eq (.nvar 0) .zero).substNat0 (.primrec .succ (.primrec .zero .zero))) :=
    Arith2Proves.eq_subst (.eq (.nvar 0) .zero) hcomp h0'
  have heq2 : Arith2Proves S [] (.eq (.succ (.primrec .zero .zero)) .zero) :=
    Arith2Proves.eq_subst (.eq (.nvar 0) .zero) (.ax_primrec_succ (.primrec .zero .zero)) heq1
  exact .imp_elim (.ax_zero_ne_succ _) heq2

/-- Syntactic $\Pi^0_1$ reducibility of `aca0Base` to `delta12CaBi`. -/
theorem aca0Base_pi01Reducible_delta12CaBi :
    Pi01Reducible Arith2System.aca0Base.toPi01Theory Arith2System.delta12CaBi.toPi01Theory :=
  fun _ hp ↦ Arith2Proves.mono (S₁ := .aca0Base) (S₂ := .delta12CaBi)
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ hp

/-! #### Standard-Model Soundness of $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$ -/

private def consAEnv {α : Type*} (v : α) (env : ℕ → α) : ℕ → α
  | 0 => v
  | i + 1 => env i

private def prependAEnv {α : Type*} : List α → (ℕ → α) → (ℕ → α)
  | [], env => env
  | v :: vs, env => consAEnv v (prependAEnv vs env)

private theorem prependAEnv_add {α : Type*} (ws : List α) (env : ℕ → α) (i : ℕ) :
    prependAEnv ws env (i + ws.length) = env i := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem prependAEnv_lt {α : Type*} :
    ∀ (ws : List α) (env₁ env₂ : ℕ → α) {i : ℕ}, i < ws.length →
      prependAEnv ws env₁ i = prependAEnv ws env₂ i
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ws, env₁, env₂, _ + 1, hi =>
    prependAEnv_lt ws env₁ env₂ (Nat.lt_of_succ_lt_succ hi)

private def evalArith2Term (nenv : ℕ → ℕ) : Arith2Term → ℕ
  | .nvar i => nenv i
  | .zero => 0
  | .succ t => evalArith2Term nenv t + 1
  | .pair a b => Nat.pair (evalArith2Term nenv a) (evalArith2Term nenv b)
  | .fst t => (evalArith2Term nenv t).unpair.1
  | .snd t => (evalArith2Term nenv t).unpair.2
  | .primrec p t => p.eval (evalArith2Term nenv t)

private def HoldsArith2 (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ) : Arith2Form → Prop
  | .bot => False
  | .eq t₁ t₂ => evalArith2Term nenv t₁ = evalArith2Term nenv t₂
  | .mem t j => evalArith2Term nenv t ∈ senv j
  | .and φ ψ => HoldsArith2 nenv senv φ ∧ HoldsArith2 nenv senv ψ
  | .or φ ψ => HoldsArith2 nenv senv φ ∨ HoldsArith2 nenv senv ψ
  | .imp φ ψ => HoldsArith2 nenv senv φ → HoldsArith2 nenv senv ψ
  | .allNat body => ∀ n : ℕ, HoldsArith2 (consAEnv n nenv) senv body
  | .exNat body => ∃ n : ℕ, HoldsArith2 (consAEnv n nenv) senv body
  | .allSet body => ∀ X : Set ℕ, HoldsArith2 nenv (consAEnv X senv) body
  | .exSet body => ∃ X : Set ℕ, HoldsArith2 nenv (consAEnv X senv) body

private theorem evalArith2Term_shiftNat :
    ∀ (t : Arith2Term) (ws : List ℕ) (v : ℕ) (nenv : ℕ → ℕ),
      evalArith2Term (prependAEnv ws (consAEnv v nenv)) (t.shiftNat 1 ws.length) =
        evalArith2Term (prependAEnv ws nenv) t
  | .nvar i, ws, _, nenv => by
    dsimp only [Arith2Term.shiftNat]
    split_ifs with hlt
    · dsimp only [evalArith2Term]; exact prependAEnv_lt ws _ _ hlt
    · dsimp only [evalArith2Term]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      have h1 : ws.length + k + 1 = (k + 1) + ws.length := by omega
      have h2 : ws.length + k = k + ws.length := by omega
      rw [h1, h2, prependAEnv_add, prependAEnv_add]
      rfl
  | .zero, _, _, _ => rfl
  | .succ t, ws, v, nenv => by simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat t]
  | .pair a b, ws, v, nenv => by
    simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat a, evalArith2Term_shiftNat b]
  | .fst t, ws, v, nenv => by simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat t]
  | .snd t, ws, v, nenv => by simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat t]
  | .primrec p t, ws, v, nenv => by
    simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat t]

private theorem evalArith2Term_shiftNat_len :
    ∀ (t : Arith2Term) (ws : List ℕ) (nenv : ℕ → ℕ),
      evalArith2Term (prependAEnv ws nenv) (t.shiftNat ws.length 0) = evalArith2Term nenv t
  | .nvar i, ws, nenv => by
    dsimp only [Arith2Term.shiftNat]
    have h0 : ¬ i < 0 := Nat.not_lt_zero i
    simp only [h0, ↓reduceIte, evalArith2Term, prependAEnv_add]
  | .zero, _, _ => rfl
  | .succ t, ws, nenv => by
    simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat_len t]
  | .pair a b, ws, nenv => by
    simp [Arith2Term.shiftNat, evalArith2Term,
      evalArith2Term_shiftNat_len a, evalArith2Term_shiftNat_len b]
  | .fst t, ws, nenv => by simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat_len t]
  | .snd t, ws, nenv => by simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat_len t]
  | .primrec p t, ws, nenv => by
    simp [Arith2Term.shiftNat, evalArith2Term, evalArith2Term_shiftNat_len t]

private theorem holdsArith2_shiftNat :
    ∀ (φ : Arith2Form) (ws : List ℕ) (v : ℕ) (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ),
      HoldsArith2 (prependAEnv ws (consAEnv v nenv)) senv (φ.shiftNat 1 ws.length) ↔
        HoldsArith2 (prependAEnv ws nenv) senv φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq t₁ t₂, ws, v, nenv, senv => by
    simp [Arith2Form.shiftNat, HoldsArith2, evalArith2Term_shiftNat]
  | .mem t j, ws, v, nenv, senv => by
    simp [Arith2Form.shiftNat, HoldsArith2, evalArith2Term_shiftNat]
  | .and φ ψ, ws, v, nenv, senv =>
    and_congr (holdsArith2_shiftNat φ ws v nenv senv) (holdsArith2_shiftNat ψ ws v nenv senv)
  | .or φ ψ, ws, v, nenv, senv =>
    or_congr (holdsArith2_shiftNat φ ws v nenv senv) (holdsArith2_shiftNat ψ ws v nenv senv)
  | .imp φ ψ, ws, v, nenv, senv =>
    imp_congr (holdsArith2_shiftNat φ ws v nenv senv) (holdsArith2_shiftNat ψ ws v nenv senv)
  | .allNat body, ws, v, nenv, senv =>
    forall_congr' fun n ↦ holdsArith2_shiftNat body (n :: ws) v nenv senv
  | .exNat body, ws, v, nenv, senv =>
    exists_congr fun n ↦ holdsArith2_shiftNat body (n :: ws) v nenv senv
  | .allSet body, ws, v, nenv, senv =>
    forall_congr' fun X ↦ holdsArith2_shiftNat body ws v nenv (consAEnv X senv)
  | .exSet body, ws, v, nenv, senv =>
    exists_congr fun X ↦ holdsArith2_shiftNat body ws v nenv (consAEnv X senv)

private theorem evalArith2Term_substNatAt :
    ∀ (t : Arith2Term) (ws : List ℕ) (s : Arith2Term) (nenv : ℕ → ℕ),
      evalArith2Term (prependAEnv ws nenv) (t.substNatAt ws.length s) =
        evalArith2Term (prependAEnv ws (consAEnv (evalArith2Term nenv s) nenv)) t
  | .nvar i, ws, s, nenv => by
    dsimp only [Arith2Term.substNatAt]
    split_ifs with hlt heq
    · dsimp only [evalArith2Term]; exact prependAEnv_lt ws _ _ hlt
    · subst heq
      rw [evalArith2Term_shiftNat_len s ws nenv]
      dsimp only [evalArith2Term]
      have h0 : ws.length = 0 + ws.length := by omega
      rw [h0, prependAEnv_add]; rfl
    · dsimp only [evalArith2Term]
      have hgt : ws.length < i := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
      have h1 : ws.length + 1 + k - 1 = k + ws.length := by omega
      have h2 : ws.length + 1 + k = (k + 1) + ws.length := by omega
      rw [h1, h2, prependAEnv_add, prependAEnv_add]; rfl
  | .zero, _, _, _ => rfl
  | .succ t, ws, s, nenv => by
    simp [Arith2Term.substNatAt, evalArith2Term, evalArith2Term_substNatAt t]
  | .pair a b, ws, s, nenv => by
    simp [Arith2Term.substNatAt, evalArith2Term,
      evalArith2Term_substNatAt a, evalArith2Term_substNatAt b]
  | .fst t, ws, s, nenv => by
    simp [Arith2Term.substNatAt, evalArith2Term, evalArith2Term_substNatAt t]
  | .snd t, ws, s, nenv => by
    simp [Arith2Term.substNatAt, evalArith2Term, evalArith2Term_substNatAt t]
  | .primrec p t, ws, s, nenv => by
    simp [Arith2Term.substNatAt, evalArith2Term, evalArith2Term_substNatAt t]

private theorem holdsArith2_substNatAt :
    ∀ (φ : Arith2Form) (ws : List ℕ) (s : Arith2Term) (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ),
      HoldsArith2 (prependAEnv ws nenv) senv (φ.substNatAt ws.length s) ↔
        HoldsArith2 (prependAEnv ws (consAEnv (evalArith2Term nenv s) nenv)) senv φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq t₁ t₂, ws, s, nenv, senv => by
    simp [Arith2Form.substNatAt, HoldsArith2, evalArith2Term_substNatAt]
  | .mem t j, ws, s, nenv, senv => by
    simp [Arith2Form.substNatAt, HoldsArith2, evalArith2Term_substNatAt]
  | .and φ ψ, ws, s, nenv, senv =>
    and_congr (holdsArith2_substNatAt φ ws s nenv senv) (holdsArith2_substNatAt ψ ws s nenv senv)
  | .or φ ψ, ws, s, nenv, senv =>
    or_congr (holdsArith2_substNatAt φ ws s nenv senv) (holdsArith2_substNatAt ψ ws s nenv senv)
  | .imp φ ψ, ws, s, nenv, senv =>
    imp_congr (holdsArith2_substNatAt φ ws s nenv senv) (holdsArith2_substNatAt ψ ws s nenv senv)
  | .allNat body, ws, s, nenv, senv =>
    forall_congr' fun n ↦ holdsArith2_substNatAt body (n :: ws) s nenv senv
  | .exNat body, ws, s, nenv, senv =>
    exists_congr fun n ↦ holdsArith2_substNatAt body (n :: ws) s nenv senv
  | .allSet body, ws, s, nenv, senv =>
    forall_congr' fun X ↦ holdsArith2_substNatAt body ws s nenv (consAEnv X senv)
  | .exSet body, ws, s, nenv, senv =>
    exists_congr fun X ↦ holdsArith2_substNatAt body ws s nenv (consAEnv X senv)

private theorem holdsArith2_shiftSet :
    ∀ (φ : Arith2Form) (ws : List (Set ℕ)) (X : Set ℕ) (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ),
      HoldsArith2 nenv (prependAEnv ws (consAEnv X senv)) (φ.shiftSet 1 ws.length) ↔
        HoldsArith2 nenv (prependAEnv ws senv) φ
  | .bot, _, _, _, _ | .eq _ _, _, _, _, _ => Iff.rfl
  | .mem t j, ws, X, nenv, senv => by
    dsimp only [Arith2Form.shiftSet, HoldsArith2]
    have heq : prependAEnv ws (consAEnv X senv) (if j < ws.length then j else j + 1) =
        prependAEnv ws senv j := by
      split_ifs with hlt
      · exact prependAEnv_lt ws _ _ hlt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
        have h1 : ws.length + k + 1 = (k + 1) + ws.length := by omega
        have h2 : ws.length + k = k + ws.length := by omega
        rw [h1, h2, prependAEnv_add, prependAEnv_add]; rfl
    rw [heq]
  | .and φ ψ, ws, X, nenv, senv =>
    and_congr (holdsArith2_shiftSet φ ws X nenv senv) (holdsArith2_shiftSet ψ ws X nenv senv)
  | .or φ ψ, ws, X, nenv, senv =>
    or_congr (holdsArith2_shiftSet φ ws X nenv senv) (holdsArith2_shiftSet ψ ws X nenv senv)
  | .imp φ ψ, ws, X, nenv, senv =>
    imp_congr (holdsArith2_shiftSet φ ws X nenv senv) (holdsArith2_shiftSet ψ ws X nenv senv)
  | .allNat body, ws, X, nenv, senv =>
    forall_congr' fun n ↦ holdsArith2_shiftSet body ws X (consAEnv n nenv) senv
  | .exNat body, ws, X, nenv, senv =>
    exists_congr fun n ↦ holdsArith2_shiftSet body ws X (consAEnv n nenv) senv
  | .allSet body, ws, X, nenv, senv =>
    forall_congr' fun Y ↦ holdsArith2_shiftSet body (Y :: ws) X nenv senv
  | .exSet body, ws, X, nenv, senv =>
    exists_congr fun Y ↦ holdsArith2_shiftSet body (Y :: ws) X nenv senv

private theorem holdsArith2_substSetAt :
    ∀ (φ : Arith2Form) (ws : List (Set ℕ)) (target : ℕ) (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ),
      HoldsArith2 nenv (prependAEnv ws senv) (φ.substSetAt ws.length target) ↔
        HoldsArith2 nenv (prependAEnv ws (consAEnv (senv target) senv)) φ
  | .bot, _, _, _, _ | .eq _ _, _, _, _, _ => Iff.rfl
  | .mem t j, ws, target, nenv, senv => by
    dsimp only [Arith2Form.substSetAt, HoldsArith2]
    have heq : prependAEnv ws senv
        (if j < ws.length then j else if j = ws.length then target + ws.length else j - 1) =
        prependAEnv ws (consAEnv (senv target) senv) j := by
      split_ifs with hlt heq'
      · exact prependAEnv_lt ws _ _ hlt
      · subst heq'
        have h0 : ws.length = 0 + ws.length := by omega
        rw [prependAEnv_add, h0, prependAEnv_add]; rfl
      · have hgt : ws.length < j := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
        have h1 : ws.length + 1 + k - 1 = k + ws.length := by omega
        have h2 : ws.length + 1 + k = (k + 1) + ws.length := by omega
        rw [h1, h2, prependAEnv_add, prependAEnv_add]; rfl
    rw [heq]
  | .and φ ψ, ws, target, nenv, senv =>
    and_congr (holdsArith2_substSetAt φ ws target nenv senv)
      (holdsArith2_substSetAt ψ ws target nenv senv)
  | .or φ ψ, ws, target, nenv, senv =>
    or_congr (holdsArith2_substSetAt φ ws target nenv senv)
      (holdsArith2_substSetAt ψ ws target nenv senv)
  | .imp φ ψ, ws, target, nenv, senv =>
    imp_congr (holdsArith2_substSetAt φ ws target nenv senv)
      (holdsArith2_substSetAt ψ ws target nenv senv)
  | .allNat body, ws, target, nenv, senv =>
    forall_congr' fun n ↦ holdsArith2_substSetAt body ws target (consAEnv n nenv) senv
  | .exNat body, ws, target, nenv, senv =>
    exists_congr fun n ↦ holdsArith2_substSetAt body ws target (consAEnv n nenv) senv
  | .allSet body, ws, target, nenv, senv =>
    forall_congr' fun Y ↦ holdsArith2_substSetAt body (Y :: ws) target nenv senv
  | .exSet body, ws, target, nenv, senv =>
    exists_congr fun Y ↦ holdsArith2_substSetAt body (Y :: ws) target nenv senv

private theorem holds_arith2Proves {S : Arith2System} {Γ : List Arith2Form} {φ : Arith2Form}
    (hd : Arith2Proves S Γ φ) (nenv : ℕ → ℕ) (senv : ℕ → Set ℕ)
    (hΓ : ∀ χ ∈ Γ, HoldsArith2 nenv senv χ) : HoldsArith2 nenv senv φ := by
  classical
  induction hd generalizing nenv senv with
  | hyp hm => exact hΓ _ hm
  | bot_elim _ ih => exact False.elim (ih nenv senv hΓ)
  | dne _ ih => exact Classical.byContradiction (ih nenv senv hΓ)
  | and_intro _ _ ih1 ih2 => exact ⟨ih1 nenv senv hΓ, ih2 nenv senv hΓ⟩
  | and_elim_left _ ih => exact (ih nenv senv hΓ).1
  | and_elim_right _ ih => exact (ih nenv senv hΓ).2
  | or_inl _ ih => exact Or.inl (ih nenv senv hΓ)
  | or_inr _ ih => exact Or.inr (ih nenv senv hΓ)
  | or_elim _ _ _ ih0 ih1 ih2 =>
    rcases ih0 nenv senv hΓ with h | h
    · exact ih1 nenv senv (List.forall_mem_cons.2 ⟨h, hΓ⟩)
    · exact ih2 nenv senv (List.forall_mem_cons.2 ⟨h, hΓ⟩)
  | imp_intro _ ih => exact fun h ↦ ih nenv senv (List.forall_mem_cons.2 ⟨h, hΓ⟩)
  | imp_elim _ _ ih1 ih2 => exact (ih1 nenv senv hΓ) (ih2 nenv senv hΓ)
  | allNat_intro _ ih =>
    intro n
    refine ih (consAEnv n nenv) senv fun _ h ↦ ?_
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsArith2_shiftNat θ [] n nenv senv).2 (hΓ θ hθ)
  | allNat_elim t _ ih =>
    exact (holdsArith2_substNatAt _ [] t nenv senv).2 (ih nenv senv hΓ (evalArith2Term nenv t))
  | exNat_intro t _ ih =>
    exact ⟨evalArith2Term nenv t, (holdsArith2_substNatAt _ [] t nenv senv).1 (ih nenv senv hΓ)⟩
  | exNat_elim _ _ ih1 ih2 =>
    obtain ⟨n, hn⟩ := ih1 nenv senv hΓ
    refine (holdsArith2_shiftNat _ [] n nenv senv).1 (ih2 (consAEnv n nenv) senv ?_)
    refine List.forall_mem_cons.2 ⟨hn, fun _ h ↦ ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsArith2_shiftNat θ [] n nenv senv).2 (hΓ θ hθ)
  | allSet_intro _ ih =>
    intro X
    refine ih nenv (consAEnv X senv) fun _ h ↦ ?_
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsArith2_shiftSet θ [] X nenv senv).2 (hΓ θ hθ)
  | allSet_elim target _ ih =>
    exact (holdsArith2_substSetAt _ [] target nenv senv).2 (ih nenv senv hΓ (senv target))
  | exSet_intro target _ ih =>
    exact ⟨senv target, (holdsArith2_substSetAt _ [] target nenv senv).1 (ih nenv senv hΓ)⟩
  | exSet_elim _ _ ih1 ih2 =>
    obtain ⟨X, hX⟩ := ih1 nenv senv hΓ
    refine (holdsArith2_shiftSet _ [] X nenv senv).1 (ih2 nenv (consAEnv X senv) ?_)
    refine List.forall_mem_cons.2 ⟨hX, fun _ h ↦ ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 h
    exact (holdsArith2_shiftSet θ [] X nenv senv).2 (hΓ θ hθ)
  | eq_refl _ => rfl
  | eq_subst φ _ _ ih1 ih2 =>
    have heq := ih1 nenv senv hΓ
    have h1 := (holdsArith2_substNatAt φ [] _ nenv senv).1 (ih2 nenv senv hΓ)
    rw [heq] at h1
    exact (holdsArith2_substNatAt φ [] _ nenv senv).2 h1
  | ax_zero_ne_succ _ => exact Nat.succ_ne_zero _
  | ax_succ_inj _ _ => exact Nat.succ.inj
  | ax_fst_pair _ _ => dsimp only [HoldsArith2, evalArith2Term]; simp
  | ax_snd_pair _ _ => dsimp only [HoldsArith2, evalArith2Term]; simp
  | ax_pair_eta _ => exact Nat.pair_unpair _
  | ax_pair_numeral m n =>
    have hnum : ∀ k, evalArith2Term nenv (.numeral k) = k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ j ih => exact congrArg (· + 1) ih
    dsimp only [HoldsArith2, evalArith2Term]
    rw [hnum m, hnum n, hnum (Nat.pair m n)]
  | ax_pair_szudzik _ _ =>
    dsimp only [HoldsArith2, evalArith2Term]
    exact (eval_szudzikPairPrimrec _).symm
  | ax_primrec_zero _ => rfl
  | ax_primrec_succ _ => rfl
  | ax_primrec_id _ => rfl
  | ax_primrec_fst _ => rfl
  | ax_primrec_snd _ => rfl
  | ax_primrec_pair _ _ _ => rfl
  | ax_primrec_comp _ _ _ => rfl
  | ax_primrec_prec_zero _ _ _ =>
    dsimp only [HoldsArith2, evalArith2Term]; simp
  | ax_primrec_prec_succ _ _ _ _ =>
    dsimp only [HoldsArith2, evalArith2Term]; simp
  | ax_ind φ =>
    intro h0 hstep n
    induction n with
    | zero => exact (holdsArith2_substNatAt φ [] .zero nenv senv).1 h0
    | succ k ih =>
      have hk := hstep k ih
      have hsub := (holdsArith2_substNatAt (φ.shiftNat 1 1) [] (.succ (.nvar 0))
        (consAEnv k nenv) senv).1 hk
      exact (holdsArith2_shiftNat φ [k + 1] k nenv senv).1 hsub
  | ax_arith_ca φ _ =>
    let Z : Set ℕ := { n : ℕ | HoldsArith2 (consAEnv n nenv) senv φ }
    refine ⟨Z, fun n ↦ ?_⟩
    have hsh := holdsArith2_shiftSet φ [] Z (consAEnv n nenv) senv
    exact ⟨fun hn ↦ hsh.2 hn, fun hφ ↦ hsh.1 hφ⟩
  | ax_delta12_ca σ _ _ _ _ =>
    intro _
    let Z : Set ℕ := { n : ℕ | HoldsArith2 (consAEnv n nenv) senv σ }
    refine ⟨Z, fun n ↦ ?_⟩
    have hsh := holdsArith2_shiftSet σ [] Z (consAEnv n nenv) senv
    exact ⟨fun hn ↦ hsh.2 hn, fun hσ ↦ hsh.1 hσ⟩
  | ax_bi rIdx φ _ =>
    intro hwf hprog
    have wfR : WellFounded (fun y x : ℕ ↦ Nat.pair y x ∈ senv rIdx) := by
      rw [WellFounded.wellFounded_iff_has_min]
      intro Y hY
      obtain ⟨x, hxY, hmin⟩ := hwf Y hY
      exact ⟨x, hxY, fun y hyY hyx ↦ hmin y hyx hyY⟩
    intro n
    refine wfR.induction n fun x ih ↦ hprog x fun y hyx ↦ ?_
    exact (holdsArith2_shiftNat φ [y] x nenv senv).2 (ih y hyx)

/-- Standard second-order arithmetic on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ witnesses
$\Pi^0_1$-soundness of $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$. -/
theorem delta12CaBi_isPi01Sound : Arith2System.delta12CaBi.toPi01Theory.IsPi01Sound := by
  intro p hp n
  have h := holds_arith2Proves hp (fun _ ↦ 0) (fun _ ↦ ∅) (by simp)
  exact h n

/-- Syntactic consistency of $\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$. -/
theorem delta12CaBi_isConsistent : Arith2System.delta12CaBi.toPi01Theory.IsConsistent :=
  delta12CaBi_isPi01Sound.isConsistent

/-- Sharpness obstruction: an inconsistent extension is not $\Pi^0_1$-reducible to
$\Delta^1_2\text{-}\mathsf{CA} + \mathsf{BI}$. -/
theorem not_pi01Reducible_inconsistent_delta12CaBi :
    ¬ Pi01Reducible inconsistentPi01Theory Arith2System.delta12CaBi.toPi01Theory :=
  not_pi01Reducible_inconsistent_of_isConsistent delta12CaBi_isConsistent

/-- Hypothesis-sharpness obstruction: over the empty second-order domain $\mathcal{M} = \emptyset$,
even the $\Delta^1_2$ comprehension instance $\sigma(n) = \pi(n) \coloneqq (0 = 0)$ fails. -/
theorem not_arith2Delta12Comp_empty :
    ¬ ∃ Z ∈ (∅ : Set (Set ℕ)), ∀ n : ℕ, n ∈ Z ↔ (0 : ℕ) = 0 := by
  rintro ⟨_, hZ, _⟩
  exact hZ

end PaperLib.ConstructiveStrength
