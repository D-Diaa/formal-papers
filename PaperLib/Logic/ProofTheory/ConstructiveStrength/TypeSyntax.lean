module

public import PaperLib.Computability.Primrec.NormalForm
public import PaperLib.Logic.ProofTheory.ConstructiveStrength.Defs

/-!
# Pure De Bruijn Syntax for Martin-Löf Type Theories

This module defines the pure object-level De Bruijn syntax and eliminator type schemata shared by
the family of intensional Martin-Löf type theories with inductive basic covers, coinductive
positivity relations, Palmgren's superuniverse operator, Aczel's iterative sets, and formal
Church's Thesis:

- pure untyped De Bruijn pre-terms `PaperLib.ConstructiveStrength.MLTerm` (with `MLTerm.lam` as
  sole binder), including Cantor natural-number pairing `MLTerm.natPair`, numeral embedding
  `MLTerm.numeral`, the concrete primitive-recursive Kleene $T$-predicate expression
  `PaperLib.ConstructiveStrength.kleeneTPrimrec`, and the superuniverse domain code `MLTerm.uDom`;
- atomic value classification `MLTerm.IsAtom`, free-variable and under-$\lambda$ checks
  (`MLTerm.hasVar`, `MLTerm.NoVarUnderLam`), De Bruijn shifting `MLTerm.shift`, and capture-avoiding
  substitution `MLTerm.substAt`, `MLTerm.subst0`, `MLTerm.subst2`;
- pure De Bruijn pre-types `PaperLib.ConstructiveStrength.MLType` with shifting and substitution;
- derived type schemata (`nonDepPi`, `nonDepSigma`, `sCombType`, `kleeneTType`, `ctTypeFor`,
  `axCovCType`, `indCovQ1Type`, `indCovQ2Type`, `coindAx2Type`, `coindQ2Type`, `wElimStepType`,
  `elimVStepType`, `mlPi01Type`) and closed-combinator recursion-step helpers (`wElimChild`,
  `elimVChild`, `indCovChildComb`, `indCovChild`).

## Main definitions

- `PaperLib.ConstructiveStrength.MLTerm`, `PaperLib.ConstructiveStrength.MLTerm.numeral`,
  `PaperLib.ConstructiveStrength.MLTerm.IsAtom`, `PaperLib.ConstructiveStrength.MLTerm.hasVar`,
  `PaperLib.ConstructiveStrength.MLTerm.NoVarUnderLam`,
  `PaperLib.ConstructiveStrength.MLTerm.shift`, `PaperLib.ConstructiveStrength.MLTerm.substAt`,
  `PaperLib.ConstructiveStrength.MLTerm.subst0`, `PaperLib.ConstructiveStrength.MLTerm.subst2`.
- `PaperLib.ConstructiveStrength.MLType`,
  `PaperLib.ConstructiveStrength.MLType.NoVarUnderLam`,
  `PaperLib.ConstructiveStrength.MLType.shift`, `PaperLib.ConstructiveStrength.MLType.substAt`,
  `PaperLib.ConstructiveStrength.MLType.subst0`, `PaperLib.ConstructiveStrength.MLType.subst2`.
- `PaperLib.ConstructiveStrength.kleeneTPrimrec`,
  `PaperLib.ConstructiveStrength.nonDepPi`, `PaperLib.ConstructiveStrength.nonDepSigma`,
  `PaperLib.ConstructiveStrength.sCombType`, `PaperLib.ConstructiveStrength.kleeneTType`,
  `PaperLib.ConstructiveStrength.ctTypeFor`, `PaperLib.ConstructiveStrength.axCovCType`,
  `PaperLib.ConstructiveStrength.indCovQ1Type`, `PaperLib.ConstructiveStrength.indCovQ2Type`,
  `PaperLib.ConstructiveStrength.coindAx2Type`, `PaperLib.ConstructiveStrength.coindQ2Type`,
  `PaperLib.ConstructiveStrength.wElimStepType`, `PaperLib.ConstructiveStrength.elimVStepType`,
  `PaperLib.ConstructiveStrength.mlPi01Type`,
  `PaperLib.ConstructiveStrength.wElimChild`, `PaperLib.ConstructiveStrength.elimVChild`,
  `PaperLib.ConstructiveStrength.indCovChildComb`, `PaperLib.ConstructiveStrength.indCovChild`.

## Main results

- `PaperLib.ConstructiveStrength.MLTerm.numeral_shift`,
  `PaperLib.ConstructiveStrength.MLTerm.numeral_substAt`.
- `PaperLib.ConstructiveStrength.natPrimrec_kleeneTChar`,
  `PaperLib.ConstructiveStrength.eval_kleeneTPrimrec`.

## References

- N. G. de Bruijn, *Lambda calculus notation with nameless dummies, a tool for automatic formula
  manipulation, with application to the Church-Rosser theorem*, Indagationes Mathematicae (1972),
  `doi:10.1016/1385-7258(72)90034-0`.
- E. Palmgren, *On universes in type theory*, in *Twenty-Five Years of Constructive Type Theory*,
  Oxford University Press (1998), `doi:10.1093/oso/9780198501275.003.0012`.
- M. E. Maietti, S. Maschio, and M. Rathjen, *A realizability semantics for inductive formal
  topologies, Church's Thesis and Axiom of Choice*, Logical Methods in Computer Science (2021),
  `doi:10.23638/lmcs-17(2:21)2021`.

## Tags

proof theory, Martin-Löf type theory, De Bruijn syntax, Kleene T-predicate, realizability
-/

public section

namespace PaperLib.ConstructiveStrength

/-! ### 1. Pure De Bruijn Pre-Terms and Pre-Types -/

/-- Pure De Bruijn pre-terms of Martin-Löf type theories with inductive covers, coinductive
positivity relations, superuniverses, Aczel iterative sets, and formal Church's Thesis.
`MLTerm.lam` is the sole variable-binding constructor in `MLTerm`. -/
inductive MLTerm : Type
  | var (i : ℕ) : MLTerm
  | lam (body : MLTerm) : MLTerm
  | iComb : MLTerm
  | kComb : MLTerm
  | sComb : MLTerm
  | app (f a : MLTerm) : MLTerm
  | abort (e : MLTerm) : MLTerm
  | star : MLTerm
  | unitElim (c u : MLTerm) : MLTerm
  | zero : MLTerm
  | succ (t : MLTerm) : MLTerm
  | natElim (z s n : MLTerm) : MLTerm
  /-- Cantor natural-number pairing $\langle a, b \rangle : \mathsf{N}$. -/
  | natPair (a b : MLTerm) : MLTerm
  | primrecApp (p : PrimrecTerm) (t : MLTerm) : MLTerm
  | kleeneTBool (e x z : MLTerm) : MLTerm
  | pair (a b : MLTerm) : MLTerm
  | fst (p : MLTerm) : MLTerm
  | snd (p : MLTerm) : MLTerm
  | inl (a : MLTerm) : MLTerm
  | inr (b : MLTerm) : MLTerm
  | sumElim (f g s : MLTerm) : MLTerm
  | refl (a : MLTerm) : MLTerm
  | idElim (d a b p : MLTerm) : MLTerm
  | codeEmpty : MLTerm
  | codeUnit : MLTerm
  | codeNat : MLTerm
  | codePi (a f : MLTerm) : MLTerm
  | codeSigma (a f : MLTerm) : MLTerm
  | codeSum (a b : MLTerm) : MLTerm
  | codeId (a x y : MLTerm) : MLTerm
  | codeW (a b : MLTerm) : MLTerm
  | wSup (x f : MLTerm) : MLTerm
  | wElim (h w : MLTerm) : MLTerm
  /-- Inductive basic cover code $a \widehat{\triangleleft}_{s,i,c} v : \mathcal{U}$. -/
  | codeIndCov (s i c v a : MLTerm) : MLTerm
  /-- Reflexivity constructor $\mathsf{rf}(a, r)$ of $a \triangleleft_{s,i,c} v$. -/
  | indCovRf (a r : MLTerm) : MLTerm
  /-- Infinity/transitivity constructor $\mathsf{tr}(a, j, r)$ of $a \triangleleft_{s,i,c} v$. -/
  | indCovTr (a j r : MLTerm) : MLTerm
  /-- Proof-dependent eliminator $\mathsf{indCovElim}(q_1, q_2, a, p)$ for basic covers. -/
  | indCovElim (q₁ q₂ a p : MLTerm) : MLTerm
  /-- Coinductive positivity code $a \widehat{\ltimes}_{s,i,c} v : \mathcal{U}$. -/
  | codeCoindPos (s i c v a : MLTerm) : MLTerm
  /-- Coinductive positivity coreflexivity projection $\mathsf{ax}_1(a, q)$. -/
  | coindAx1 (a q : MLTerm) : MLTerm
  /-- Coinductive positivity monotonicity transition $\mathsf{ax}_2(a, j, q)$. -/
  | coindAx2 (a j q : MLTerm) : MLTerm
  /-- Coinductive positivity coinduction witness $\mathsf{ax}_3(s, i, c, a, m, q_1, q_2)$. -/
  | coindAx3 (s i c a m q₁ q₂ : MLTerm) : MLTerm
  /-- Superuniverse operator code $\mathbf{u}(a, b) : \mathcal{S}$. -/
  | codeSuperUniv (a b : MLTerm) : MLTerm
  /-- Subuniverse reflection $\mathsf{j}(c) : \mathcal{S}$ for
  $c : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | subInj (c : MLTerm) : MLTerm
  /-- Superuniverse domain code $\mathsf{uDom}(a) : \mathsf{T}(\mathbf{u}(a, b))$ for the
  base index type $A$ in Palmgren's superuniverse $\mathbf{U}(A, B)$. -/
  | uDom (a : MLTerm) : MLTerm
  /-- Base family code $\mathsf{uBase}(b, z) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uBase (b z : MLTerm) : MLTerm
  /-- Subuniverse empty code $\mathsf{uEmpty} : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uEmpty : MLTerm
  /-- Subuniverse unit code $\mathsf{uUnit} : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uUnit : MLTerm
  /-- Subuniverse natural-number code $\mathsf{uNat} : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uNat : MLTerm
  /-- Subuniverse $\Pi$-code $\mathsf{uPi}(c, g) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uPi (c g : MLTerm) : MLTerm
  /-- Subuniverse $\Sigma$-code $\mathsf{uSigma}(c, g) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uSigma (c g : MLTerm) : MLTerm
  /-- Subuniverse coproduct code $\mathsf{uSum}(c_1, c_2) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uSum (c₁ c₂ : MLTerm) : MLTerm
  /-- Subuniverse identity code $\mathsf{uId}(c, x, y) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uId (c x y : MLTerm) : MLTerm
  /-- Subuniverse well-founded tree code $\mathsf{uW}(c, g) : \mathsf{T}(\mathbf{u}(a, b))$. -/
  | uW (c g : MLTerm) : MLTerm
  /-- Aczel iterative set constructor $\mathsf{sup}_V(a, f) : V$. -/
  | supV (a f : MLTerm) : MLTerm
  /-- Aczel iterative set eliminator $\mathsf{elim}_V(h, v)$. -/
  | elimV (h v : MLTerm) : MLTerm
  /-- Formal Church's Thesis witness $\mathsf{ctWitness}(f)$ for $f : \mathsf{N} \to \mathsf{N}$. -/
  | ctWitness (f : MLTerm) : MLTerm
  deriving DecidableEq

namespace MLTerm

/-- Default `MLTerm` witness (`MLTerm.zero`). -/
instance instInhabited : Inhabited MLTerm := ⟨.zero⟩

/-- Atomic value check (`var` or nullary constant) commuting with combinatory abstraction. -/
@[expose] def IsAtom : MLTerm → Bool
  | .var _ | .iComb | .kComb | .sComb | .star | .zero | .codeEmpty | .codeUnit | .codeNat
  | .uEmpty | .uUnit | .uNat => true
  | _ => false

/-- Variables are atomic values. -/
@[simp] theorem isAtom_var (i : ℕ) : (MLTerm.var i).IsAtom = true := rfl

/-- `MLTerm.star` is an atomic value. -/
@[simp] theorem isAtom_star : MLTerm.star.IsAtom = true := rfl

/-- `MLTerm.zero` is an atomic value. -/
@[simp] theorem isAtom_zero : MLTerm.zero.IsAtom = true := rfl

/-- Checks whether De Bruijn variable `k` occurs free in an `MLTerm`. -/
@[expose, simp] def hasVar : MLTerm → ℕ → Bool
  | .var i, k => i == k
  | .iComb, _ | .kComb, _ | .sComb, _ | .star, _ | .zero, _
  | .codeEmpty, _ | .codeUnit, _ | .codeNat, _ | .uEmpty, _ | .uUnit, _ | .uNat, _ => false
  | .lam b, k => b.hasVar (k + 1)
  | .abort t, k | .succ t, k | .primrecApp _ t, k | .fst t, k | .snd t, k
  | .inl t, k | .inr t, k | .refl t, k | .subInj t, k | .uDom t, k | .ctWitness t, k =>
    t.hasVar k
  | .app a b, k | .unitElim a b, k | .natPair a b, k | .pair a b, k | .codePi a b, k
  | .codeSigma a b, k | .codeSum a b, k | .codeW a b, k | .wSup a b, k | .wElim a b, k
  | .indCovRf a b, k | .coindAx1 a b, k | .codeSuperUniv a b, k | .uBase a b, k | .uPi a b, k
  | .uSigma a b, k | .uSum a b, k | .uW a b, k | .supV a b, k | .elimV a b, k =>
    a.hasVar k || b.hasVar k
  | .natElim a b c, k | .kleeneTBool a b c, k | .sumElim a b c, k | .codeId a b c, k
  | .indCovTr a b c, k | .coindAx2 a b c, k | .uId a b c, k =>
    a.hasVar k || b.hasVar k || c.hasVar k
  | .idElim a b c d, k | .indCovElim a b c d, k =>
    a.hasVar k || b.hasVar k || c.hasVar k || d.hasVar k
  | .codeIndCov s i c v a, k | .codeCoindPos s i c v a, k =>
    s.hasVar k || i.hasVar k || c.hasVar k || v.hasVar k || a.hasVar k
  | .coindAx3 s i c a m q₁ q₂, k =>
    s.hasVar k || i.hasVar k || c.hasVar k || a.hasVar k || m.hasVar k ||
      q₁.hasVar k || q₂.hasVar k

/-- Syntactic check that variable `k` does not occur free inside any `MLTerm.lam` subterm. -/
@[expose, simp] def NoVarUnderLam : MLTerm → ℕ → Bool
  | .var _, _ | .iComb, _ | .kComb, _ | .sComb, _ | .star, _ | .zero, _
  | .codeEmpty, _ | .codeUnit, _ | .codeNat, _ | .uEmpty, _ | .uUnit, _ | .uNat, _ => true
  | .lam b, k => !b.hasVar (k + 1)
  | .abort t, k | .succ t, k | .primrecApp _ t, k | .fst t, k | .snd t, k
  | .inl t, k | .inr t, k | .refl t, k | .subInj t, k | .uDom t, k | .ctWitness t, k =>
    t.NoVarUnderLam k
  | .app a b, k | .unitElim a b, k | .natPair a b, k | .pair a b, k | .codePi a b, k
  | .codeSigma a b, k | .codeSum a b, k | .codeW a b, k | .wSup a b, k | .wElim a b, k
  | .indCovRf a b, k | .coindAx1 a b, k | .codeSuperUniv a b, k | .uBase a b, k | .uPi a b, k
  | .uSigma a b, k | .uSum a b, k | .uW a b, k | .supV a b, k | .elimV a b, k =>
    a.NoVarUnderLam k && b.NoVarUnderLam k
  | .natElim a b c, k | .kleeneTBool a b c, k | .sumElim a b c, k | .codeId a b c, k
  | .indCovTr a b c, k | .coindAx2 a b c, k | .uId a b c, k =>
    a.NoVarUnderLam k && b.NoVarUnderLam k && c.NoVarUnderLam k
  | .idElim a b c d, k | .indCovElim a b c d, k =>
    a.NoVarUnderLam k && b.NoVarUnderLam k && c.NoVarUnderLam k && d.NoVarUnderLam k
  | .codeIndCov s i c v a, k | .codeCoindPos s i c v a, k =>
    s.NoVarUnderLam k && i.NoVarUnderLam k && c.NoVarUnderLam k &&
      v.NoVarUnderLam k && a.NoVarUnderLam k
  | .coindAx3 s i c a m q₁ q₂, k =>
    s.NoVarUnderLam k && i.NoVarUnderLam k && c.NoVarUnderLam k && a.NoVarUnderLam k &&
      m.NoVarUnderLam k && q₁.NoVarUnderLam k && q₂.NoVarUnderLam k

/-- Shifts De Bruijn indices `≥ c` by `d` in an `MLTerm`. -/
@[expose, simp] def shift : MLTerm → ℕ → ℕ → MLTerm
  | .var i, d, c => if i < c then .var i else .var (i + d)
  | .lam body, d, c => .lam (body.shift d (c + 1))
  | .iComb, _, _ => .iComb
  | .kComb, _, _ => .kComb
  | .sComb, _, _ => .sComb
  | .app f a, d, c => .app (f.shift d c) (a.shift d c)
  | .abort e, d, c => .abort (e.shift d c)
  | .star, _, _ => .star
  | .unitElim u v, d, c => .unitElim (u.shift d c) (v.shift d c)
  | .zero, _, _ => .zero
  | .succ t, d, c => .succ (t.shift d c)
  | .natElim z s n, d, c => .natElim (z.shift d c) (s.shift d c) (n.shift d c)
  | .natPair a b, d, c => .natPair (a.shift d c) (b.shift d c)
  | .primrecApp p t, d, c => .primrecApp p (t.shift d c)
  | .kleeneTBool e x z, d, c => .kleeneTBool (e.shift d c) (x.shift d c) (z.shift d c)
  | .pair a b, d, c => .pair (a.shift d c) (b.shift d c)
  | .fst p, d, c => .fst (p.shift d c)
  | .snd p, d, c => .snd (p.shift d c)
  | .inl a, d, c => .inl (a.shift d c)
  | .inr b, d, c => .inr (b.shift d c)
  | .sumElim f g s, d, c => .sumElim (f.shift d c) (g.shift d c) (s.shift d c)
  | .refl a, d, c => .refl (a.shift d c)
  | .idElim u a b p, d, c => .idElim (u.shift d c) (a.shift d c) (b.shift d c) (p.shift d c)
  | .codeEmpty, _, _ => .codeEmpty
  | .codeUnit, _, _ => .codeUnit
  | .codeNat, _, _ => .codeNat
  | .codePi a f, d, c => .codePi (a.shift d c) (f.shift d c)
  | .codeSigma a f, d, c => .codeSigma (a.shift d c) (f.shift d c)
  | .codeSum a b, d, c => .codeSum (a.shift d c) (b.shift d c)
  | .codeId a x y, d, c => .codeId (a.shift d c) (x.shift d c) (y.shift d c)
  | .codeW a b, d, c => .codeW (a.shift d c) (b.shift d c)
  | .wSup x f, d, c => .wSup (x.shift d c) (f.shift d c)
  | .wElim h w, d, c => .wElim (h.shift d c) (w.shift d c)
  | .codeIndCov s i r v a, d, c =>
    .codeIndCov (s.shift d c) (i.shift d c) (r.shift d c) (v.shift d c) (a.shift d c)
  | .indCovRf a r, d, c => .indCovRf (a.shift d c) (r.shift d c)
  | .indCovTr a j r, d, c => .indCovTr (a.shift d c) (j.shift d c) (r.shift d c)
  | .indCovElim q₁ q₂ a p, d, c =>
    .indCovElim (q₁.shift d c) (q₂.shift d c) (a.shift d c) (p.shift d c)
  | .codeCoindPos s i r v a, d, c =>
    .codeCoindPos (s.shift d c) (i.shift d c) (r.shift d c) (v.shift d c) (a.shift d c)
  | .coindAx1 a q, d, c => .coindAx1 (a.shift d c) (q.shift d c)
  | .coindAx2 a j q, d, c => .coindAx2 (a.shift d c) (j.shift d c) (q.shift d c)
  | .coindAx3 s i r a m q₁ q₂, d, c =>
    .coindAx3 (s.shift d c) (i.shift d c) (r.shift d c)
      (a.shift d c) (m.shift d c) (q₁.shift d c) (q₂.shift d c)
  | .codeSuperUniv a b, d, c => .codeSuperUniv (a.shift d c) (b.shift d c)
  | .subInj u, d, c => .subInj (u.shift d c)
  | .uDom a, d, c => .uDom (a.shift d c)
  | .uBase b z, d, c => .uBase (b.shift d c) (z.shift d c)
  | .uEmpty, _, _ => .uEmpty
  | .uUnit, _, _ => .uUnit
  | .uNat, _, _ => .uNat
  | .uPi u g, d, c => .uPi (u.shift d c) (g.shift d c)
  | .uSigma u g, d, c => .uSigma (u.shift d c) (g.shift d c)
  | .uSum c₁ c₂, d, c => .uSum (c₁.shift d c) (c₂.shift d c)
  | .uId u x y, d, c => .uId (u.shift d c) (x.shift d c) (y.shift d c)
  | .uW u g, d, c => .uW (u.shift d c) (g.shift d c)
  | .supV a f, d, c => .supV (a.shift d c) (f.shift d c)
  | .elimV h v, d, c => .elimV (h.shift d c) (v.shift d c)
  | .ctWitness f, d, c => .ctWitness (f.shift d c)

/-- Substitutes `s` (shifted by `c`) for De Bruijn variable `c` in an `MLTerm`. -/
@[expose, simp] def substAt : MLTerm → ℕ → MLTerm → MLTerm
  | .var i, c, s =>
    if i < c then .var i else if i = c then s.shift c 0 else .var (i - 1)
  | .lam body, c, s => .lam (body.substAt (c + 1) s)
  | .iComb, _, _ => .iComb
  | .kComb, _, _ => .kComb
  | .sComb, _, _ => .sComb
  | .app f a, c, s => .app (f.substAt c s) (a.substAt c s)
  | .abort e, c, s => .abort (e.substAt c s)
  | .star, _, _ => .star
  | .unitElim u v, c, s => .unitElim (u.substAt c s) (v.substAt c s)
  | .zero, _, _ => .zero
  | .succ t, c, s => .succ (t.substAt c s)
  | .natElim z step n, c, s => .natElim (z.substAt c s) (step.substAt c s) (n.substAt c s)
  | .natPair a b, c, s => .natPair (a.substAt c s) (b.substAt c s)
  | .primrecApp p t, c, s => .primrecApp p (t.substAt c s)
  | .kleeneTBool e x z, c, s => .kleeneTBool (e.substAt c s) (x.substAt c s) (z.substAt c s)
  | .pair a b, c, s => .pair (a.substAt c s) (b.substAt c s)
  | .fst p, c, s => .fst (p.substAt c s)
  | .snd p, c, s => .snd (p.substAt c s)
  | .inl a, c, s => .inl (a.substAt c s)
  | .inr b, c, s => .inr (b.substAt c s)
  | .sumElim f g u, c, s => .sumElim (f.substAt c s) (g.substAt c s) (u.substAt c s)
  | .refl a, c, s => .refl (a.substAt c s)
  | .idElim u a b p, c, s => .idElim (u.substAt c s) (a.substAt c s) (b.substAt c s) (p.substAt c s)
  | .codeEmpty, _, _ => .codeEmpty
  | .codeUnit, _, _ => .codeUnit
  | .codeNat, _, _ => .codeNat
  | .codePi a f, c, s => .codePi (a.substAt c s) (f.substAt c s)
  | .codeSigma a f, c, s => .codeSigma (a.substAt c s) (f.substAt c s)
  | .codeSum a b, c, s => .codeSum (a.substAt c s) (b.substAt c s)
  | .codeId a x y, c, s => .codeId (a.substAt c s) (x.substAt c s) (y.substAt c s)
  | .codeW a b, c, s => .codeW (a.substAt c s) (b.substAt c s)
  | .wSup x f, c, s => .wSup (x.substAt c s) (f.substAt c s)
  | .wElim h w, c, s => .wElim (h.substAt c s) (w.substAt c s)
  | .codeIndCov u i r v a, c, s =>
    .codeIndCov (u.substAt c s) (i.substAt c s) (r.substAt c s) (v.substAt c s) (a.substAt c s)
  | .indCovRf a r, c, s => .indCovRf (a.substAt c s) (r.substAt c s)
  | .indCovTr a j r, c, s => .indCovTr (a.substAt c s) (j.substAt c s) (r.substAt c s)
  | .indCovElim q₁ q₂ a p, c, s =>
    .indCovElim (q₁.substAt c s) (q₂.substAt c s) (a.substAt c s) (p.substAt c s)
  | .codeCoindPos u i r v a, c, s =>
    .codeCoindPos (u.substAt c s) (i.substAt c s) (r.substAt c s) (v.substAt c s) (a.substAt c s)
  | .coindAx1 a q, c, s => .coindAx1 (a.substAt c s) (q.substAt c s)
  | .coindAx2 a j q, c, s => .coindAx2 (a.substAt c s) (j.substAt c s) (q.substAt c s)
  | .coindAx3 u i r a m q₁ q₂, c, s =>
    .coindAx3 (u.substAt c s) (i.substAt c s) (r.substAt c s)
      (a.substAt c s) (m.substAt c s) (q₁.substAt c s) (q₂.substAt c s)
  | .codeSuperUniv a b, c, s => .codeSuperUniv (a.substAt c s) (b.substAt c s)
  | .subInj u, c, s => .subInj (u.substAt c s)
  | .uDom a, c, s => .uDom (a.substAt c s)
  | .uBase b z, c, s => .uBase (b.substAt c s) (z.substAt c s)
  | .uEmpty, _, _ => .uEmpty
  | .uUnit, _, _ => .uUnit
  | .uNat, _, _ => .uNat
  | .uPi u g, c, s => .uPi (u.substAt c s) (g.substAt c s)
  | .uSigma u g, c, s => .uSigma (u.substAt c s) (g.substAt c s)
  | .uSum c₁ c₂, c, s => .uSum (c₁.substAt c s) (c₂.substAt c s)
  | .uId u x y, c, s => .uId (u.substAt c s) (x.substAt c s) (y.substAt c s)
  | .uW u g, c, s => .uW (u.substAt c s) (g.substAt c s)
  | .supV a f, c, s => .supV (a.substAt c s) (f.substAt c s)
  | .elimV h v, c, s => .elimV (h.substAt c s) (v.substAt c s)
  | .ctWitness f, c, s => .ctWitness (f.substAt c s)

/-- Substitutes `s` for De Bruijn variable `0` in an `MLTerm`. -/
@[expose] def subst0 (t s : MLTerm) : MLTerm := t.substAt 0 s

/-- Definitional equation for `MLTerm.subst0`. -/
theorem subst0_def (t s : MLTerm) : t.subst0 s = t.substAt 0 s := rfl

/-- Simultaneous substitution of `x` for `var 1` and `u` for `var 0` in `t`. -/
@[expose] def subst2 (t x u : MLTerm) : MLTerm := (t.substAt 1 x).subst0 u

/-- Definitional equation for `MLTerm.subst2`. -/
theorem subst2_def (t x u : MLTerm) : t.subst2 x u = (t.substAt 1 x).subst0 u := rfl

/-- Standard unary numeral $\overline{n}$ in `MLTerm`. -/
@[expose] def numeral : ℕ → MLTerm
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- Zero numeral unfolds to `MLTerm.zero`. -/
@[simp] theorem numeral_zero : numeral 0 = .zero := rfl

/-- Successor numeral unfolds to `MLTerm.succ`. -/
@[simp] theorem numeral_succ (n : ℕ) : numeral (n + 1) = .succ (numeral n) := rfl

/-- Shifting leaves every standard numeral unchanged. -/
@[simp] theorem numeral_shift (n d c : ℕ) : (numeral n).shift d c = numeral n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

/-- Substitution leaves every standard numeral unchanged. -/
@[simp] theorem numeral_substAt (n c : ℕ) (s : MLTerm) : (numeral n).substAt c s = numeral n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, ih]

end MLTerm

/-- Pure De Bruijn pre-types of Martin-Löf type theories. `MLType.pi` and `MLType.sigma` bind one
variable in their second argument. -/
inductive MLType : Type
  /-- Empty type $\mathsf{N}_0$. -/
  | empty : MLType
  /-- Unit type $\mathsf{N}_1$. -/
  | unit : MLType
  /-- Natural-number type $\mathsf{N}$. -/
  | nat : MLType
  /-- Dependent product $\Pi_{x : A}\; B$. -/
  | pi (A B : MLType) : MLType
  /-- Dependent sum $\Sigma_{x : A}\; B$. -/
  | sigma (A B : MLType) : MLType
  /-- Binary disjoint union $A + B$. -/
  | sum (A B : MLType) : MLType
  /-- Intensional identity type $\mathsf{Id}(A, a, b)$. -/
  | idType (A : MLType) (a b : MLTerm) : MLType
  /-- Tarski universe $\mathcal{U}_0$ (or superuniverse $\mathcal{S}$). -/
  | univ : MLType
  /-- Tarski decoding $\mathsf{T}(c)$ of a universe code $c$. -/
  | el (c : MLTerm) : MLType
  /-- Aczel's iterative sets type $V$ (well-formed in $\mathbf{MLS}^*$). -/
  | iterSet : MLType
  deriving DecidableEq

namespace MLType

/-- Default `MLType` witness (`MLType.empty`). -/
instance instInhabited : Inhabited MLType := ⟨.empty⟩

/-- Syntactic check that variable `k` does not occur free inside any `MLTerm.lam` subterm of a
pre-type. -/
@[expose, simp] def NoVarUnderLam : MLType → ℕ → Bool
  | .empty, _ | .unit, _ | .nat, _ | .univ, _ | .iterSet, _ => true
  | .pi A B, k | .sigma A B, k => A.NoVarUnderLam k && B.NoVarUnderLam (k + 1)
  | .sum A B, k => A.NoVarUnderLam k && B.NoVarUnderLam k
  | .idType A a b, k => A.NoVarUnderLam k && a.NoVarUnderLam k && b.NoVarUnderLam k
  | .el c, k => c.NoVarUnderLam k

/-- Shifts De Bruijn indices `≥ c` by `d` in an `MLType`. -/
@[expose, simp] def shift : MLType → ℕ → ℕ → MLType
  | .empty, _, _ => .empty
  | .unit, _, _ => .unit
  | .nat, _, _ => .nat
  | .pi A B, d, c => .pi (A.shift d c) (B.shift d (c + 1))
  | .sigma A B, d, c => .sigma (A.shift d c) (B.shift d (c + 1))
  | .sum A B, d, c => .sum (A.shift d c) (B.shift d c)
  | .idType A a b, d, c => .idType (A.shift d c) (a.shift d c) (b.shift d c)
  | .univ, _, _ => .univ
  | .el u, d, c => .el (u.shift d c)
  | .iterSet, _, _ => .iterSet

/-- Substitutes `s` at cutoff `c` in an `MLType`. -/
@[expose, simp] def substAt : MLType → ℕ → MLTerm → MLType
  | .empty, _, _ => .empty
  | .unit, _, _ => .unit
  | .nat, _, _ => .nat
  | .pi A B, c, s => .pi (A.substAt c s) (B.substAt (c + 1) s)
  | .sigma A B, c, s => .sigma (A.substAt c s) (B.substAt (c + 1) s)
  | .sum A B, c, s => .sum (A.substAt c s) (B.substAt c s)
  | .idType A a b, c, s => .idType (A.substAt c s) (a.substAt c s) (b.substAt c s)
  | .univ, _, _ => .univ
  | .el u, c, s => .el (u.substAt c s)
  | .iterSet, _, _ => .iterSet

/-- Substitutes `s` for De Bruijn variable `0` in an `MLType`. -/
@[expose] def subst0 (A : MLType) (s : MLTerm) : MLType := A.substAt 0 s

/-- Definitional equation for `MLType.subst0`. -/
theorem subst0_def (A : MLType) (s : MLTerm) : A.subst0 s = A.substAt 0 s := rfl

/-- Simultaneous substitution of `x` for `var 1` and `u` for `var 0` in `A`. -/
@[expose] def subst2 (A : MLType) (x u : MLTerm) : MLType := (A.substAt 1 x).subst0 u

/-- Definitional equation for `MLType.subst2`. -/
theorem subst2_def (A : MLType) (x u : MLTerm) : A.subst2 x u = (A.substAt 1 x).subst0 u := rfl

end MLType

/-! ### 2. Derived Type Schemata and Recursion-Step Combinators -/

/-- Non-dependent function type $P \to Q \coloneqq \Pi_{\_ : P}\; (Q \uparrow 1)$. -/
@[expose] def nonDepPi (P Q : MLType) : MLType := .pi P (Q.shift 1 0)

/-- Definitional equation for `nonDepPi`. -/
theorem nonDepPi_def (P Q : MLType) : nonDepPi P Q = .pi P (Q.shift 1 0) := rfl

/-- Non-dependent binary product type $P \times Q \coloneqq \Sigma_{\_ : P}\; (Q \uparrow 1)$. -/
@[expose] def nonDepSigma (P Q : MLType) : MLType := .sigma P (Q.shift 1 0)

/-- Definitional equation for `nonDepSigma`. -/
theorem nonDepSigma_def (P Q : MLType) : nonDepSigma P Q = .sigma P (Q.shift 1 0) := rfl

/-- Dependent $\mathsf{S}$-combinator type
$(\Pi_{x : A} \Pi_{y : B} C) \to \Pi_{g : \Pi_{x : A} B} \Pi_{x : A} C(x, g(x))$. -/
@[expose] def sCombType (A B C : MLType) : MLType :=
  nonDepPi (.pi A (.pi B C))
    (.pi (.pi A B) (.pi (A.shift 1 0) ((C.shift 1 2).subst0 (.app (.var 1) (.var 0)))))

/-- Definitional equation for `sCombType`. -/
theorem sCombType_def (A B C : MLType) :
    sCombType A B C = nonDepPi (.pi A (.pi B C))
      (.pi (.pi A B) (.pi (A.shift 1 0) ((C.shift 1 2).subst0 (.app (.var 1) (.var 0))))) := rfl

/-- Characteristic function of Kleene's $T$-predicate on $\langle\langle e, x\rangle, z\rangle$
is `Nat.Primrec`. -/
theorem natPrimrec_kleeneTChar :
    Nat.Primrec fun p : ℕ ↦
      if Nat.KleeneT p.unpair.1.unpair.1 p.unpair.1.unpair.2 p.unpair.2 then 0 else 1 := by
  have hp0 : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hp1 : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hpred : PrimrecPred fun p : ℕ ↦
      Nat.KleeneT p.unpair.1.unpair.1 p.unpair.1.unpair.2 p.unpair.2 :=
    Primrec.nat_kleeneT.comp ((hp0.comp hp0).pair ((hp1.comp hp0).pair hp1))
  exact Primrec.nat_iff.mp (Primrec.ite hpred (Primrec.const 0) (Primrec.const 1))

end PaperLib.ConstructiveStrength
end

public section
namespace PaperLib.ConstructiveStrength

private def encOpt : Option ℕ → ℕ
  | none => 0
  | some y => y + 1

private theorem encOpt_eq_zero_iff (o : Option ℕ) : encOpt o = 0 ↔ o = none := by
  cases o <;> simp [encOpt]

private theorem encOpt_eq_succ_iff (o : Option ℕ) (y : ℕ) : encOpt o = y + 1 ↔ o = some y := by
  cases o <;> simp [encOpt]

private def encList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encList l) + 1

private def listHeadOpt : PrimrecTerm :=
  PrimrecTerm.iteZero .id .zero (.comp .succ (.comp .fst PrimrecTerm.pred))

private def listTail : PrimrecTerm :=
  PrimrecTerm.iteZero .id .zero (.comp .snd PrimrecTerm.pred)

private def listDrop : PrimrecTerm :=
  .prec .id (.comp listTail (.comp .snd .snd))

private def listGetOpt : PrimrecTerm :=
  .comp listHeadOpt listDrop

private def listGetD0 : PrimrecTerm :=
  .comp PrimrecTerm.pred listGetOpt

private theorem eval_listHeadOpt (l : List ℕ) :
    listHeadOpt.eval (encList l) = encOpt l.head? := by
  cases l <;> simp [listHeadOpt, encList, encOpt]

private theorem eval_listTail (l : List ℕ) :
    listTail.eval (encList l) = encList l.tail := by
  cases l <;> simp [listTail, encList]

private theorem tail_drop_eq (l : List ℕ) (j : ℕ) : (l.drop j).tail = l.drop (j + 1) := by
  induction l generalizing j with
  | nil => simp
  | cons a tl ih =>
    cases j with
    | zero => simp
    | succ k => simp [ih k]

private theorem head?_drop_eq (l : List ℕ) (i : ℕ) : (l.drop i).head? = l[i]? := by
  induction l generalizing i with
  | nil => simp
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih k]

private theorem eval_listDrop (l : List ℕ) (i : ℕ) :
    listDrop.eval (Nat.pair (encList l) i) = encList (l.drop i) := by
  simp only [listDrop, PrimrecTerm.eval_primrecPrec, PrimrecTerm.eval_id, PrimrecTerm.eval_comp,
    PrimrecTerm.eval_snd, Nat.unpair_pair]
  induction i with
  | zero => simp
  | succ j ih =>
    dsimp only
    rw [ih, eval_listTail, tail_drop_eq]

private theorem eval_listGetD0 (l : List ℕ) (i : ℕ) :
    listGetD0.eval (Nat.pair (encList l) i) = l.getD i 0 := by
  simp only [listGetD0, listGetOpt, PrimrecTerm.eval_comp, PrimrecTerm.eval_pred, eval_listDrop,
    eval_listHeadOpt, head?_drop_eq, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp [encOpt]

private def evalnRowList (k e : ℕ) : List ℕ :=
  (List.range k).map fun n ↦
    encOpt (Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n)

private def evalnRowEnc (p : ℕ) : ℕ :=
  encList (evalnRowList p.unpair.1 p.unpair.2)

private def evalnRevTableList : ℕ → List ℕ
  | 0 => []
  | N + 1 => evalnRowEnc N :: evalnRevTableList N

private theorem getD_evalnRevTableList {N q : ℕ} (hq : q < N) :
    (evalnRevTableList N).getD (N - 1 - q) 0 = evalnRowEnc q := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hqm : q = m
    · subst hqm; simp [evalnRevTableList]
    · have hlt : q < m := by omega
      have hidx : m + 1 - 1 - q = (m - 1 - q) + 1 := by omega
      rw [hidx]
      simpa [evalnRevTableList] using ih hlt

private theorem getD_evalnRowList (k e n : ℕ) :
    (evalnRowList k e).getD n 0 =
      encOpt (Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n) := by
  by_cases hnk : n < k
  · simp [evalnRowList, List.getD_eq_getElem?_getD, hnk]
  · have hnone : Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n = none := by
      cases ho : Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n with
      | none => rfl
      | some x => exact absurd (Nat.Partrec.Code.evaln_bound ho) hnk
    simp [evalnRowList, List.getD_eq_getElem?_getD, hnk, hnone, encOpt]

private def tblLookup : PrimrecTerm :=
  let tL : PrimrecTerm := .comp .fst .fst
  let tp : PrimrecTerm := .comp .snd .fst
  let tq : PrimrecTerm := .comp .fst .snd
  let tn : PrimrecTerm := .comp .snd .snd
  let tidx : PrimrecTerm := .comp PrimrecTerm.sub (.pair (.comp PrimrecTerm.pred tp) tq)
  let trow : PrimrecTerm := .comp listGetD0 (.pair tL tidx)
  .comp listGetD0 (.pair trow tn)

private theorem eval_tblLookup {p k e n : ℕ} (hq : Nat.pair k e < p) :
    tblLookup.eval
        (Nat.pair (Nat.pair (encList (evalnRevTableList p)) p) (Nat.pair (Nat.pair k e) n)) =
      encOpt (Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n) := by
  simp only [tblLookup, PrimrecTerm.eval_comp, PrimrecTerm.eval_pair, PrimrecTerm.eval_fst,
    PrimrecTerm.eval_snd, PrimrecTerm.eval_sub, PrimrecTerm.eval_pred, Nat.unpair_pair,
    eval_listGetD0, getD_evalnRevTableList hq, evalnRowEnc, getD_evalnRowList]

private def tblLup (tkArg teArg tnArg : PrimrecTerm) : PrimrecTerm :=
  .comp tblLookup (.pair .fst (.pair (.pair tkArg teArg) tnArg))

private def evalnPairBranch : PrimrecTerm :=
  let tp : PrimrecTerm := .comp .snd .fst
  let tk : PrimrecTerm := .comp .fst tp
  let te : PrimrecTerm := .comp .snd tp
  let tm : PrimrecTerm :=
    .comp PrimrecTerm.div2
      (.comp PrimrecTerm.div2 (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 4))))
  let ox : PrimrecTerm := tblLup tk (.comp .fst tm) .snd
  let oy : PrimrecTerm := tblLup tk (.comp .snd tm) .snd
  PrimrecTerm.iteZero ox .zero
    (PrimrecTerm.iteZero oy .zero
      (.comp .succ (.pair (.comp PrimrecTerm.pred ox) (.comp PrimrecTerm.pred oy))))

private def evalnCompBranch : PrimrecTerm :=
  let tp : PrimrecTerm := .comp .snd .fst
  let tk : PrimrecTerm := .comp .fst tp
  let te : PrimrecTerm := .comp .snd tp
  let tm : PrimrecTerm :=
    .comp PrimrecTerm.div2
      (.comp PrimrecTerm.div2 (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 4))))
  let ox : PrimrecTerm := tblLup tk (.comp .snd tm) .snd
  PrimrecTerm.iteZero ox .zero (tblLup tk (.comp .fst tm) (.comp PrimrecTerm.pred ox))

private def evalnPrecBranch : PrimrecTerm :=
  let tp : PrimrecTerm := .comp .snd .fst
  let tk : PrimrecTerm := .comp .fst tp
  let tk' : PrimrecTerm := .comp PrimrecTerm.pred tk
  let te : PrimrecTerm := .comp .snd tp
  let tm : PrimrecTerm :=
    .comp PrimrecTerm.div2
      (.comp PrimrecTerm.div2 (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 4))))
  let ta : PrimrecTerm := .comp .fst .snd
  let tr : PrimrecTerm := .comp .snd .snd
  let ty : PrimrecTerm := .comp PrimrecTerm.pred tr
  let oi : PrimrecTerm := tblLup tk' te (.pair ta ty)
  PrimrecTerm.iteZero tr (tblLup tk (.comp .fst tm) ta)
    (PrimrecTerm.iteZero oi .zero
      (tblLup tk (.comp .snd tm) (.pair ta (.pair ty (.comp PrimrecTerm.pred oi)))))

private def evalnRfindBranch : PrimrecTerm :=
  let tp : PrimrecTerm := .comp .snd .fst
  let tk : PrimrecTerm := .comp .fst tp
  let tk' : PrimrecTerm := .comp PrimrecTerm.pred tk
  let te : PrimrecTerm := .comp .snd tp
  let tm : PrimrecTerm :=
    .comp PrimrecTerm.div2
      (.comp PrimrecTerm.div2 (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 4))))
  let ta : PrimrecTerm := .comp .fst .snd
  let tj : PrimrecTerm := .comp .snd .snd
  let ox : PrimrecTerm := tblLup tk tm .snd
  PrimrecTerm.iteZero ox .zero
    (PrimrecTerm.iteZero (.comp PrimrecTerm.pred ox) (.comp .succ tj)
      (tblLup tk' te (.pair ta (.comp .succ tj))))

private def evalnStep : PrimrecTerm :=
  let tp : PrimrecTerm := .comp .snd .fst
  let te : PrimrecTerm := .comp .snd tp
  let tu : PrimrecTerm := .comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 4))
  let tb0 : PrimrecTerm := .comp PrimrecTerm.bodd tu
  let tb1 : PrimrecTerm := .comp PrimrecTerm.bodd (.comp PrimrecTerm.div2 tu)
  let tRec : PrimrecTerm :=
    PrimrecTerm.iteZero tb0
      (PrimrecTerm.iteZero tb1 evalnPairBranch evalnCompBranch)
      (PrimrecTerm.iteZero tb1 evalnPrecBranch evalnRfindBranch)
  PrimrecTerm.iteZero te (PrimrecTerm.const 1)
    (PrimrecTerm.iteZero (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 1)))
      (.comp .succ (.comp .succ .snd))
      (PrimrecTerm.iteZero (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 2)))
        (.comp .succ (.comp .fst .snd))
        (PrimrecTerm.iteZero (.comp PrimrecTerm.sub (.pair te (PrimrecTerm.const 3)))
          (.comp .succ (.comp .snd .snd))
          tRec)))

private theorem div2_div2_lt_add_four (u : ℕ) : u.div2.div2 < u + 4 := by
  simp only [Nat.div2_val]
  omega

private theorem pair_unpair1_lt_add_four (k' u : ℕ) :
    Nat.pair (k' + 1) u.div2.div2.unpair.1 < Nat.pair (k' + 1) (u + 4) :=
  Nat.pair_lt_pair_right _ (lt_of_le_of_lt (Nat.unpair_left_le _) (div2_div2_lt_add_four u))

private theorem pair_unpair2_lt_add_four (k' u : ℕ) :
    Nat.pair (k' + 1) u.div2.div2.unpair.2 < Nat.pair (k' + 1) (u + 4) :=
  Nat.pair_lt_pair_right _ (lt_of_le_of_lt (Nat.unpair_right_le _) (div2_div2_lt_add_four u))

private theorem eval_evalnPairBranch {k' u n : ℕ} (hn : n ≤ k') :
    evalnPairBranch.eval
        (Nat.pair
          (Nat.pair (encList (evalnRevTableList (Nat.pair (k' + 1) (u + 4))))
            (Nat.pair (k' + 1) (u + 4))) n) =
      encOpt
        (Nat.Partrec.Code.evaln (k' + 1)
          (.pair (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.1)
            (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2)) n) := by
  simp only [evalnPairBranch, tblLup, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_comp,
    PrimrecTerm.eval_pair, PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_sub,
    PrimrecTerm.eval_const, PrimrecTerm.eval_div2, PrimrecTerm.eval_zero, PrimrecTerm.eval_succ,
    PrimrecTerm.eval_pred, Nat.unpair_pair, Nat.add_sub_cancel,
    eval_tblLookup (pair_unpair1_lt_add_four k' u),
    eval_tblLookup (pair_unpair2_lt_add_four k' u)]
  simp only [Nat.Partrec.Code.evaln, Seq.seq, Option.map_eq_map]
  cases Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.1) n <;>
    cases Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2) n <;>
    simp [hn, encOpt]

private theorem eval_evalnCompBranch {k' u n : ℕ} (hn : n ≤ k') :
    evalnCompBranch.eval
        (Nat.pair
          (Nat.pair (encList (evalnRevTableList (Nat.pair (k' + 1) (u + 4))))
            (Nat.pair (k' + 1) (u + 4))) n) =
      encOpt
        (Nat.Partrec.Code.evaln (k' + 1)
          (.comp (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.1)
            (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2)) n) := by
  simp only [evalnCompBranch, tblLup, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_comp,
    PrimrecTerm.eval_pair, PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_sub,
    PrimrecTerm.eval_const, PrimrecTerm.eval_div2, PrimrecTerm.eval_zero, PrimrecTerm.eval_pred,
    Nat.unpair_pair, Nat.add_sub_cancel, eval_tblLookup (pair_unpair2_lt_add_four k' u)]
  simp only [Nat.Partrec.Code.evaln]
  cases Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2) n with
  | none => simp [hn, encOpt]
  | some x => simp [hn, encOpt, eval_tblLookup (pair_unpair1_lt_add_four k' u)]

private theorem eval_evalnPrecBranch {k' u n : ℕ} (hn : n ≤ k')
    (hof : Nat.Partrec.Code.ofNatCode (u + 4) =
      .prec (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.1)
        (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2)) :
    evalnPrecBranch.eval
        (Nat.pair
          (Nat.pair (encList (evalnRevTableList (Nat.pair (k' + 1) (u + 4))))
            (Nat.pair (k' + 1) (u + 4))) n) =
      encOpt (Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode (u + 4)) n) := by
  have hpk : Nat.pair k' (u + 4) < Nat.pair (k' + 1) (u + 4) :=
    Nat.pair_lt_pair_left _ (Nat.lt_succ_self k')
  simp only [evalnPrecBranch, tblLup, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_comp,
    PrimrecTerm.eval_pair, PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_sub,
    PrimrecTerm.eval_const, PrimrecTerm.eval_div2, PrimrecTerm.eval_zero, PrimrecTerm.eval_pred,
    Nat.unpair_pair, Nat.add_sub_cancel, eval_tblLookup (pair_unpair1_lt_add_four k' u),
    eval_tblLookup hpk, eval_tblLookup (pair_unpair2_lt_add_four k' u)]
  rw [hof]
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired]
  cases hr : n.unpair.2 with
  | zero => simp [hn]
  | succ y =>
    simp only [Nat.add_sub_cancel]
    cases Nat.Partrec.Code.evaln k'
      (.prec (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.1)
        (Nat.Partrec.Code.ofNatCode u.div2.div2.unpair.2)) (Nat.pair n.unpair.1 y) with
    | none => simp [hn, encOpt]
    | some i => simp [hn, encOpt]

private theorem eval_evalnRfindBranch {k' u n : ℕ} (hn : n ≤ k')
    (hof : Nat.Partrec.Code.ofNatCode (u + 4) =
      .rfind' (Nat.Partrec.Code.ofNatCode u.div2.div2)) :
    evalnRfindBranch.eval
        (Nat.pair
          (Nat.pair (encList (evalnRevTableList (Nat.pair (k' + 1) (u + 4))))
            (Nat.pair (k' + 1) (u + 4))) n) =
      encOpt (Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode (u + 4)) n) := by
  have hm : u.div2.div2 < u + 4 := div2_div2_lt_add_four u
  have hpm : Nat.pair (k' + 1) u.div2.div2 < Nat.pair (k' + 1) (u + 4) :=
    Nat.pair_lt_pair_right _ hm
  have hpk : Nat.pair k' (u + 4) < Nat.pair (k' + 1) (u + 4) :=
    Nat.pair_lt_pair_left _ (Nat.lt_succ_self k')
  simp only [evalnRfindBranch, tblLup, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_comp,
    PrimrecTerm.eval_pair, PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_sub,
    PrimrecTerm.eval_const, PrimrecTerm.eval_div2, PrimrecTerm.eval_zero, PrimrecTerm.eval_pred,
    PrimrecTerm.eval_succ, Nat.unpair_pair, Nat.add_sub_cancel, eval_tblLookup hpm,
    eval_tblLookup hpk]
  rw [hof]
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.pair_unpair]
  cases Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode u.div2.div2) n with
  | none => simp [hn, encOpt]
  | some x =>
    by_cases hx : x = 0 <;> simp [hn, hx, encOpt]

private theorem eval_evalnStep {k' e n : ℕ} (hn : n ≤ k') :
    evalnStep.eval
        (Nat.pair
          (Nat.pair (encList (evalnRevTableList (Nat.pair (k' + 1) e)))
            (Nat.pair (k' + 1) e)) n) =
      encOpt (Nat.Partrec.Code.evaln (k' + 1) (Nat.Partrec.Code.ofNatCode e) n) := by
  match e with
  | 0 =>
    simp [evalnStep, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, hn, encOpt]
  | 1 =>
    simp [evalnStep, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, hn, encOpt]
  | 2 =>
    simp [evalnStep, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, hn, encOpt]
  | 3 =>
    simp [evalnStep, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, hn, encOpt]
  | u + 4 =>
    have h0 : u + 4 ≠ 0 := by omega
    have h1 : u + 4 - 1 ≠ 0 := by omega
    have h2 : u + 4 - 2 ≠ 0 := by omega
    have h3 : u + 4 - 3 ≠ 0 := by omega
    simp only [evalnStep, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_comp, PrimrecTerm.eval_pair,
      PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_sub, PrimrecTerm.eval_const,
      PrimrecTerm.eval_bodd, PrimrecTerm.eval_div2, Nat.unpair_pair, h0, h1, h2, h3, ↓reduceIte,
      Nat.add_sub_cancel]
    have hof := Nat.Partrec.Code.ofNatCode.eq_5 u
    cases hb0 : u.bodd <;> cases hb1 : u.div2.bodd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hof, hb0, hb1]
      exact eval_evalnPairBranch hn
    · simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero]
      rw [hof, hb0, hb1]
      exact eval_evalnCompBranch hn
    · simp only [↓reduceIte, one_ne_zero, Bool.false_eq_true]
      exact eval_evalnPrecBranch hn (by rw [hof, hb0, hb1])
    · simp only [↓reduceIte, one_ne_zero]
      exact eval_evalnRfindBranch hn (by rw [hof, hb0, hb1])

private def evalnBuildRowLoop : PrimrecTerm :=
  let tLp : PrimrecTerm := .fst
  let tk : PrimrecTerm := .comp .fst (.comp .snd tLp)
  let tj : PrimrecTerm := .comp .fst .snd
  let tih : PrimrecTerm := .comp .snd .snd
  let tn : PrimrecTerm := .comp PrimrecTerm.sub (.pair (.comp PrimrecTerm.pred tk) tj)
  let tval : PrimrecTerm := .comp evalnStep (.pair tLp tn)
  .prec .zero (.comp .succ (.pair tval tih))

private def evalnBuildRow : PrimrecTerm :=
  .comp evalnBuildRowLoop (.pair .id (.comp .fst .snd))

private theorem eval_evalnBuildRowLoop (p j : ℕ) (hj : j ≤ p.unpair.1) :
    evalnBuildRowLoop.eval (Nat.pair (Nat.pair (encList (evalnRevTableList p)) p) j) =
      encList ((List.range j).map fun i ↦
        encOpt (Nat.Partrec.Code.evaln p.unpair.1
          (Nat.Partrec.Code.ofNatCode p.unpair.2) (p.unpair.1 - j + i))) := by
  simp only [evalnBuildRowLoop, PrimrecTerm.eval_primrecPrec, PrimrecTerm.eval_zero,
    PrimrecTerm.eval_comp, PrimrecTerm.eval_succ, PrimrecTerm.eval_pair, PrimrecTerm.eval_fst,
    PrimrecTerm.eval_snd, PrimrecTerm.eval_sub, PrimrecTerm.eval_pred, Nat.unpair_pair]
  induction j with
  | zero => simp [encList]
  | succ y ih =>
    dsimp only
    have hy : y ≤ p.unpair.1 := by omega
    rw [ih hy]
    obtain ⟨k', hk'⟩ : ∃ k', p.unpair.1 = k' + 1 := ⟨p.unpair.1 - 1, by omega⟩
    have hn : p.unpair.1 - 1 - y ≤ k' := by omega
    have hstep :
        evalnStep.eval (Nat.pair (Nat.pair (encList (evalnRevTableList p)) p) (p.unpair.1 - 1 -
          y)) =
          encOpt (Nat.Partrec.Code.evaln p.unpair.1
            (Nat.Partrec.Code.ofNatCode p.unpair.2) (p.unpair.1 - 1 - y)) := by
      have hp : p = Nat.pair (k' + 1) p.unpair.2 := by rw [← hk', Nat.pair_unpair]
      have h := eval_evalnStep (k' := k') (e := p.unpair.2) (n := p.unpair.1 - 1 - y) hn
      rw [← hp, ← hk'] at h
      exact h
    rw [hstep, List.range_succ_eq_map, List.map_cons, List.map_map, encList]
    have h0 : p.unpair.1 - (y + 1) + 0 = p.unpair.1 - 1 - y := by omega
    rw [h0]
    have hmap :
        List.map
          ((fun i ↦ encOpt (Nat.Partrec.Code.evaln p.unpair.1
              (Nat.Partrec.Code.ofNatCode p.unpair.2) (p.unpair.1 - (y + 1) + i))) ∘
            (· + 1)) (List.range y) =
          List.map
            (fun i ↦ encOpt (Nat.Partrec.Code.evaln p.unpair.1
              (Nat.Partrec.Code.ofNatCode p.unpair.2) (p.unpair.1 - y + i)))
            (List.range y) := by
      refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_def]
      have hi : p.unpair.1 - (y + 1) + (i + 1) = p.unpair.1 - y + i := by omega
      rw [hi]
    rw [hmap]

private theorem eval_evalnBuildRow (p : ℕ) :
    evalnBuildRow.eval (Nat.pair (encList (evalnRevTableList p)) p) = evalnRowEnc p := by
  simp only [evalnBuildRow, PrimrecTerm.eval_comp, PrimrecTerm.eval_pair, PrimrecTerm.eval_id,
    PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, Nat.unpair_pair,
    eval_evalnBuildRowLoop p p.unpair.1 le_rfl]
  simp [evalnRowEnc, evalnRowList]

private def evalnRevTable : PrimrecTerm :=
  let ty : PrimrecTerm := .comp .fst .snd
  let tih : PrimrecTerm := .comp .snd .snd
  let trow : PrimrecTerm := .comp evalnBuildRow (.pair tih ty)
  .comp (.prec .zero (.comp .succ (.pair trow tih))) (.pair .zero .id)

private theorem eval_evalnRevTable (N : ℕ) :
    evalnRevTable.eval N = encList (evalnRevTableList N) := by
  simp only [evalnRevTable, PrimrecTerm.eval_comp, PrimrecTerm.eval_pair, PrimrecTerm.eval_zero,
    PrimrecTerm.eval_id, PrimrecTerm.eval_primrecPrec, PrimrecTerm.eval_succ, PrimrecTerm.eval_fst,
    PrimrecTerm.eval_snd, Nat.unpair_pair]
  induction N with
  | zero => rfl
  | succ m ih =>
    dsimp only
    rw [ih, eval_evalnBuildRow m]
    rfl

private def evalnPrimrec : PrimrecTerm :=
  let ttbl : PrimrecTerm := .comp evalnRevTable (.comp .succ .fst)
  let trow : PrimrecTerm := .comp .fst (.comp PrimrecTerm.pred ttbl)
  .comp listGetD0 (.pair trow .snd)

private theorem eval_evalnPrimrec (k e n : ℕ) :
    evalnPrimrec.eval (Nat.pair (Nat.pair k e) n) =
      encOpt (Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) n) := by
  simp only [evalnPrimrec, PrimrecTerm.eval_comp, PrimrecTerm.eval_pair, PrimrecTerm.eval_fst,
    PrimrecTerm.eval_snd, PrimrecTerm.eval_pred, PrimrecTerm.eval_succ, Nat.unpair_pair,
    eval_evalnRevTable, evalnRevTableList, encList, Nat.add_sub_cancel, evalnRowEnc,
    eval_listGetD0, getD_evalnRowList]

private def sumEvalnBefore : PrimrecTerm :=
  let te : PrimrecTerm := .comp .fst .fst
  let tx : PrimrecTerm := .comp .snd .fst
  let tt : PrimrecTerm := .comp .fst .snd
  let tih : PrimrecTerm := .comp .snd .snd
  .prec .zero (.comp PrimrecTerm.add (.pair tih (.comp evalnPrimrec (.pair (.pair tt te) tx))))

private theorem eval_sumEvalnBefore_eq_zero_iff (e x s : ℕ) :
    sumEvalnBefore.eval (Nat.pair (Nat.pair e x) s) = 0 ↔
      ∀ t < s, Nat.Partrec.Code.evaln t (Nat.Partrec.Code.ofNatCode e) x = none := by
  simp only [sumEvalnBefore, PrimrecTerm.eval_primrecPrec, PrimrecTerm.eval_zero,
    PrimrecTerm.eval_comp, PrimrecTerm.eval_add, PrimrecTerm.eval_pair, PrimrecTerm.eval_fst,
    PrimrecTerm.eval_snd, Nat.unpair_pair]
  induction s with
  | zero => simp
  | succ m ih =>
    dsimp only
    rw [eval_evalnPrimrec, Nat.add_eq_zero_iff, ih, encOpt_eq_zero_iff]
    constructor
    · rintro ⟨hprev, hcur⟩ t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact hprev t hlt
      · exact hcur
    · intro hall
      exact ⟨fun t ht ↦ hall t (Nat.lt_succ_of_lt ht), hall m (Nat.lt_succ_self m)⟩

private def kleeneTErr : PrimrecTerm :=
  let te : PrimrecTerm := .comp .fst .fst
  let tx : PrimrecTerm := .comp .snd .fst
  let ts : PrimrecTerm := .comp .fst .snd
  let ty : PrimrecTerm := .comp .snd .snd
  let tcur : PrimrecTerm := .comp evalnPrimrec (.pair (.pair ts te) tx)
  let ttarget : PrimrecTerm := .comp .succ ty
  let tdiff : PrimrecTerm :=
    .comp PrimrecTerm.add
      (.pair (.comp PrimrecTerm.sub (.pair tcur ttarget))
        (.comp PrimrecTerm.sub (.pair ttarget tcur)))
  let tprev : PrimrecTerm := .comp sumEvalnBefore (.pair .fst ts)
  .comp PrimrecTerm.add (.pair tdiff tprev)

/-- Explicit computable primitive recursive expression computing the characteristic function of
Kleene's $T$-predicate ($0$ if `Nat.KleeneT e x z`, $1$ otherwise) on
$\langle\langle e, x\rangle, z\rangle$. -/
def kleeneTPrimrec : PrimrecTerm :=
  PrimrecTerm.iteZero kleeneTErr .zero PrimrecTerm.constOne

/-- Standard evaluation of `kleeneTPrimrec`: `0` iff `Nat.KleeneT e x z` holds, `1` otherwise. -/
theorem eval_kleeneTPrimrec (e x z : ℕ) :
    kleeneTPrimrec.eval (Nat.pair (Nat.pair e x) z) = if Nat.KleeneT e x z then 0 else 1 := by
  have herr : kleeneTErr.eval (Nat.pair (Nat.pair e x) z) = 0 ↔ Nat.KleeneT e x z := by
    simp only [kleeneTErr, PrimrecTerm.eval_comp, PrimrecTerm.eval_add, PrimrecTerm.eval_pair,
      PrimrecTerm.eval_sub, PrimrecTerm.eval_fst, PrimrecTerm.eval_snd, PrimrecTerm.eval_succ,
      Nat.unpair_pair, eval_evalnPrimrec, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le,
      eval_sumEvalnBefore_eq_zero_iff, Nat.kleeneT_iff, Nat.Partrec.Code.ofNatCode_eq]
    constructor
    · rintro ⟨⟨hle1, hle2⟩, hprev⟩
      exact ⟨(encOpt_eq_succ_iff _ _).mp (le_antisymm hle1 hle2), hprev⟩
    · rintro ⟨hcur, hprev⟩
      have hcur' := (encOpt_eq_succ_iff _ _).mpr hcur
      exact ⟨⟨le_of_eq hcur', le_of_eq hcur'.symm⟩, hprev⟩
  simp only [kleeneTPrimrec, PrimrecTerm.eval_iteZero, PrimrecTerm.eval_zero,
    PrimrecTerm.eval_constOne]
  by_cases hT : Nat.KleeneT e x z
  · simp [hT, herr.mpr hT]
  · simp [hT, mt herr.mp hT]

end PaperLib.ConstructiveStrength
end

public section
namespace PaperLib.ConstructiveStrength

/-- Object-level Kleene computation predicate type $\mathsf{Id}(\mathsf{N}, T_1(e, x, z), 0)$. -/
@[expose] def kleeneTType (e x z : MLTerm) : MLType :=
  .idType .nat (.kleeneTBool e x z) .zero

/-- Definitional equation for `kleeneTType`. -/
theorem kleeneTType_def (e x z : MLTerm) :
    kleeneTType e x z = .idType .nat (.kleeneTBool e x z) .zero := rfl

/-- Functional Church's Thesis conclusion type
$\Sigma_{e : \mathsf{N}}\; \Pi_{x : \mathsf{N}}\; \Sigma_{z : \mathsf{N}}\;
(T_1(e, x, z) \times \mathsf{Id}_{\mathsf{N}}(U(z), f(x)))$. -/
@[expose] def ctTypeFor (f : MLTerm) : MLType :=
  .sigma .nat (.pi .nat (.sigma .nat
    (nonDepSigma (kleeneTType (.var 2) (.var 1) (.var 0))
      (.idType .nat (.primrecApp .snd (.var 0)) (.app (f.shift 3 0) (.var 1))))))

/-- Definitional equation for `ctTypeFor`. -/
theorem ctTypeFor_def (f : MLTerm) :
    ctTypeFor f = .sigma .nat (.pi .nat (.sigma .nat
      (nonDepSigma (kleeneTType (.var 2) (.var 1) (.var 0))
        (.idType .nat (.primrecApp .snd (.var 0)) (.app (f.shift 3 0) (.var 1)))))) := rfl

/-- Axiom-set cover-family type $\Pi_{x : \mathsf{T}(s)} (\mathsf{T}(i(x)) \to \mathsf{T}(s) \to
\mathcal{U})$. -/
@[expose] def axCovCType (s i : MLTerm) : MLType :=
  .pi (.el s) (nonDepPi (.el (.app (i.shift 1 0) (.var 0))) (nonDepPi (.el (s.shift 1 0)) .univ))

/-- Definitional equation for `axCovCType`. -/
theorem axCovCType_def (s i : MLTerm) :
    axCovCType s i = .pi (.el s)
      (nonDepPi (.el (.app (i.shift 1 0) (.var 0))) (nonDepPi (.el (s.shift 1 0)) .univ)) := rfl

/-- Base-step type $\Pi_{x : \mathsf{T}(s)} \Pi_{r : \mathsf{T}(v(x))} P(x, \mathsf{rf}(x, r))$
for `indCovElim`. -/
@[expose] def indCovQ1Type (s v : MLTerm) (P : MLType) : MLType :=
  .pi (.el s) (.pi (.el (.app (v.shift 1 0) (.var 0)))
    ((P.shift 2 2).subst2 (.var 1) (.indCovRf (.var 1) (.var 0))))

/-- Definitional equation for `indCovQ1Type`. -/
theorem indCovQ1Type_def (s v : MLTerm) (P : MLType) :
    indCovQ1Type s v P = .pi (.el s) (.pi (.el (.app (v.shift 1 0) (.var 0)))
      ((P.shift 2 2).subst2 (.var 1) (.indCovRf (.var 1) (.var 0)))) := rfl

/-- Inductive-step type for `indCovElim` on proof-dependent motive `P(x, u)`. -/
@[expose] def indCovQ2Type (s i c v : MLTerm) (P : MLType) : MLType :=
  let s2 := s.shift 2 0; let i2 := i.shift 2 0; let c2 := c.shift 2 0; let v2 := v.shift 2 0
  let kDom : MLType := .pi (.el s2) (nonDepPi
    (.el (.app (.app (.app (c2.shift 1 0) (.var 2)) (.var 1)) (.var 0)))
    (.el (.codeIndCov (s2.shift 1 0) (i2.shift 1 0) (c2.shift 1 0) (v2.shift 1 0) (.var 0))))
  let ihDom : MLType := .pi (.el (s.shift 3 0))
    (.pi (.el (.app (.app (.app ((c.shift 3 0).shift 1 0) (.var 3)) (.var 2)) (.var 0)))
      ((P.shift 5 2).subst2 (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))))
  .pi (.el s) (.pi (.el (.app (i.shift 1 0) (.var 0)))
    (.pi kDom
      (nonDepPi ihDom ((P.shift 3 2).subst2 (.var 2) (.indCovTr (.var 2) (.var 1) (.var 0))))))

/-- Definitional equation for `indCovQ2Type`. -/
theorem indCovQ2Type_def (s i c v : MLTerm) (P : MLType) :
    indCovQ2Type s i c v P =
      .pi (.el s) (.pi (.el (.app (i.shift 1 0) (.var 0)))
        (.pi (.pi (.el (s.shift 2 0)) (nonDepPi
            (.el (.app (.app (.app ((c.shift 2 0).shift 1 0) (.var 2)) (.var 1)) (.var 0)))
            (.el (.codeIndCov ((s.shift 2 0).shift 1 0) ((i.shift 2 0).shift 1 0)
              ((c.shift 2 0).shift 1 0) ((v.shift 2 0).shift 1 0) (.var 0)))))
          (nonDepPi (.pi (.el (s.shift 3 0))
              (.pi (.el (.app (.app (.app ((c.shift 3 0).shift 1 0) (.var 3)) (.var 2)) (.var 0)))
                ((P.shift 5 2).subst2 (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))
            ((P.shift 3 2).subst2 (.var 2) (.indCovTr (.var 2) (.var 1) (.var 0)))))) := rfl

/-- Return type $\Sigma_{y : \mathsf{T}(s)} (\mathsf{T}(c(a, j, y)) \times
\mathsf{T}(y \widehat{\ltimes}_{s,i,c} v))$ of `coindAx2`. -/
@[expose] def coindAx2Type (s i c v a j : MLTerm) : MLType :=
  .sigma (.el s) (nonDepSigma
    (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
    (.el (.codeCoindPos (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0))))

/-- Definitional equation for `coindAx2Type`. -/
theorem coindAx2Type_def (s i c v a j : MLTerm) :
    coindAx2Type s i c v a j = .sigma (.el s) (nonDepSigma
      (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
      (.el (.codeCoindPos (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)))) := rfl

/-- Transition-premise type $\Pi_{x : \mathsf{T}(s)} (P(x) \to \Pi_{j : \mathsf{T}(i(x))}
\Sigma_{y : \mathsf{T}(s)} (\mathsf{T}(c(x, j, y)) \times P(y)))$ for `coindAx3`. -/
@[expose] def coindQ2Type (s i c : MLTerm) (P : MLType) : MLType :=
  .pi (.el s) (.pi P (.pi (.el (.app (i.shift 2 0) (.var 1)))
    (.sigma (.el (s.shift 3 0)) (nonDepSigma
      (.el (.app (.app (.app (c.shift 4 0) (.var 3)) (.var 1)) (.var 0))) (P.shift 3 1)))))

/-- Definitional equation for `coindQ2Type`. -/
theorem coindQ2Type_def (s i c : MLTerm) (P : MLType) :
    coindQ2Type s i c P = .pi (.el s) (.pi P (.pi (.el (.app (i.shift 2 0) (.var 1)))
      (.sigma (.el (s.shift 3 0)) (nonDepSigma
        (.el (.app (.app (.app (c.shift 4 0) (.var 3)) (.var 1)) (.var 0))) (P.shift 3 1))))) := rfl

/-- Step premise type for $W$-elimination `wElim` on motive `C(w)`. -/
@[expose] def wElimStepType (a b : MLTerm) (C : MLType) : MLType :=
  .pi (.el a)
    (.pi (nonDepPi (.el (.app (b.shift 1 0) (.var 0))) ((MLType.el (.codeW a b)).shift 1 0))
      (nonDepPi (.pi (.el (.app (b.shift 2 0) (.var 1)))
          ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))))
        ((C.shift 2 1).subst0 (.wSup (.var 1) (.var 0)))))

/-- Definitional equation for `wElimStepType`. -/
theorem wElimStepType_def (a b : MLTerm) (C : MLType) :
    wElimStepType a b C = .pi (.el a)
      (.pi (nonDepPi (.el (.app (b.shift 1 0) (.var 0))) ((MLType.el (.codeW a b)).shift 1 0))
        (nonDepPi (.pi (.el (.app (b.shift 2 0) (.var 1)))
            ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))))
          ((C.shift 2 1).subst0 (.wSup (.var 1) (.var 0))))) := rfl

/-- Step premise type $\Pi_{a : \mathcal{S}} \Pi_{f : \mathsf{T}(a) \to V}
((\Pi_{x : \mathsf{T}(a)} C(f(x))) \to C(\mathsf{sup}_V(a, f)))$ for `elimV`. -/
@[expose] def elimVStepType (C : MLType) : MLType :=
  .pi .univ (.pi (nonDepPi (.el (.var 0)) .iterSet)
    (nonDepPi (.pi (.el (.var 1)) ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))))
      ((C.shift 2 1).subst0 (.supV (.var 1) (.var 0)))))

/-- Definitional equation for `elimVStepType`. -/
theorem elimVStepType_def (C : MLType) :
    elimVStepType C = .pi .univ (.pi (nonDepPi (.el (.var 0)) .iterSet)
      (nonDepPi (.pi (.el (.var 1)) ((C.shift 3 1).subst0 (.app (.var 1) (.var 0))))
        ((C.shift 2 1).subst0 (.supV (.var 1) (.var 0))))) := rfl

/-- Closed $\Pi^0_1$ type $\Pi_{n : \mathsf{N}}\; \mathsf{Id}_{\mathsf{N}}(p(n), 0)$. -/
@[expose] def mlPi01Type (p : PrimrecTerm) : MLType :=
  .pi .nat (.idType .nat (.primrecApp p (.var 0)) .zero)

/-- Closed-combinator recursive child map $y \mapsto \mathsf{elim}_W(h, f(y))$ for $W$-type
$\beta$-reduction, avoiding open $\lambda$-abstractions under the $\xi$-free equality discipline. -/
@[expose] def wElimChild (h f : MLTerm) : MLTerm :=
  .app (.app .sComb (.app .kComb (.app (.lam (.lam (.wElim (.var 1) (.var 0)))) h))) f

/-- Definitional equation for `wElimChild`. -/
theorem wElimChild_def (h f : MLTerm) :
    wElimChild h f =
      .app (.app .sComb (.app .kComb (.app (.lam (.lam (.wElim (.var 1) (.var 0)))) h))) f := rfl

/-- Closed-combinator recursive child map $y \mapsto \mathsf{elim}_V(h, f(y))$ for iterative-set
$\beta$-reduction, avoiding open $\lambda$-abstractions under the $\xi$-free equality discipline. -/
@[expose] def elimVChild (h f : MLTerm) : MLTerm :=
  .app (.app .sComb (.app .kComb (.app (.lam (.lam (.elimV (.var 1) (.var 0)))) h))) f

/-- Definitional equation for `elimVChild`. -/
theorem elimVChild_def (h f : MLTerm) :
    elimVChild h f =
      .app (.app .sComb (.app .kComb (.app (.lam (.lam (.elimV (.var 1) (.var 0)))) h))) f := rfl

/-- Closed combinator abstracting $(q_1, q_2, k, z, u) \mapsto
\mathsf{indCovElim}(q_1, q_2, z, k(z, u))$ for inductive-cover transitivity $\beta$-reduction. -/
@[expose] def indCovChildComb : MLTerm :=
  .lam (.lam (.lam (.lam (.lam
    (.indCovElim (.var 4) (.var 3) (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))))

/-- Definitional equation for `indCovChildComb`. -/
theorem indCovChildComb_def :
    indCovChildComb =
      .lam (.lam (.lam (.lam (.lam
        (.indCovElim (.var 4) (.var 3) (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))))))) := rfl

/-- Closed-combinator recursive child map $(z, u) \mapsto \mathsf{indCovElim}(q_1, q_2, z, k(z, u))$
for inductive basic cover $\beta$-reduction. -/
@[expose] def indCovChild (q₁ q₂ k : MLTerm) : MLTerm :=
  .app (.app (.app indCovChildComb q₁) q₂) k

/-- Definitional equation for `indCovChild`. -/
theorem indCovChild_def (q₁ q₂ k : MLTerm) :
    indCovChild q₁ q₂ k = .app (.app (.app indCovChildComb q₁) q₂) k := rfl

end PaperLib.ConstructiveStrength
