/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Countable Tree Ordinals, $\varepsilon_0$ Representation, and Fast-Growing Hierarchies

This module develops recursive base-$2$ tetration on $\mathbb{N}$ (`PaperLib.Nat.iterExp2`),
countable Brouwer--Kleene tree ordinals (`PaperLib.TreeOrdinal`), their transfinite evaluation
(`PaperLib.TreeOrdinal.toOrdinal`) into Mathlib's canonical ordinal carrier `Ordinal.{0}`, the
$\omega$-exponential tower exhausting Cantor's first epsilon number $\varepsilon_0$
(`Ordinal.epsilon 0`), and the proof-theoretic Hardy and Löb--Wainer fast-growing hierarchies
(`PaperLib.TreeOrdinal.hardy`, `PaperLib.TreeOrdinal.wainer`) together with monotone fundamental
sequences (`PaperLib.TreeOrdinal.IsMonotoneTree`). All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.Nat.iterExp2`: recursive base-$2$ tetration $2_k^x$ on $\mathbb{N}$.
- `PaperLib.TreeOrdinal`: inductive type of countable Brouwer--Kleene tree ordinals built from
  `zero`, `succ`, and countable suprema `sup : (ℕ → TreeOrdinal) → TreeOrdinal`, equipped with
  `Zero`, `One`, `Inhabited`, `Nontrivial`, right-recursive ordinal addition
  `PaperLib.TreeOrdinal.add` (`+`), finite-multiple multiplication `PaperLib.TreeOrdinal.mulNat`,
  the canonical limit tree `PaperLib.TreeOrdinal.omegaTree`, base-$\omega$ tree exponentiation
  `PaperLib.TreeOrdinal.omegaPow`, and the iterated $\omega$-tower
  `PaperLib.TreeOrdinal.omegaTower`.
- `PaperLib.TreeOrdinal.toOrdinal`: transfinite evaluation `TreeOrdinal → Ordinal.{0}` into
  Cantor's ordinal hierarchy.
- `PaperLib.TreeOrdinal.hardy`, `PaperLib.TreeOrdinal.wainer`,
  `PaperLib.TreeOrdinal.IsMonotoneTree`: the Hardy hierarchy $H_\alpha : \mathbb{N} \to \mathbb{N}$,
  the Löb--Wainer fast-growing hierarchy $F_\alpha = H_{\omega^\alpha}$, and the inductive
  monotonicity predicate on fundamental sequences.

## Main results

- `PaperLib.Nat.le_iterExp2`, `PaperLib.Nat.lt_iterExp2_succ`,
  `PaperLib.Nat.iterExp2_strictMono_right`, `PaperLib.Nat.iterExp2_strictMono_left`,
  `PaperLib.Nat.iterExp2_two_pow`: extensiveness, strict monotonicity in both arguments, and
  Gentzen's rank-lowering shift identity for `PaperLib.Nat.iterExp2`.
- `PaperLib.TreeOrdinal.toOrdinal_add`, `PaperLib.TreeOrdinal.toOrdinal_mulNat`,
  `PaperLib.TreeOrdinal.toOrdinal_omegaTree`, `PaperLib.TreeOrdinal.toOrdinal_omegaPow`,
  `PaperLib.TreeOrdinal.toOrdinal_omegaTower`: homomorphism and evaluation laws for
  `PaperLib.TreeOrdinal.toOrdinal`.
- `PaperLib.TreeOrdinal.toOrdinal_omegaTower_lt_epsilon0`,
  `PaperLib.TreeOrdinal.iSup_toOrdinal_omegaTower_eq_epsilon0`: strict $\varepsilon_0$-boundedness
  and exhaustion of `Ordinal.epsilon 0` by `PaperLib.TreeOrdinal.omegaTower`.
- `PaperLib.TreeOrdinal.hardy_add`, `PaperLib.TreeOrdinal.hardy_mulNat`,
  `PaperLib.TreeOrdinal.le_hardy`, `PaperLib.TreeOrdinal.hardy_omegaTree`: composition, iteration,
  inflationarity, and $\omega$-evaluation for the Hardy hierarchy.
- `PaperLib.TreeOrdinal.wainer_zero`, `PaperLib.TreeOrdinal.wainer_succ`,
  `PaperLib.TreeOrdinal.wainer_sup`, `PaperLib.TreeOrdinal.lt_wainer`,
  `PaperLib.TreeOrdinal.wainer_one`, `PaperLib.TreeOrdinal.wainer_two_add_one`,
  `PaperLib.TreeOrdinal.two_pow_le_wainer_two`, `PaperLib.TreeOrdinal.two_pow_lt_wainer_two`:
  recursion laws, strict inflationarity, and exponential lower bounds for the Löb--Wainer
  hierarchy.
- `PaperLib.TreeOrdinal.IsMonotoneTree.strictMono_hardy`,
  `PaperLib.TreeOrdinal.IsMonotoneTree.add`, `PaperLib.TreeOrdinal.IsMonotoneTree.mulNat`,
  `PaperLib.TreeOrdinal.isMonotoneTree_omegaPow_succ`,
  `PaperLib.TreeOrdinal.isMonotoneTree_omegaTree`,
  `PaperLib.TreeOrdinal.exists_ne_zero_isMonotoneTree`,
  `PaperLib.TreeOrdinal.exists_not_isMonotoneTree`: strict monotonicity of $H_\alpha$ on monotone
  trees, algebraic closure, and nontrivial positive and negative witnesses.

## References

* M. H. Löb and S. S. Wainer, *Hierarchies of number-theoretic functions. I* (1970), Archiv für
  mathematische Logik und Grundlagenforschung, vol. 13, pp. 39–51, §§1–2.
* S. S. Wainer, *Ordinal recursion, and a refinement of the extended Grzegorczyk hierarchy* (1972),
  The Journal of Symbolic Logic, vol. 37, no. 2, pp. 281–292, §2.
* [L. W. Miller, *Normal functions and constructive ordinal notations*][Miller_1976] (1976), The
  Journal of Symbolic Logic 41(2), 439–459, §§1–2, doi:10.2307/2272243.
* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 7 (Ordinals
  and Transfinite Recursion), ISBN 978-0-12-238440-0.
* H. E. Rose, *Subrecursion: Functions and Hierarchies* (1984), Oxford Logic Guides, vol. 9,
  Clarendon Press, Oxford, Ch. 2–3.
* G. Takeuti, *Proof Theory* (1987), 2nd ed., Studies in Logic and the Foundations of Mathematics,
  vol. 81, North-Holland, Amsterdam, Ch. 2, §12.
* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989] (1989), Studies in Logic and the Foundations of Mathematics 125, Ch. I
  (§I.7) & Ch. III (§III.1), doi:10.2307/2274492, ISBN 9780444872951.
* M. Fairtlough and S. S. Wainer, *Hierarchies of provably recursive functions* (1998), Handbook of
  Proof Theory (ed. S. R. Buss), Studies in Logic and the Foundations of Mathematics, vol. 137,
  Elsevier, Amsterdam, pp. 149–207, §§1–2.

## Tags

tree ordinal, Brouwer-Kleene, epsilon0, Hardy hierarchy, Wainer hierarchy, fast-growing hierarchy,
tetration, fundamental sequence
-/

public section

namespace PaperLib

/-! ### 1. Recursive Base-2 Tetration -/

namespace Nat

/-- Recursive base-$2$ tetration (iterated base-$2$ exponentiation) on $\mathbb{N}$, defined by
$2_0^x = x$ and $2_{k + 1}^x = 2^{2_k^x}$. -/
@[expose]
def iterExp2 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterExp2 k x

/-- Definitional expansion of `PaperLib.Nat.iterExp2` by recursion on the height parameter. -/
theorem iterExp2_def (k x : ℕ) :
    iterExp2 k x = match k with | 0 => x | k + 1 => 2 ^ iterExp2 k x := by
  cases k <;> rfl

/-- Zero-height base-$2$ tetration is the identity on $\mathbb{N}$. -/
@[simp, grind =]
theorem iterExp2_zero (x : ℕ) : iterExp2 0 x = x := rfl

/-- Successor-height base-$2$ tetration exponentiates the height-$k$ tower in base $2$. -/
@[simp, grind =]
theorem iterExp2_succ (k x : ℕ) : iterExp2 (k + 1) x = 2 ^ iterExp2 k x := rfl

/-- Base-$2$ tetration is extensive in its exponent argument: $x \le 2_k^x$. -/
theorem le_iterExp2 (k x : ℕ) : x ≤ iterExp2 k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (iterExp2 k x).lt_two_pow_self.le

/-- Increasing the tower height by one strictly increases `PaperLib.Nat.iterExp2`. -/
theorem lt_iterExp2_succ (k x : ℕ) : iterExp2 k x < iterExp2 (k + 1) x :=
  (iterExp2 k x).lt_two_pow_self

/-- Every base-$2$ exponential tower of positive height $k + 1$ is strictly positive. -/
theorem iterExp2_succ_pos (k x : ℕ) : 0 < iterExp2 (k + 1) x :=
  _root_.Nat.two_pow_pos (iterExp2 k x)

/-- `PaperLib.Nat.iterExp2 k` is strictly monotone in its second argument for every height $k$. -/
theorem iterExp2_strictMono_right (k : ℕ) : StrictMono (iterExp2 k) := by
  induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih => exact fun _ _ h ↦ _root_.Nat.pow_lt_pow_right (by decide) (ih h)

/-- Base-$2$ tetration is monotone in its second (exponent) argument. -/
@[gcongr]
theorem iterExp2_mono_right {x y : ℕ} (k : ℕ) (h : x ≤ y) : iterExp2 k x ≤ iterExp2 k y :=
  (iterExp2_strictMono_right k).monotone h

/-- `PaperLib.Nat.iterExp2 · x` is strictly monotone in the tower height $k$ for every
$x : \mathbb{N}$. -/
theorem iterExp2_strictMono_left (x : ℕ) : StrictMono (fun k ↦ iterExp2 k x) :=
  strictMono_nat_of_lt_succ fun k ↦ lt_iterExp2_succ k x

/-- Base-$2$ tetration is monotone in its first (tower-height) argument. -/
@[gcongr]
theorem iterExp2_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : ℕ) : iterExp2 k₁ x ≤ iterExp2 k₂ x :=
  (iterExp2_strictMono_left x).monotone h

/-- Gentzen's rank-lowering shift law for base-$2$ tetration: feeding $2^x$ into a tower of height
$r$ equals feeding $x$ into a tower of height $r + 1$. -/
theorem iterExp2_two_pow (r x : ℕ) : iterExp2 r (2 ^ x) = iterExp2 (r + 1) x := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [iterExp2_succ, ih]

end Nat

/-! ### 2. Countable Tree Ordinals and Arithmetic -/

/-- Countable Brouwer--Kleene tree ordinals, inductively generated by zero, successor, and
$\mathbb{N}$-indexed fundamental sequences. -/
inductive TreeOrdinal : Type
  /-- The zero tree ordinal. -/
  | zero : TreeOrdinal
  /-- Successor of a tree ordinal. -/
  | succ : TreeOrdinal → TreeOrdinal
  /-- Supremum (limit node) of a countable fundamental sequence `ℕ → TreeOrdinal`. -/
  | sup : (ℕ → TreeOrdinal) → TreeOrdinal

namespace TreeOrdinal

/-- Zero instance on `PaperLib.TreeOrdinal`, given by `PaperLib.TreeOrdinal.zero`. -/
instance instZero : Zero TreeOrdinal where
  zero := zero

/-- Definitional characterization of `(0 : TreeOrdinal)`. -/
theorem zero_def : (0 : TreeOrdinal) = zero := rfl

/-- One instance on `PaperLib.TreeOrdinal`, given by `PaperLib.TreeOrdinal.zero.succ`. -/
instance instOne : One TreeOrdinal where
  one := zero.succ

/-- Definitional characterization of `(1 : TreeOrdinal)`. -/
theorem one_def : (1 : TreeOrdinal) = zero.succ := rfl

/-- `PaperLib.TreeOrdinal` is inhabited by `0`. -/
instance instInhabited : Inhabited TreeOrdinal where
  default := 0

/-- `(0 : TreeOrdinal)` and `(1 : TreeOrdinal)` are distinct constructors. -/
theorem zero_ne_one : (0 : TreeOrdinal) ≠ 1 := by
  intro h
  cases h

/-- `PaperLib.TreeOrdinal` is nontrivial, witnessed by `0 ≠ 1`. -/
instance instNontrivial : Nontrivial TreeOrdinal where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩

/-- Right-recursive ordinal addition on `PaperLib.TreeOrdinal`. -/
@[expose]
def add (α : TreeOrdinal) : TreeOrdinal → TreeOrdinal
  | zero => α
  | succ β => succ (add α β)
  | sup f => sup fun i ↦ add α (f i)

/-- Addition instance on `PaperLib.TreeOrdinal` backed by `PaperLib.TreeOrdinal.add`. -/
instance instAdd : Add TreeOrdinal where
  add := add

/-- Definitional identification of `α + β` with `PaperLib.TreeOrdinal.add α β`. -/
theorem add_def (α β : TreeOrdinal) : α + β = add α β := rfl

/-- Constructor-normal-form right identity `α + zero = α`. -/
@[simp, grind =]
theorem add_zero_ctor (α : TreeOrdinal) : α + zero = α := rfl

/-- Right identity law for tree-ordinal addition: $\alpha + 0 = \alpha$. -/
@[simp, grind =]
theorem add_zero (α : TreeOrdinal) : α + 0 = α := rfl

/-- Successor recursion law for tree-ordinal addition:
$\alpha + \mathrm{succ}(\beta) = \mathrm{succ}(\alpha + \beta)$. -/
@[simp, grind =]
theorem add_succ (α β : TreeOrdinal) : α + succ β = succ (α + β) := rfl

/-- Supremum continuity law in the right argument of tree-ordinal addition. -/
@[simp, grind =]
theorem add_sup (α : TreeOrdinal) (f : ℕ → TreeOrdinal) :
    α + sup f = sup fun i ↦ α + f i := rfl

/-- Left identity law for tree-ordinal addition: $0 + \alpha = \alpha$. -/
@[simp, grind =]
theorem zero_add (α : TreeOrdinal) : 0 + α = α := by
  induction α with
  | zero => rfl
  | succ β ih => exact congrArg succ ih
  | sup f ih => exact congrArg sup (funext ih)

/-- Constructor-normal-form left identity `zero + α = α`. -/
@[simp, grind =]
theorem zero_ctor_add (α : TreeOrdinal) : zero + α = α :=
  zero_add α

/-- Associativity of tree-ordinal addition: $(\alpha + \beta) + \gamma = \alpha + (\beta + \gamma)$.
-/
@[simp, grind =]
theorem add_assoc (α β γ : TreeOrdinal) : α + β + γ = α + (β + γ) := by
  induction γ with
  | zero => rfl
  | succ γ ih => exact congrArg succ ih
  | sup f ih => exact congrArg sup (funext ih)

/-- Right multiplication of a tree ordinal $\alpha$ by a finite natural number $m \in \mathbb{N}$,
defined recursively by $\alpha \cdot 0 = 0$ and $\alpha \cdot (m + 1) = \alpha \cdot m + \alpha$. -/
@[expose]
def mulNat (α : TreeOrdinal) : ℕ → TreeOrdinal
  | 0 => 0
  | m + 1 => mulNat α m + α

/-- Definitional expansion of `PaperLib.TreeOrdinal.mulNat`. -/
theorem mulNat_def (α : TreeOrdinal) (m : ℕ) :
    α.mulNat m = match m with | 0 => 0 | m + 1 => α.mulNat m + α := by
  cases m <;> rfl

/-- Multiplying a tree ordinal on the right by $0$ yields $0$. -/
@[simp, grind =]
theorem mulNat_zero (α : TreeOrdinal) : α.mulNat 0 = 0 := rfl

/-- Multiplying a tree ordinal on the right by $m + 1$ adds one copy of $\alpha$ on the right. -/
@[simp, grind =]
theorem mulNat_succ (α : TreeOrdinal) (m : ℕ) : α.mulNat (m + 1) = α.mulNat m + α := rfl

/-- Multiplying a tree ordinal on the right by $1$ yields $\alpha$. -/
@[grind =]
theorem mulNat_one (α : TreeOrdinal) : α.mulNat 1 = α :=
  zero_add α

/-- The canonical tree representation of $\omega$ with positive finite multiples
$i \mapsto 1 \cdot (i + 1)$. -/
@[expose]
def omegaTree : TreeOrdinal :=
  sup fun i ↦ (1 : TreeOrdinal).mulNat (i + 1)

/-- Definitional expansion of `PaperLib.TreeOrdinal.omegaTree`. -/
theorem omegaTree_def : omegaTree = sup fun i ↦ (1 : TreeOrdinal).mulNat (i + 1) := rfl

/-- Base-$\omega$ tree exponentiation $\omega^\alpha$, sending $0 \mapsto 1$,
$\mathrm{succ}(\beta) \mapsto \sup_i (\omega^\beta \cdot (i + 1))$, and commuting with `sup`. -/
@[expose]
def omegaPow : TreeOrdinal → TreeOrdinal
  | zero => 1
  | succ β => sup fun i ↦ (omegaPow β).mulNat (i + 1)
  | sup f => sup fun i ↦ omegaPow (f i)

/-- Definitional expansion of `PaperLib.TreeOrdinal.omegaPow` by structural cases. -/
theorem omegaPow_def (α : TreeOrdinal) :
    α.omegaPow = match α with
      | zero => 1
      | succ β => sup fun i ↦ (omegaPow β).mulNat (i + 1)
      | sup f => sup fun i ↦ omegaPow (f i) := by
  cases α <;> rfl

/-- Constructor-normal-form evaluation `zero.omegaPow = 1`. -/
@[simp, grind =]
theorem omegaPow_zero_ctor : zero.omegaPow = 1 := rfl

/-- Base-$\omega$ tree exponentiation at $0$ equals $1$. -/
@[simp, grind =]
theorem omegaPow_zero : (0 : TreeOrdinal).omegaPow = 1 := rfl

/-- Base-$\omega$ tree exponentiation at $\mathrm{succ}(\beta)$ is the supremum of positive finite
multiples of $\omega^\beta$. -/
@[simp, grind =]
theorem omegaPow_succ (β : TreeOrdinal) :
    (succ β).omegaPow = sup fun i ↦ β.omegaPow.mulNat (i + 1) := rfl

/-- Base-$\omega$ tree exponentiation at $1$ coincides with `PaperLib.TreeOrdinal.omegaTree`. -/
theorem omegaPow_one : (1 : TreeOrdinal).omegaPow = omegaTree := by
  simp only [one_def, omegaPow_succ, omegaPow_zero_ctor, omegaTree_def]

/-- Base-$\omega$ tree exponentiation commutes with countable suprema. -/
@[simp, grind =]
theorem omegaPow_sup (f : ℕ → TreeOrdinal) :
    (sup f).omegaPow = sup fun i ↦ (f i).omegaPow := rfl

/-- The finite $\omega$-exponential tower $\omega_0 = 0$, $\omega_{n + 1} = \omega^{\omega_n}$ in
`PaperLib.TreeOrdinal`. -/
@[expose]
def omegaTower : ℕ → TreeOrdinal
  | 0 => 0
  | n + 1 => (omegaTower n).omegaPow

/-- Definitional expansion of `PaperLib.TreeOrdinal.omegaTower`. -/
theorem omegaTower_def (n : ℕ) :
    omegaTower n = match n with | 0 => 0 | n + 1 => (omegaTower n).omegaPow := by
  cases n <;> rfl

/-- Height-$0$ $\omega$-tower is $0$. -/
@[simp, grind =]
theorem omegaTower_zero : omegaTower 0 = 0 := rfl

/-- Height-$(n + 1)$ $\omega$-tower applies `PaperLib.TreeOrdinal.omegaPow` to height $n$. -/
@[simp, grind =]
theorem omegaTower_succ (n : ℕ) : omegaTower (n + 1) = (omegaTower n).omegaPow := rfl

/-! ### 3. Ordinal Evaluation up to ε₀ -/

/-- Transfinite set-theoretic evaluation of a countable tree ordinal in `Ordinal.{0}`. -/
noncomputable def toOrdinal : TreeOrdinal → Ordinal.{0}
  | zero => 0
  | succ β => β.toOrdinal + 1
  | sup f => ⨆ i : ℕ, (f i).toOrdinal

/-- Definitional expansion of `PaperLib.TreeOrdinal.toOrdinal` by structural cases. -/
theorem toOrdinal_def (α : TreeOrdinal) :
    α.toOrdinal = match α with
      | zero => 0
      | succ β => β.toOrdinal + 1
      | sup f => ⨆ i : ℕ, (f i).toOrdinal := by
  cases α <;> rfl

/-- Constructor-normal-form evaluation `zero.toOrdinal = 0`. -/
@[simp, grind =]
theorem toOrdinal_zero_ctor : zero.toOrdinal = 0 := by rfl

/-- `PaperLib.TreeOrdinal.toOrdinal` maps `0` to `0 : Ordinal.{0}`. -/
@[simp, grind =]
theorem toOrdinal_zero : (0 : TreeOrdinal).toOrdinal = 0 := by rfl

/-- `PaperLib.TreeOrdinal.toOrdinal` maps `succ β` to `β.toOrdinal + 1`. -/
@[simp, grind =]
theorem toOrdinal_succ (β : TreeOrdinal) : (succ β).toOrdinal = β.toOrdinal + 1 := by rfl

/-- `PaperLib.TreeOrdinal.toOrdinal` maps `1` to `1 : Ordinal.{0}`. -/
@[simp, grind =]
theorem toOrdinal_one : (1 : TreeOrdinal).toOrdinal = 1 := by
  simp only [one_def, toOrdinal_succ, toOrdinal_zero_ctor, _root_.zero_add]

/-- `PaperLib.TreeOrdinal.toOrdinal` maps `sup f` to the countable supremum
`⨆ i : ℕ, (f i).toOrdinal`. -/
@[simp, grind =]
theorem toOrdinal_sup (f : ℕ → TreeOrdinal) :
    (sup f).toOrdinal = ⨆ i : ℕ, (f i).toOrdinal := by rfl

/-- `PaperLib.TreeOrdinal.toOrdinal` is an additive homomorphism:
$(\alpha + \beta).\mathrm{toOrdinal} = \alpha.\mathrm{toOrdinal} + \beta.\mathrm{toOrdinal}$. -/
theorem toOrdinal_add (α β : TreeOrdinal) :
    (α + β).toOrdinal = α.toOrdinal + β.toOrdinal := by
  induction β with
  | zero => simp only [add_zero_ctor, toOrdinal_zero_ctor, _root_.add_zero]
  | succ β ih => rw [add_succ, toOrdinal_succ, toOrdinal_succ, ih, _root_.add_assoc]
  | sup f ih => simp only [add_sup, toOrdinal_sup, Ordinal.add_iSup, ih]

/-- `PaperLib.TreeOrdinal.toOrdinal` carries right multiplication by $m \in \mathbb{N}$ to ordinal
multiplication $\alpha.\mathrm{toOrdinal} \cdot m$. -/
theorem toOrdinal_mulNat (α : TreeOrdinal) (m : ℕ) :
    (α.mulNat m).toOrdinal = α.toOrdinal * m := by
  induction m with
  | zero => simp only [mulNat_zero, toOrdinal_zero, Nat.cast_zero, mul_zero]
  | succ m ih =>
    rw [mulNat_succ, toOrdinal_add, ih, Nat.cast_add, Nat.cast_one, mul_add_one]

/-- Helper identifying the supremum of positive finite ordinal multiples $o \cdot (i + 1)$ with
$o \cdot \omega$. -/
private lemma iSup_mul_succ_natCast (o : Ordinal.{0}) :
    (⨆ i : ℕ, o * (i + 1 : ℕ)) = o * Ordinal.omega0 := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun i ↦ ?_
    exact mul_le_mul_right (Ordinal.natCast_lt_omega0 (i + 1)).le o
  · rw [← Ordinal.iSup_mul_natCast]
    refine Ordinal.iSup_le fun n ↦ ?_
    exact (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) o).trans
      (Ordinal.le_iSup (fun i : ℕ ↦ o * (i + 1 : ℕ)) n)

/-- `PaperLib.TreeOrdinal.omegaTree` evaluates to Cantor's first infinite ordinal $\omega$
(`Ordinal.omega0`). -/
theorem toOrdinal_omegaTree : omegaTree.toOrdinal = Ordinal.omega0 := by
  rw [omegaTree_def, toOrdinal_sup]
  simp_rw [toOrdinal_mulNat, toOrdinal_one]
  simpa only [one_mul] using iSup_mul_succ_natCast 1

/-- `PaperLib.TreeOrdinal.omegaPow` evaluates to ordinal base-$\omega$ exponentiation
`Ordinal.omega0 ^ α.toOrdinal`. -/
theorem toOrdinal_omegaPow (α : TreeOrdinal) :
    α.omegaPow.toOrdinal = Ordinal.omega0 ^ α.toOrdinal := by
  induction α with
  | zero => simp only [omegaPow_zero_ctor, toOrdinal_one, toOrdinal_zero_ctor, Ordinal.opow_zero]
  | succ β ih =>
    simp only [omegaPow_succ, toOrdinal_sup, toOrdinal_mulNat, ih, toOrdinal_succ,
      Ordinal.opow_add_one]
    exact iSup_mul_succ_natCast (Ordinal.omega0 ^ β.toOrdinal)
  | sup f ih =>
    simp only [omegaPow_sup, toOrdinal_sup, ih]
    exact ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).leftOrdContinuous.map_ciSup
      Ordinal.bddAbove_of_small).symm

/-- `PaperLib.TreeOrdinal.omegaTower n` evaluates to the $n$-fold iterate of $o \mapsto \omega^o$
starting at $0$. -/
theorem toOrdinal_omegaTower (n : ℕ) :
    (omegaTower n).toOrdinal = (fun o : Ordinal.{0} ↦ Ordinal.omega0 ^ o)^[n] 0 := by
  induction n with
  | zero => simp only [omegaTower_zero, toOrdinal_zero, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [omegaTower_succ, toOrdinal_omegaPow, ih, Function.iterate_succ_apply']

/-- Every finite $\omega$-exponential tower `PaperLib.TreeOrdinal.omegaTower n` evaluates strictly
below $\varepsilon_0$ (`Ordinal.epsilon 0`). -/
theorem toOrdinal_omegaTower_lt_epsilon0 (n : ℕ) :
    (omegaTower n).toOrdinal < Ordinal.epsilon 0 := by
  rw [toOrdinal_omegaTower]
  exact Ordinal.iterate_omega0_opow_lt_epsilon_zero n

/-- The countable supremum of `PaperLib.TreeOrdinal.omegaTower n` in `Ordinal.{0}` equals Cantor's
first epsilon number $\varepsilon_0$ (`Ordinal.epsilon 0`). -/
theorem iSup_toOrdinal_omegaTower_eq_epsilon0 :
    (⨆ n : ℕ, (omegaTower n).toOrdinal) = Ordinal.epsilon 0 := by
  simp_rw [toOrdinal_omegaTower, Ordinal.epsilon_zero_eq_nfp, Ordinal.iSup_iterate_eq_nfp]

/-! ### 4. Hardy and Löb--Wainer Hierarchies and Monotone Trees -/

/-- The Hardy hierarchy $H_\alpha : \mathbb{N} \to \mathbb{N}$ indexed by countable tree ordinals,
defined by $H_0(k) = k$, $H_{\mathrm{succ}(\beta)}(k) = H_\beta(k + 1)$, and diagonalization
$H_{\sup f}(k) = H_{f(k)}(k)$ at limit trees. -/
@[expose]
def hardy : TreeOrdinal → ℕ → ℕ
  | zero, k => k
  | succ β, k => hardy β (k + 1)
  | sup f, k => hardy (f k) k

/-- Definitional expansion of `PaperLib.TreeOrdinal.hardy` by structural cases. -/
theorem hardy_def (α : TreeOrdinal) (k : ℕ) :
    α.hardy k = match α with
      | zero => k
      | succ β => β.hardy (k + 1)
      | sup f => (f k).hardy k := by
  cases α <;> rfl

/-- Constructor-normal-form evaluation `zero.hardy k = k`. -/
@[simp, grind =]
theorem hardy_zero_ctor (k : ℕ) : zero.hardy k = k := rfl

/-- $H_0$ is the identity on $\mathbb{N}$. -/
@[simp, grind =]
theorem hardy_zero (k : ℕ) : (0 : TreeOrdinal).hardy k = k := rfl

/-- $H_{\mathrm{succ}(\beta)}(k) = H_\beta(k + 1)$. -/
@[simp, grind =]
theorem hardy_succ (β : TreeOrdinal) (k : ℕ) : (succ β).hardy k = β.hardy (k + 1) := rfl

/-- $H_1(k) = k + 1$. -/
@[simp, grind =]
theorem hardy_one (k : ℕ) : (1 : TreeOrdinal).hardy k = k + 1 := rfl

/-- $H_{\sup f}(k) = H_{f(k)}(k)$ diagonalizes along the fundamental sequence $f$. -/
@[simp, grind =]
theorem hardy_sup (f : ℕ → TreeOrdinal) (k : ℕ) : (sup f).hardy k = (f k).hardy k := rfl

/-- The Löb--Wainer (fast-growing) hierarchy $F_\alpha : \mathbb{N} \to \mathbb{N}$, defined via
the Hardy--Wainer bridge $F_\alpha := H_{\omega^\alpha}$. -/
@[expose]
def wainer (α : TreeOrdinal) : ℕ → ℕ :=
  α.omegaPow.hardy

/-- Definitional expansion of `PaperLib.TreeOrdinal.wainer` as `α.omegaPow.hardy`. -/
theorem wainer_def (α : TreeOrdinal) : α.wainer = α.omegaPow.hardy := rfl

/-- Inductive predicate asserting that every limit fundamental sequence inside a tree ordinal is
pointwise Hardy-monotone and recursively consists of monotone trees. -/
inductive IsMonotoneTree : TreeOrdinal → Prop
  /-- The zero tree ordinal is monotone. -/
  | zero : IsMonotoneTree zero
  /-- Successor preserves `IsMonotoneTree`. -/
  | succ {β : TreeOrdinal} (hβ : IsMonotoneTree β) : IsMonotoneTree (succ β)
  /-- A limit tree `sup f` is monotone when each branch `f i` is monotone and $i \le j$ implies
  pointwise dominance $H_{f(i)}(k) \le H_{f(j)}(k)$. -/
  | sup {f : ℕ → TreeOrdinal} (hf : ∀ i, IsMonotoneTree (f i))
      (hmono : ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ k : ℕ, (f i).hardy k ≤ (f j).hardy k) :
      IsMonotoneTree (sup f)

/-- Composition law for the Hardy hierarchy: $H_{\alpha + \beta}(k) = H_\alpha(H_\beta(k))$. -/
theorem hardy_add (α β : TreeOrdinal) (k : ℕ) :
    (α + β).hardy k = α.hardy (β.hardy k) := by
  induction β generalizing k with
  | zero => rfl
  | succ β ih => exact ih (k + 1)
  | sup f ih => exact ih k k

/-- Iteration law for the Hardy hierarchy on finite multiples:
$H_{\alpha \cdot m}(k) = H_\alpha^{[m]}(k)$. -/
theorem hardy_mulNat (α : TreeOrdinal) (m k : ℕ) :
    (α.mulNat m).hardy k = α.hardy^[m] k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [mulNat_succ, hardy_add, ih, Function.iterate_succ_apply]

/-- Extensiveness of the Hardy hierarchy: $k \le H_\alpha(k)$ for every tree ordinal $\alpha$. -/
theorem le_hardy (α : TreeOrdinal) (k : ℕ) : k ≤ α.hardy k := by
  induction α generalizing k with
  | zero => exact le_rfl
  | succ β ih => exact (Nat.le_succ k).trans (ih (k + 1))
  | sup f ih => exact ih k k

/-- Evaluation of $H_\omega$: $H_{\omega}(k) = 2k + 1$. -/
theorem hardy_omegaTree (k : ℕ) : omegaTree.hardy k = 2 * k + 1 := by
  rw [omegaTree_def, hardy_sup, hardy_mulNat]
  have hiter : ∀ m x : ℕ, ((1 : TreeOrdinal).hardy)^[m] x = x + m := by
    intro m x
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, hardy_one, ih]
      omega
  rw [hiter]
  omega

/-- Base level of the Löb--Wainer hierarchy: $F_0(k) = k + 1$. -/
@[simp, grind =]
theorem wainer_zero (k : ℕ) : wainer 0 k = k + 1 := rfl

/-- Constructor-normal-form evaluation `zero.wainer k = k + 1`. -/
@[simp, grind =]
theorem wainer_zero_ctor (k : ℕ) : zero.wainer k = k + 1 := rfl

/-- Successor recursion law for the Löb--Wainer hierarchy:
$F_{\mathrm{succ}(\beta)}(k) = F_\beta^{[k + 1]}(k)$. -/
theorem wainer_succ (β : TreeOrdinal) (k : ℕ) :
    wainer (succ β) k = (wainer β)^[k + 1] k := by
  rw [wainer_def, omegaPow_succ, hardy_sup, hardy_mulNat, ← wainer_def]

/-- Limit diagonalization law for the Löb--Wainer hierarchy: $F_{\sup f}(k) = F_{f(k)}(k)$. -/
@[simp, grind =]
theorem wainer_sup (f : ℕ → TreeOrdinal) (k : ℕ) :
    wainer (sup f) k = wainer (f k) k := rfl

/-- Pointwise dominance of finite iterates of an extensive map on $\mathbb{N}$ as the iterate count
grows. -/
private lemma iterate_le_iterate_of_le_step {g : ℕ → ℕ} (hg_ext : ∀ x, x ≤ g x)
    {i j : ℕ} (hij : i ≤ j) (k : ℕ) : g^[i] k ≤ g^[j] k := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hg_ext (g^[m] k))

/-- Strict extensiveness of the Löb--Wainer hierarchy: $k < F_\alpha(k)$ for every tree ordinal
$\alpha$ and $k \in \mathbb{N}$. -/
theorem lt_wainer (α : TreeOrdinal) (k : ℕ) : k < α.wainer k := by
  induction α generalizing k with
  | zero =>
    rw [wainer_zero_ctor]
    exact Nat.lt_succ_self k
  | succ β ih =>
    rw [wainer_succ, Function.iterate_succ_apply]
    exact (ih k).trans_le
      (iterate_le_iterate_of_le_step (fun x ↦ (ih x).le) (Nat.zero_le k) (wainer β k))
  | sup f ih =>
    rw [wainer_sup]
    exact ih k k

/-- Level-$1$ exact formula for the Löb--Wainer hierarchy: $F_1(k) = 2k + 1$. -/
theorem wainer_one (k : ℕ) : wainer 1 k = 2 * k + 1 := by
  rw [wainer_def, omegaPow_one, hardy_omegaTree]

/-- Subtraction-free closed form for iterates of $F_1(x) = 2x + 1$:
$(F_1^{[m]}(k)) + 1 = 2^m (k + 1)$. -/
private lemma iterate_wainer_one_add_one (m k : ℕ) :
    (wainer 1)^[m] k + 1 = 2 ^ m * (k + 1) := by
  induction m generalizing k with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, wainer_one, pow_succ]
    have htwo : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [htwo, ← Nat.mul_assoc]

/-- Exact closed form for level $2$ of the Löb--Wainer hierarchy:
$F_2(k) + 1 = 2^{k + 1}(k + 1)$. -/
theorem wainer_two_add_one (k : ℕ) : wainer (succ 1) k + 1 = 2 ^ (k + 1) * (k + 1) := by
  rw [wainer_succ, iterate_wainer_one_add_one]

/-- Exponential lower bound at level $2$ of the Löb--Wainer hierarchy:
$2^k \le F_2(k)$ for all $k \in \mathbb{N}$ (with equality at $k = 0$, where $2^0 = 1 = F_2(0)$). -/
theorem two_pow_le_wainer_two (k : ℕ) : 2 ^ k ≤ wainer (succ 1) k := by
  have hmul : 2 ^ k * 2 ≤ wainer (succ 1) k + 1 := by
    rw [wainer_two_add_one, pow_succ]
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (2 ^ k * 2) (Nat.succ_le_succ (Nat.zero_le k))
  omega

/-- Strict exponential dominance at level $2$ of the Löb--Wainer hierarchy for positive arguments:
$2^k < F_2(k)$ whenever $0 < k$. -/
theorem two_pow_lt_wainer_two {k : ℕ} (hk : 0 < k) : 2 ^ k < wainer (succ 1) k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmul : 2 ^ k * 2 * 2 ≤ wainer (succ 1) k + 1 := by
    rw [wainer_two_add_one, pow_succ]
    exact Nat.mul_le_mul_left (2 ^ k * 2) (Nat.succ_le_succ hk)
  omega

/-- Constructor-normal-form monotonicity `zero.IsMonotoneTree`. -/
@[simp]
theorem isMonotoneTree_zero_ctor : zero.IsMonotoneTree :=
  IsMonotoneTree.zero

/-- Zero `(0 : TreeOrdinal)` satisfies `PaperLib.TreeOrdinal.IsMonotoneTree`. -/
@[simp]
theorem isMonotoneTree_zero : (0 : TreeOrdinal).IsMonotoneTree :=
  IsMonotoneTree.zero

/-- Inversion and introduction equivalence for `PaperLib.TreeOrdinal.IsMonotoneTree` on
`succ β`. -/
@[simp, grind =]
theorem isMonotoneTree_succ_iff {β : TreeOrdinal} :
    (succ β).IsMonotoneTree ↔ β.IsMonotoneTree :=
  ⟨fun h ↦ by cases h with | succ hβ => exact hβ, IsMonotoneTree.succ⟩

/-- One `(1 : TreeOrdinal)` satisfies `PaperLib.TreeOrdinal.IsMonotoneTree`. -/
@[simp]
theorem isMonotoneTree_one : (1 : TreeOrdinal).IsMonotoneTree :=
  IsMonotoneTree.succ IsMonotoneTree.zero

/-- Inversion and introduction equivalence for `PaperLib.TreeOrdinal.IsMonotoneTree` on
`sup f`. -/
@[grind =]
theorem isMonotoneTree_sup_iff {f : ℕ → TreeOrdinal} :
    (sup f).IsMonotoneTree ↔
      (∀ i, (f i).IsMonotoneTree) ∧
        ∀ ⦃i j : ℕ⦄, i ≤ j → ∀ k : ℕ, (f i).hardy k ≤ (f j).hardy k :=
  ⟨fun h ↦ by cases h with | sup hf hmono => exact ⟨hf, hmono⟩,
    fun ⟨hf, hmono⟩ ↦ IsMonotoneTree.sup hf hmono⟩

/-- Every monotone tree ordinal has a strictly monotone Hardy function $H_\alpha$. -/
theorem IsMonotoneTree.strictMono_hardy {α : TreeOrdinal} (h : α.IsMonotoneTree) :
    StrictMono α.hardy := by
  induction h with
  | zero => exact fun _ _ hlt ↦ hlt
  | succ _ ih => exact fun _ _ hlt ↦ ih (Nat.add_lt_add_right hlt 1)
  | @sup f _ hmono ih =>
    intro k₁ k₂ hlt
    calc
      (TreeOrdinal.sup f).hardy k₁ = (f k₁).hardy k₁ := rfl
      _ < (f k₁).hardy k₂ := ih k₁ hlt
      _ ≤ (f k₂).hardy k₂ := hmono hlt.le k₂
      _ = (TreeOrdinal.sup f).hardy k₂ := rfl

/-- Every monotone tree ordinal has a monotone Hardy function $H_\alpha$. -/
theorem IsMonotoneTree.monotone_hardy {α : TreeOrdinal} (h : α.IsMonotoneTree) :
    Monotone α.hardy :=
  h.strictMono_hardy.monotone

/-- `PaperLib.TreeOrdinal.IsMonotoneTree` is closed under tree-ordinal addition. -/
theorem IsMonotoneTree.add {α β : TreeOrdinal} (hα : α.IsMonotoneTree) (hβ : β.IsMonotoneTree) :
    (α + β).IsMonotoneTree := by
  induction hβ with
  | zero => exact hα
  | succ _ ih => exact IsMonotoneTree.succ ih
  | sup _ hmono ih =>
    refine IsMonotoneTree.sup ih fun i j hij k ↦ ?_
    rw [← add_def, ← add_def, hardy_add, hardy_add]
    exact hα.monotone_hardy (hmono hij k)

/-- `PaperLib.TreeOrdinal.IsMonotoneTree` is closed under right multiplication by
$m \in \mathbb{N}$. -/
theorem IsMonotoneTree.mulNat {α : TreeOrdinal} (hα : α.IsMonotoneTree) (m : ℕ) :
    (α.mulNat m).IsMonotoneTree := by
  induction m with
  | zero => exact isMonotoneTree_zero
  | succ m ih => exact ih.add hα

/-- If $\beta.\mathrm{omegaPow}$ is a monotone tree ordinal, then
$(\mathrm{succ}(\beta)).\mathrm{omegaPow}$ is also a monotone tree ordinal. -/
theorem isMonotoneTree_omegaPow_succ {β : TreeOrdinal} (h : β.omegaPow.IsMonotoneTree) :
    (succ β).omegaPow.IsMonotoneTree := by
  refine IsMonotoneTree.sup (fun i ↦ h.mulNat (i + 1)) fun i j hij k ↦ ?_
  rw [hardy_mulNat, hardy_mulNat]
  exact iterate_le_iterate_of_le_step (le_hardy β.omegaPow) (Nat.add_le_add_right hij 1) k

/-- The canonical limit tree `PaperLib.TreeOrdinal.omegaTree` satisfies
`PaperLib.TreeOrdinal.IsMonotoneTree`. -/
theorem isMonotoneTree_omegaTree : omegaTree.IsMonotoneTree := by
  rw [← omegaPow_one, one_def]
  exact isMonotoneTree_omegaPow_succ (by simpa only [omegaPow_zero_ctor] using isMonotoneTree_one)

/-- `PaperLib.TreeOrdinal.omegaTree` is nonzero. -/
theorem omegaTree_ne_zero : omegaTree ≠ 0 := by
  intro h
  cases h

/-- There exists a nonzero countable tree ordinal satisfying `PaperLib.TreeOrdinal.IsMonotoneTree`,
witnessed by `PaperLib.TreeOrdinal.omegaTree`. -/
theorem exists_ne_zero_isMonotoneTree : ∃ α : TreeOrdinal, α ≠ 0 ∧ α.IsMonotoneTree :=
  ⟨omegaTree, omegaTree_ne_zero, isMonotoneTree_omegaTree⟩

/-- There exists a countable tree ordinal whose fundamental sequence is not Hardy-monotone,
violating `PaperLib.TreeOrdinal.IsMonotoneTree`. -/
theorem exists_not_isMonotoneTree : ∃ α : TreeOrdinal, ¬ α.IsMonotoneTree := by
  refine ⟨sup fun i ↦ if i = 0 then 1 else 0, fun h ↦ ?_⟩
  have hmono := (isMonotoneTree_sup_iff.mp h).2 (Nat.zero_le 1) 0
  simp only [ite_true, Nat.one_ne_zero, ite_false, hardy_one, hardy_zero] at hmono
  exact Nat.not_succ_le_zero 0 hmono

end TreeOrdinal

end PaperLib
