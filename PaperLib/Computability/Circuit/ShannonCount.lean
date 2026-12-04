module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Size Circuit Enumeration, Minimum Circuit Complexity, and Shannon's Counting Theorem

This module formalizes fixed-size circuit enumeration, canonical truth-table DNF synthesis, minimum
De Morgan circuit gate complexity, and Shannon's counting lower bound over finite input variable
types:

- Fixed-size circuit decomposition (`fixedSizeCircuitEquiv`) identifying straight-line De Morgan
  circuits of exact gate size $s \in \mathbb{N}$ with pairs of stage-indexed gate tuples and
  stage-$s$ output wires, inducing `Fintype` structure (`instFintypeFixedSizeCircuit`), the exact
  product cardinality formula (`card_fixedSizeCircuit`), and the polynomial-exponential upper bound
  $3^s (|\alpha| + s + 2)^{2s + 1}$ (`card_fixedSizeCircuit_le`).
- Canonical truth-table literal-cube DNF synthesis (`dnfLitCircuit`, `dnfCubeCircuit`,
  `dnfCircuit`), computing every Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$
  over `[Fintype α]` (`computes_dnfCircuit`, `eval_dnfCircuit`) within gate size
  $|\{a \mid f(a) = \mathrm{true}\}| \cdot (2|\alpha| + 1)$ (`size_dnfCircuit_le`,
  `exists_hasCircuitSize`).
- Minimum circuit complexity (`minCircuitSize`), well-ordered minimality and upper-set equivalence
  (`hasCircuitSize_minCircuitSize`, `hasCircuitSize_iff_minCircuitSize_le`,
  `lt_minCircuitSize_iff_not_hasCircuitSize`), complexity $0$ for constants and projections
  (`minCircuitSize_const`, `minCircuitSize_var`), one-gate subadditivity under Boolean connectives
  (`minCircuitSize_compl_le`, `minCircuitSize_not_le`, `minCircuitSize_inf_le`,
  `minCircuitSize_sup_le`), and two-variable parity bounds (`minCircuitSize_xor_pos`,
  `minCircuitSize_xor_le_four`).
- Shannon's counting theorem (`card_hasCircuitSize_le`,
  `two_pow_two_pow_le_card_lt_minCircuitSize_add`, `exists_lt_minCircuitSize_of_lt`,
  `half_card_le_card_lt_minCircuitSize_of_le`) and the explicit quantitative exponential lower bound
  for all $n \ge 2$ (`shannon_count_bound_quarter_div`, `half_bool_functions_hard`,
  `half_bool_functions_mul_hard`, `exists_hard_bool_function`) proving that at least half of all
  $n$-variable Boolean functions satisfy $\lfloor 2^n / (4n) \rfloor < \mathrm{size}_{\min}(f)$ and
  $2^n < 4n \cdot \mathrm{size}_{\min}(f)$.

## Main declarations

- `BooleanCircuit.fixedSizeCircuitEquiv`, `BooleanCircuit.instFintypeFixedSizeCircuit`,
  `BooleanCircuit.card_fixedSizeCircuit`, `BooleanCircuit.card_fixedSizeCircuit_le`: fixed-size
  circuit equivalence, finite enumeration, and exact/polynomial-exponential gate counts.
- `BooleanCircuit.dnfLitCircuit`, `BooleanCircuit.dnfCubeCircuit`, `BooleanCircuit.dnfCircuit`,
  `BooleanCircuit.computes_dnfCircuit`, `BooleanCircuit.size_dnfCircuit_le`,
  `BooleanCircuit.exists_hasCircuitSize`: canonical truth-table DNF synthesis and universal circuit
  realizability over finite input alphabets.
- `BooleanCircuit.minCircuitSize`, `BooleanCircuit.hasCircuitSize_minCircuitSize`,
  `BooleanCircuit.hasCircuitSize_iff_minCircuitSize_le`,
  `BooleanCircuit.lt_minCircuitSize_iff_not_hasCircuitSize`: minimum De Morgan circuit complexity
  and order-theoretic characterizations.
- `BooleanCircuit.minCircuitSize_const`, `BooleanCircuit.minCircuitSize_var`,
  `BooleanCircuit.minCircuitSize_compl_le`, `BooleanCircuit.minCircuitSize_inf_le`,
  `BooleanCircuit.minCircuitSize_sup_le`: algebraic complexity bounds for constants, projections,
  and De Morgan connectives.
- `BooleanCircuit.card_hasCircuitSize_le`,
  `BooleanCircuit.two_pow_two_pow_le_card_lt_minCircuitSize_add`,
  `BooleanCircuit.exists_lt_minCircuitSize_of_lt`,
  `BooleanCircuit.half_card_le_card_lt_minCircuitSize_of_le`: Shannon's general counting bounds,
  existence criterion, and majority hardness criterion.
- `BooleanCircuit.shannon_count_bound_quarter_div`, `BooleanCircuit.half_bool_functions_hard`,
  `BooleanCircuit.half_bool_functions_mul_hard`, `BooleanCircuit.exists_hard_bool_function`:
  explicit $2^n / (4n)$ exponential circuit lower bounds for all $n \ge 2$.
-/

@[expose] public section

namespace BooleanCircuit

/-! ### Fixed-Size Circuit Equivalence and Cardinality -/

section FixedSize

/-- Canonical equivalence between straight-line De Morgan circuits over $\alpha$ of exact gate
size $s \in \mathbb{N}$ and pairs consisting of a stage-indexed gate sequence
$(g_k)_{k \in \mathrm{Fin}\, s}$ and a stage-$s$ output wire. -/
def fixedSizeCircuitEquiv (α : Type*) (s : ℕ) :
    {C : Circuit α // C.size = s} ≃ ((k : Fin s) → Gate α k.val) × Wire α s where
  toFun C := (fun k ↦ C.val.gates (Fin.cast C.property.symm k), C.val.output.castLE C.property.le)
  invFun p := ⟨⟨s, p.1, p.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨sz, g, o⟩, rfl⟩
    simp only [Wire.castLE_rfl]
    rfl
  right_inv := by
    rintro ⟨g, o⟩
    simp only [Wire.castLE_rfl]
    rfl

/-- Application formula for `fixedSizeCircuitEquiv`. -/
@[simp, grind =]
lemma fixedSizeCircuitEquiv_apply (α : Type*) (s : ℕ) (C : {C : Circuit α // C.size = s}) :
    fixedSizeCircuitEquiv α s C =
      (fun k : Fin s ↦ C.val.gates (Fin.cast C.property.symm k),
        C.val.output.castLE C.property.le) := rfl

/-- Inverse application formula for `(fixedSizeCircuitEquiv α s).symm`. -/
@[simp, grind =]
lemma fixedSizeCircuitEquiv_symm_apply (α : Type*) (s : ℕ)
    (p : ((k : Fin s) → Gate α k.val) × Wire α s) :
    (fixedSizeCircuitEquiv α s).symm p = ⟨⟨s, p.1, p.2⟩, rfl⟩ := rfl

/-- For every input type $\alpha$ and gate size $s \in \mathbb{N}$, the subtype of straight-line De
Morgan circuits over $\alpha$ of exact gate size $s$ is nontrivial. -/
instance instNontrivialFixedSizeCircuit {α : Type*} {s : ℕ} :
    Nontrivial {C : Circuit α // C.size = s} :=
  ⟨⟨(fixedSizeCircuitEquiv α s).symm (fun _ ↦ .compl (.const false), .const false),
    (fixedSizeCircuitEquiv α s).symm (fun _ ↦ .compl (.const false), .const true),
    fun h ↦ by
      have hp := (fixedSizeCircuitEquiv α s).symm.injective h
      exact Bool.false_ne_true (Wire.const.inj (congrArg Prod.snd hp))⟩⟩

/-- Finite enumeration of straight-line De Morgan circuits over a finite input alphabet $\alpha$
having exact gate size $s \in \mathbb{N}$. -/
instance instFintypeFixedSizeCircuit {α : Type*} [Fintype α] {s : ℕ} :
    Fintype {C : Circuit α // C.size = s} :=
  Fintype.ofEquiv _ (fixedSizeCircuitEquiv α s).symm

/-- Exact cardinality of straight-line De Morgan circuits of gate size $s \in \mathbb{N}$ over a
finite input alphabet $\alpha$:
$|\{C : \mathrm{Circuit}\, \alpha \mid C.\mathrm{size} = s\}| =
(|\alpha| + s + 2) \prod_{k \in \mathrm{Fin}\, s} ((|\alpha| + k + 2) + 2(|\alpha| + k + 2)^2)$. -/
theorem card_fixedSizeCircuit {α : Type*} [Fintype α] (s : ℕ) :
    Fintype.card {C : Circuit α // C.size = s} =
      (Fintype.card α + s + 2) *
        ∏ k : Fin s, ((Fintype.card α + k.val + 2) + 2 * (Fintype.card α + k.val + 2) ^ 2) := by
  rw [Fintype.card_congr (fixedSizeCircuitEquiv α s), Fintype.card_prod, Fintype.card_pi,
    Wire.card, mul_comm]
  simp only [Gate.card]

/-- Polynomial-exponential upper bound on the number of straight-line De Morgan circuits of exact
gate size $s \in \mathbb{N}$ over a finite input alphabet $\alpha$:
$|\{C : \mathrm{Circuit}\, \alpha \mid C.\mathrm{size} = s\}| \le
3^s (|\alpha| + s + 2)^{2s + 1}$. -/
theorem card_fixedSizeCircuit_le {α : Type*} [Fintype α] (s : ℕ) :
    Fintype.card {C : Circuit α // C.size = s} ≤
      3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1) := by
  rw [Fintype.card_congr (fixedSizeCircuitEquiv α s), Fintype.card_prod, Fintype.card_pi, Wire.card]
  have hprod : ∏ k : Fin s, Fintype.card (Gate α k.val) ≤
      ∏ _k : Fin s, (3 * (Fintype.card α + s + 2) ^ 2) := by
    refine Finset.prod_le_prod fun k _ ↦ ?_
    refine (Gate.card_le k.val).trans (Nat.mul_le_mul_left 3 ?_)
    exact Nat.pow_le_pow_left (by omega) 2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  calc (∏ k : Fin s, Fintype.card (Gate α k.val)) * (Fintype.card α + s + 2)
    _ ≤ (3 * (Fintype.card α + s + 2) ^ 2) ^ s * (Fintype.card α + s + 2) :=
        Nat.mul_le_mul_right _ hprod
    _ = 3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1) := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_succ]

end FixedSize

/-! ### Truth-Table Literal-Cube DNF Synthesis -/

section DNFSynthesis

/-- Signed coordinate literal circuit $L_{a, x}$ matching assignment $a : \alpha \to \mathrm{Bool}$
at variable $x \in \alpha$: `Circuit.var x` if $a(x) = \mathrm{true}$, and `(Circuit.var x).compl`
if $a(x) = \mathrm{false}$. -/
def dnfLitCircuit {α : Type*} (a : α → Bool) (x : α) : Circuit α :=
  if a x then Circuit.var x else (Circuit.var x).compl

/-- Definitional unfolding of `dnfLitCircuit`. -/
lemma dnfLitCircuit_def {α : Type*} (a : α → Bool) (x : α) :
    dnfLitCircuit a x = if a x then Circuit.var x else (Circuit.var x).compl := rfl

/-- `dnfLitCircuit a x` evaluates to `true` at $v$ if and only if $v(x) = a(x)$. -/
@[simp, grind =]
lemma eval_dnfLitCircuit_eq_true_iff {α : Type*} (a v : α → Bool) (x : α) :
    (dnfLitCircuit a x).eval v = true ↔ v x = a x := by
  rw [dnfLitCircuit_def]
  cases ha : a x
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_compl, Circuit.eval_var,
      Bool.compl_eq_bnot, Bool.not_eq_true']
  · simp only [↓reduceIte, Circuit.eval_var]

/-- Each signed coordinate literal circuit `dnfLitCircuit a x` has gate size at most $1$. -/
lemma size_dnfLitCircuit_le {α : Type*} (a : α → Bool) (x : α) :
    (dnfLitCircuit a x).size ≤ 1 := by
  rw [dnfLitCircuit_def]
  split_ifs <;> simp only [Circuit.size_var, Circuit.size_compl, zero_le, le_refl]

private lemma eval_foldr_dnfLitCircuit {α : Type*} (a v : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc ↦ (dnfLitCircuit a x).inf acc) (Circuit.const true)).eval v = true ↔
        ∀ x ∈ xs, v x = a x
  | [] => by simp
  | x :: xs => by
    simp only [List.foldr_cons, Circuit.eval_inf, Bool.inf_eq_band, Bool.and_eq_true,
      eval_dnfLitCircuit_eq_true_iff, eval_foldr_dnfLitCircuit a v xs, List.mem_cons,
      forall_eq_or_imp]

private lemma size_foldr_dnfLitCircuit_le {α : Type*} (a : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc ↦ (dnfLitCircuit a x).inf acc) (Circuit.const true)).size ≤
        2 * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.foldr_cons, Circuit.size_inf, List.length_cons]
    have h₁ := size_dnfLitCircuit_le a x
    have h₂ := size_foldr_dnfLitCircuit_le a xs
    omega

/-- Indicator cube circuit $K_a$ over a finite input alphabet $\alpha$, folding binary conjunction
across signed coordinate literals `dnfLitCircuit a x` for all $x \in \alpha$. -/
noncomputable def dnfCubeCircuit {α : Type*} [Fintype α] (a : α → Bool) : Circuit α :=
  Finset.univ.toList.foldr (fun x acc ↦ (dnfLitCircuit a x).inf acc) (Circuit.const true)

/-- Definitional unfolding of `dnfCubeCircuit`. -/
lemma dnfCubeCircuit_def {α : Type*} [Fintype α] (a : α → Bool) :
    dnfCubeCircuit a =
      Finset.univ.toList.foldr (fun x acc ↦ (dnfLitCircuit a x).inf acc) (Circuit.const true) :=
  rfl

/-- `dnfCubeCircuit a` evaluates to `true` at $v$ if and only if $v = a$. -/
@[simp, grind =]
lemma eval_dnfCubeCircuit_eq_true_iff {α : Type*} [Fintype α] (a v : α → Bool) :
    (dnfCubeCircuit a).eval v = true ↔ v = a := by
  rw [dnfCubeCircuit_def, eval_foldr_dnfLitCircuit]
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies, funext_iff]

/-- Indicator cube circuit `dnfCubeCircuit a` has gate size at most $2|\alpha|$. -/
lemma size_dnfCubeCircuit_le {α : Type*} [Fintype α] (a : α → Bool) :
    (dnfCubeCircuit a).size ≤ 2 * Fintype.card α := by
  rw [dnfCubeCircuit_def]
  refine (size_foldr_dnfLitCircuit_le a Finset.univ.toList).trans ?_
  rw [Finset.length_toList, Finset.card_univ]

private lemma eval_foldr_dnfCubeCircuit {α : Type*} [Fintype α] (v : α → Bool) :
    ∀ as : List (α → Bool),
      (as.foldr (fun a acc ↦ (dnfCubeCircuit a).sup acc) (Circuit.const false)).eval v = true ↔
        ∃ a ∈ as, v = a
  | [] => by simp
  | a :: as => by
    simp only [List.foldr_cons, Circuit.eval_sup, Bool.sup_eq_bor, Bool.or_eq_true,
      eval_dnfCubeCircuit_eq_true_iff, eval_foldr_dnfCubeCircuit v as, List.mem_cons,
      exists_eq_or_imp]

private lemma size_foldr_dnfCubeCircuit_le {α : Type*} [Fintype α] :
    ∀ as : List (α → Bool),
      (as.foldr (fun a acc ↦ (dnfCubeCircuit a).sup acc) (Circuit.const false)).size ≤
        as.length * (2 * Fintype.card α + 1)
  | [] => by simp
  | a :: as => by
    simp only [List.foldr_cons, Circuit.size_sup, List.length_cons]
    have h₁ := size_dnfCubeCircuit_le a
    have h₂ := size_foldr_dnfCubeCircuit_le as
    calc (dnfCubeCircuit a).size +
          (as.foldr (fun b acc ↦ (dnfCubeCircuit b).sup acc) (Circuit.const false)).size + 1
      _ ≤ 2 * Fintype.card α + as.length * (2 * Fintype.card α + 1) + 1 := by omega
      _ = (as.length + 1) * (2 * Fintype.card α + 1) := by ring

/-- Canonical truth-table DNF circuit $C_{\mathrm{DNF}}(f)$ over a finite input alphabet $\alpha$,
formed by folding binary disjunction across indicator cubes `dnfCubeCircuit a` for all satisfying
assignments $a : \alpha \to \mathrm{Bool}$ with $f(a) = \mathrm{true}$. -/
noncomputable def dnfCircuit {α : Type*} [Fintype α] (f : (α → Bool) → Bool) : Circuit α :=
  let _ : DecidableEq α := Classical.decEq α
  ((Finset.univ.filter fun a : α → Bool ↦ f a = true).toList).foldr
    (fun a acc ↦ (dnfCubeCircuit a).sup acc) (Circuit.const false)

/-- At every input valuation $v : \alpha \to \mathrm{Bool}$, `dnfCircuit f` evaluates to `f v`. -/
@[simp, grind =]
theorem eval_dnfCircuit {α : Type*} [Fintype α] (f : (α → Bool) → Bool) (v : α → Bool) :
    (dnfCircuit f).eval v = f v := by
  dsimp only [dnfCircuit]
  let _ : DecidableEq α := Classical.decEq α
  rw [Bool.eq_iff_iff, eval_foldr_dnfCubeCircuit]
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha, hva⟩ ↦ hva ▸ ha, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- The canonical truth-table DNF circuit `dnfCircuit f` computes $f$. -/
theorem computes_dnfCircuit {α : Type*} [Fintype α] (f : (α → Bool) → Bool) :
    (dnfCircuit f).Computes f :=
  Circuit.computes_iff.mpr (eval_dnfCircuit f)

/-- Gate count bound for truth-table DNF synthesis:
$\mathrm{size}(C_{\mathrm{DNF}}(f)) \le
|\{a : \alpha \to \mathrm{Bool} \mid f(a) = \mathrm{true}\}| \cdot (2|\alpha| + 1)$. -/
theorem size_dnfCircuit_le {α : Type*} [Fintype α] (f : (α → Bool) → Bool) :
    (dnfCircuit f).size ≤ Nat.card {a : α → Bool // f a = true} * (2 * Fintype.card α + 1) := by
  dsimp only [dnfCircuit]
  let _ : DecidableEq α := Classical.decEq α
  have hcard :
      ((Finset.univ.filter fun a : α → Bool ↦ f a = true).toList).length =
        Nat.card {a : α → Bool // f a = true} := by
    rw [Finset.length_toList, ← Fintype.card_subtype (p := fun a : α → Bool ↦ f a = true),
      ← Nat.card_eq_fintype_card]
  exact (size_foldr_dnfCubeCircuit_le _).trans_eq
    (congrArg (· * (2 * Fintype.card α + 1)) hcard)

/-- `Finset.filter` formulation of `size_dnfCircuit_le` when `α` carries `DecidableEq`. -/
lemma size_dnfCircuit_le_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) :
    (dnfCircuit f).size ≤
      (Finset.univ.filter fun a : α → Bool ↦ f a = true).card * (2 * Fintype.card α + 1) := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using size_dnfCircuit_le f

/-- Every Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ over a finite input
alphabet $\alpha$ has circuit size at most
$|\{a : \alpha \to \mathrm{Bool} \mid f(a) = \mathrm{true}\}| \cdot (2|\alpha| + 1)$. -/
lemma hasCircuitSize_dnfCircuit {α : Type*} [Fintype α] (f : (α → Bool) → Bool) :
    HasCircuitSize f (Nat.card {a : α → Bool // f a = true} * (2 * Fintype.card α + 1)) :=
  hasCircuitSize_iff.mpr ⟨dnfCircuit f, size_dnfCircuit_le f, computes_dnfCircuit f⟩

/-- Every Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ over a finite input
alphabet $\alpha$ is computable by a straight-line De Morgan circuit of finite gate size. -/
theorem exists_hasCircuitSize {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    ∃ s, HasCircuitSize f s := by
  cases nonempty_fintype α
  exact ⟨_, hasCircuitSize_dnfCircuit f⟩

end DNFSynthesis

/-! ### Minimum Circuit Complexity and Algebraic Closure Bounds -/

section MinCircuitSize

/-- Minimum De Morgan circuit gate complexity $\mathrm{size}_{\min}(f) \in \mathbb{N}$ of a
Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ over a finite input alphabet
$\alpha$, defined by well-ordering on $\mathbb{N}$ as the least $s \in \mathbb{N}$ satisfying
`HasCircuitSize f s`. -/
noncomputable def minCircuitSize {α : Type*} [Finite α] (f : (α → Bool) → Bool) : ℕ :=
  let _ := Classical.decPred (HasCircuitSize f)
  Nat.find (exists_hasCircuitSize f)

/-- Definitional unfolding of `minCircuitSize` via `Nat.find`. -/
lemma minCircuitSize_def {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    minCircuitSize f =
      @Nat.find _ (Classical.decPred (HasCircuitSize f)) (exists_hasCircuitSize f) := rfl

/-- Every Boolean function $f$ over a finite input alphabet $\alpha$ is realizable within its
minimum circuit complexity `minCircuitSize f`. -/
theorem hasCircuitSize_minCircuitSize {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    HasCircuitSize f (minCircuitSize f) := by
  rw [minCircuitSize_def]
  exact @Nat.find_spec _ (Classical.decPred (HasCircuitSize f)) (exists_hasCircuitSize f)

/-- Every Boolean function $f$ over a finite input alphabet $\alpha$ is computed by some circuit of
exact gate size `minCircuitSize f`. -/
lemma exists_size_eq_minCircuitSize {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    ∃ C : Circuit α, C.size = minCircuitSize f ∧ C.Computes f :=
  hasCircuitSize_iff_exists_size_eq.mp (hasCircuitSize_minCircuitSize f)

/-- Minimality of `minCircuitSize`: any valid circuit size bound $s$ for $f$ satisfies
$\mathrm{size}_{\min}(f) \le s$. -/
theorem minCircuitSize_le_of_hasCircuitSize {α : Type*} [Finite α] {f : (α → Bool) → Bool}
    {s : ℕ} (h : HasCircuitSize f s) : minCircuitSize f ≤ s := by
  rw [minCircuitSize_def]
  exact @Nat.find_min' _ (Classical.decPred (HasCircuitSize f)) (exists_hasCircuitSize f) s h

/-- If circuit $C$ computes $f$, then $\mathrm{size}_{\min}(f) \le C.\mathrm{size}$. -/
lemma minCircuitSize_le_size_of_computes {α : Type*} [Finite α] {C : Circuit α}
    {f : (α → Bool) → Bool} (h : C.Computes f) : minCircuitSize f ≤ C.size :=
  minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨C, le_rfl, h⟩)

/-- Upper-set characterization of `HasCircuitSize` via `minCircuitSize`:
`HasCircuitSize f s` holds if and only if `minCircuitSize f ≤ s`. -/
@[grind =]
theorem hasCircuitSize_iff_minCircuitSize_le {α : Type*} [Finite α] {f : (α → Bool) → Bool}
    {s : ℕ} : HasCircuitSize f s ↔ minCircuitSize f ≤ s :=
  ⟨minCircuitSize_le_of_hasCircuitSize, (hasCircuitSize_minCircuitSize f).mono⟩

/-- Strict lower-bound characterization of `minCircuitSize`: $s < \mathrm{size}_{\min}(f)$ holds if
and only if $f$ admits no De Morgan circuit of gate size at most $s$. -/
@[grind =]
theorem lt_minCircuitSize_iff_not_hasCircuitSize {α : Type*} [Finite α] {f : (α → Bool) → Bool}
    {s : ℕ} : s < minCircuitSize f ↔ ¬ HasCircuitSize f s := by
  rw [hasCircuitSize_iff_minCircuitSize_le, not_le]

/-- Congruence of `minCircuitSize` under pointwise equality of Boolean functions. -/
lemma minCircuitSize_congr {α : Type*} [Finite α] {f g : (α → Bool) → Bool}
    (h : ∀ v, f v = g v) : minCircuitSize f = minCircuitSize g := by
  rw [funext h]

/-- Invariance of `minCircuitSize` under bijective relabeling of input coordinates `e : α ≃ β`. -/
lemma minCircuitSize_comp_equiv {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    (f : (β → Bool) → Bool) :
    minCircuitSize (fun v : α → Bool ↦ f (v ∘ e.symm)) = minCircuitSize f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hsize, hcomp⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize f)
    refine minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨C.mapInput e.symm, ?_, ?_⟩)
    · rw [Circuit.size_mapInput]; exact hsize
    · exact Circuit.computes_iff.mpr fun v ↦ by
        rw [Circuit.eval_mapInput, Circuit.computes_iff.mp hcomp (v ∘ e.symm)]
  · obtain ⟨C, hsize, hcomp⟩ :=
      hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize (fun v : α → Bool ↦ f (v ∘ e.symm)))
    refine minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨C.mapInput e, ?_, ?_⟩)
    · rw [Circuit.size_mapInput]; exact hsize
    · exact Circuit.computes_iff.mpr fun v ↦ by
        rw [Circuit.eval_mapInput, Circuit.computes_iff.mp hcomp (v ∘ e)]
        congr 1; ext x; simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Every constant Boolean function `fun _ ↦ b` has minimum circuit complexity $0$. -/
@[simp]
theorem minCircuitSize_const {α : Type*} [Finite α] (b : Bool) :
    minCircuitSize (fun _ : α → Bool ↦ b) = 0 := by
  refine Nat.eq_zero_of_le_zero (minCircuitSize_le_of_hasCircuitSize ?_)
  exact hasCircuitSize_iff.mpr ⟨Circuit.const b, (Circuit.size_const b).le,
    Circuit.computes_iff.mpr (Circuit.eval_const_bool b)⟩

/-- Every coordinate projection `fun v ↦ v i` has minimum circuit complexity $0$. -/
@[simp]
theorem minCircuitSize_var {α : Type*} [Finite α] (i : α) :
    minCircuitSize (fun v : α → Bool ↦ v i) = 0 := by
  refine Nat.eq_zero_of_le_zero (minCircuitSize_le_of_hasCircuitSize ?_)
  exact hasCircuitSize_iff.mpr ⟨Circuit.var i, (Circuit.size_var i).le,
    Circuit.computes_iff.mpr (Circuit.eval_var i)⟩

/-- Subadditivity of minimum circuit complexity under Boolean algebra complement $f^c$:
$\mathrm{size}_{\min}(f^c) \le \mathrm{size}_{\min}(f) + 1$. -/
theorem minCircuitSize_compl_le {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    minCircuitSize fᶜ ≤ minCircuitSize f + 1 := by
  obtain ⟨C, hsize, hcomp⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize f)
  refine minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨C.compl, ?_, ?_⟩)
  · rw [Circuit.size_compl]; exact Nat.add_le_add_right hsize 1
  · exact Circuit.computes_iff.mpr fun v ↦ by
      rw [Circuit.eval_compl, Circuit.computes_iff.mp hcomp v, Pi.compl_apply]

/-- Subadditivity of minimum circuit complexity under pointwise Boolean negation:
$\mathrm{size}_{\min}(v \mapsto \neg f(v)) \le \mathrm{size}_{\min}(f) + 1$. -/
theorem minCircuitSize_not_le {α : Type*} [Finite α] (f : (α → Bool) → Bool) :
    minCircuitSize (fun v ↦ !(f v)) ≤ minCircuitSize f + 1 := by
  have h : (fun v ↦ !(f v)) = fᶜ := by
    ext v; simp only [Pi.compl_apply, Bool.compl_eq_bnot]
  rw [h]
  exact minCircuitSize_compl_le f

/-- Subadditivity of minimum circuit complexity under Boolean meet $f \sqcap g$:
$\mathrm{size}_{\min}(f \sqcap g) \le \mathrm{size}_{\min}(f) + \mathrm{size}_{\min}(g) + 1$. -/
theorem minCircuitSize_inf_le {α : Type*} [Finite α] (f g : (α → Bool) → Bool) :
    minCircuitSize (f ⊓ g) ≤ minCircuitSize f + minCircuitSize g + 1 := by
  obtain ⟨Cf, hsf, hcf⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize f)
  obtain ⟨Cg, hsg, hcg⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize g)
  refine minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨Cf.inf Cg, ?_, ?_⟩)
  · rw [Circuit.size_inf]; omega
  · exact Circuit.computes_iff.mpr fun v ↦ by
      rw [Circuit.eval_inf, Circuit.computes_iff.mp hcf v, Circuit.computes_iff.mp hcg v,
        Pi.inf_apply]

/-- Subadditivity of minimum circuit complexity under pointwise Boolean conjunction:
$\mathrm{size}_{\min}(v \mapsto f(v) \mathbin{\&\&} g(v)) \le
\mathrm{size}_{\min}(f) + \mathrm{size}_{\min}(g) + 1$. -/
theorem minCircuitSize_and_le {α : Type*} [Finite α] (f g : (α → Bool) → Bool) :
    minCircuitSize (fun v ↦ f v && g v) ≤ minCircuitSize f + minCircuitSize g + 1 := by
  have h : (fun v ↦ f v && g v) = f ⊓ g := by
    ext v; simp only [Pi.inf_apply, Bool.inf_eq_band]
  rw [h]
  exact minCircuitSize_inf_le f g

/-- Subadditivity of minimum circuit complexity under Boolean join $f \sqcup g$:
$\mathrm{size}_{\min}(f \sqcup g) \le \mathrm{size}_{\min}(f) + \mathrm{size}_{\min}(g) + 1$. -/
theorem minCircuitSize_sup_le {α : Type*} [Finite α] (f g : (α → Bool) → Bool) :
    minCircuitSize (f ⊔ g) ≤ minCircuitSize f + minCircuitSize g + 1 := by
  obtain ⟨Cf, hsf, hcf⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize f)
  obtain ⟨Cg, hsg, hcg⟩ := hasCircuitSize_iff.mp (hasCircuitSize_minCircuitSize g)
  refine minCircuitSize_le_of_hasCircuitSize (hasCircuitSize_iff.mpr ⟨Cf.sup Cg, ?_, ?_⟩)
  · rw [Circuit.size_sup]; omega
  · exact Circuit.computes_iff.mpr fun v ↦ by
      rw [Circuit.eval_sup, Circuit.computes_iff.mp hcf v, Circuit.computes_iff.mp hcg v,
        Pi.sup_apply]

/-- Subadditivity of minimum circuit complexity under pointwise Boolean disjunction:
$\mathrm{size}_{\min}(v \mapsto f(v) \mathbin{\||} g(v)) \le
\mathrm{size}_{\min}(f) + \mathrm{size}_{\min}(g) + 1$. -/
theorem minCircuitSize_or_le {α : Type*} [Finite α] (f g : (α → Bool) → Bool) :
    minCircuitSize (fun v ↦ f v || g v) ≤ minCircuitSize f + minCircuitSize g + 1 := by
  have h : (fun v ↦ f v || g v) = f ⊔ g := by
    ext v; simp only [Pi.sup_apply, Bool.sup_eq_bor]
  rw [h]
  exact minCircuitSize_sup_le f g

/-- Two-variable Boolean parity `fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)` has strictly positive
minimum circuit complexity. -/
theorem minCircuitSize_xor_pos :
    0 < minCircuitSize (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) :=
  lt_minCircuitSize_iff_not_hasCircuitSize.mpr not_hasCircuitSize_xor_zero

/-- Two-variable Boolean parity `fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)` has minimum circuit
complexity at most $4$. -/
theorem minCircuitSize_xor_le_four :
    minCircuitSize (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) ≤ 4 :=
  minCircuitSize_le_size_of_computes computes_xorCircuit |>.trans size_xorCircuit.le

/-- Non-vacuity witness on `Fin 2 → Bool` exhibiting both positive bounded circuit complexity
($0 < \mathrm{size}_{\min}(f) \le 4$) and zero circuit complexity
($\mathrm{size}_{\min}(g) = 0$). -/
lemma exists_minCircuitSize_pos_and_eq_zero :
    ∃ f g : (Fin 2 → Bool) → Bool,
      0 < minCircuitSize f ∧ minCircuitSize f ≤ 4 ∧ minCircuitSize g = 0 :=
  ⟨fun v ↦ bne (v 0) (v 1), fun _ ↦ false,
    minCircuitSize_xor_pos, minCircuitSize_xor_le_four, minCircuitSize_const false⟩

end MinCircuitSize

/-! ### Shannon's Counting Theorem and Quantitative $2^n / (4n)$ Lower Bound -/

section ShannonLowerBound

/-- The number of Boolean functions $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ of circuit
size at most $s$ is bounded above by the number of circuits over $\alpha$ of exact gate size $s$. -/
lemma card_hasCircuitSize_le_card_fixedSizeCircuit {α : Type*} [Fintype α] (s : ℕ) :
    Nat.card {f : (α → Bool) → Bool // HasCircuitSize f s} ≤
      Fintype.card {C : Circuit α // C.size = s} := by
  have hex : ∀ f : {f : (α → Bool) → Bool // HasCircuitSize f s},
      ∃ C : {C : Circuit α // C.size = s}, C.val.Computes f.val := by
    intro f
    obtain ⟨C, hs, hcomp⟩ := hasCircuitSize_iff_exists_size_eq.mp f.property
    exact ⟨⟨C, hs⟩, hcomp⟩
  choose w hw using hex
  have hinj : Function.Injective w := by
    intro f g hfg
    apply Subtype.ext
    ext v
    have hf := Circuit.computes_iff.mp (hw f) v
    have hg := Circuit.computes_iff.mp (hw g) v
    rw [← hf, ← hg, hfg]
  exact (Nat.card_le_card_of_injective w hinj).trans_eq Nat.card_eq_fintype_card

/-- **Shannon's Counting Upper Bound on Size-$s$ Computable Functions:** over a finite input
alphabet $\alpha$, at most $3^s (|\alpha| + s + 2)^{2s + 1}$ Boolean functions
$f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ satisfy `HasCircuitSize f s`. -/
theorem card_hasCircuitSize_le {α : Type*} [Fintype α] (s : ℕ) :
    Nat.card {f : (α → Bool) → Bool // HasCircuitSize f s} ≤
      3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1) :=
  (card_hasCircuitSize_le_card_fixedSizeCircuit s).trans (card_fixedSizeCircuit_le s)

/-- Exact doubly exponential cardinality $2^{2^{|\alpha|}}$ of the space of Boolean functions
$(\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ over a finite input alphabet $\alpha$. -/
lemma natCard_boolFun {α : Type*} [Fintype α] :
    Nat.card ((α → Bool) → Bool) = 2 ^ (2 ^ Fintype.card α) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]

/-- Exact complementary partition count: the number of Boolean functions with
$s < \mathrm{size}_{\min}(f)$ plus the number with `HasCircuitSize f s` equals
$2^{2^{|\alpha|}}$. -/
lemma card_lt_minCircuitSize_add_card_hasCircuitSize {α : Type*} [Fintype α] (s : ℕ) :
    Nat.card {f : (α → Bool) → Bool // s < minCircuitSize f} +
      Nat.card {f : (α → Bool) → Bool // HasCircuitSize f s} =
        2 ^ (2 ^ Fintype.card α) := by
  classical
  have heq : Nat.card {f : (α → Bool) → Bool // s < minCircuitSize f} =
      Nat.card {f : (α → Bool) → Bool // ¬ HasCircuitSize f s} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ lt_minCircuitSize_iff_not_hasCircuitSize)
  rw [heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← natCard_boolFun (α := α),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  exact Nat.sub_add_cancel (Fintype.card_subtype_le _)

/-- **Complementary Shannon Counting Bound:** for every finite input alphabet $\alpha$ and size
threshold $s \in \mathbb{N}$, $2^{2^{|\alpha|}} \le
|\{f \mid s < \mathrm{size}_{\min}(f)\}| + 3^s (|\alpha| + s + 2)^{2s + 1}$. -/
theorem two_pow_two_pow_le_card_lt_minCircuitSize_add {α : Type*} [Fintype α] (s : ℕ) :
    2 ^ (2 ^ Fintype.card α) ≤
      Nat.card {f : (α → Bool) → Bool // s < minCircuitSize f} +
        3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1) := by
  rw [← card_lt_minCircuitSize_add_card_hasCircuitSize (α := α) s]
  exact Nat.add_le_add_left (card_hasCircuitSize_le s) _

/-- **Shannon Existence Criterion:** whenever $3^s (|\alpha| + s + 2)^{2s + 1} < 2^{2^{|\alpha|}}$,
there exists a Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ with minimum
circuit complexity strictly greater than $s$. -/
theorem exists_lt_minCircuitSize_of_lt {α : Type*} [Fintype α] {s : ℕ}
    (h : 3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1) < 2 ^ (2 ^ Fintype.card α)) :
    ∃ f : (α → Bool) → Bool, s < minCircuitSize f := by
  have hsum := two_pow_two_pow_le_card_lt_minCircuitSize_add (α := α) s
  have hpos : 0 < Nat.card {f : (α → Bool) → Bool // s < minCircuitSize f} := by omega
  obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨f, hf⟩

/-- **Shannon Majority Hardness Criterion:** whenever
$2 \cdot 3^s (|\alpha| + s + 2)^{2s + 1} \le 2^{2^{|\alpha|}}$, at least half of all Boolean
functions $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ satisfy
$s < \mathrm{size}_{\min}(f)$. -/
theorem half_card_le_card_lt_minCircuitSize_of_le {α : Type*} [Fintype α] {s : ℕ}
    (h : 2 * (3 ^ s * (Fintype.card α + s + 2) ^ (2 * s + 1)) ≤ 2 ^ (2 ^ Fintype.card α)) :
    2 ^ (2 ^ Fintype.card α) ≤
      2 * Nat.card {f : (α → Bool) → Bool // s < minCircuitSize f} := by
  have hsum := two_pow_two_pow_le_card_lt_minCircuitSize_add (α := α) s
  omega

private lemma add_two_le_seven_mul_two_pow_sub_three {n : ℕ} (hn : 5 ≤ n) :
    n + 2 ≤ 7 * 2 ^ (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsub : 5 + k - 3 = k + 2 := by omega
  rw [hsub]
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
    calc 5 + (k + 1) + 2 = (5 + k + 2) + 1 := by omega
      _ ≤ 7 * 2 ^ (k + 2) + 7 * 2 ^ (k + 2) := by omega
      _ = 7 * 2 ^ (k + 3) := by ring

private lemma four_mul_add_four_le_two_pow {n : ℕ} (hn : 5 ≤ n) :
    4 * n + 4 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 32 ≤ 2 ^ (5 + k) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_add_right 5 k)
    calc 4 * (5 + (k + 1)) + 4 = (4 * (5 + k) + 4) + 4 := by omega
      _ ≤ 2 ^ (5 + k) + 2 ^ (5 + k) := by omega
      _ = 2 ^ (5 + (k + 1)) := by
        rw [show 5 + (k + 1) = (5 + k) + 1 by omega, pow_succ]
        ring

private lemma add_quarter_div_add_two_le_two_pow {n : ℕ} (hn : 5 ≤ n) :
    n + 2 ^ n / (4 * n) + 2 ≤ 2 ^ n := by
  set s := 2 ^ n / (4 * n)
  have hdiv : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (4 * n)
  have h8s : 8 * s ≤ 4 * n * s := Nat.mul_le_mul_right s (by omega)
  have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have hs : s ≤ 2 ^ (n - 3) := by omega
  have hn2 := add_two_le_seven_mul_two_pow_sub_three hn
  omega

private lemma shannon_exp_le_two_pow {n : ℕ} (hn : 5 ≤ n) :
    (2 * n + 2) * (2 ^ n / (4 * n)) + n + 1 ≤ 2 ^ n := by
  set s := 2 ^ n / (4 * n)
  have hdiv : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (4 * n)
  have hlin : (2 * n + 2) * s ≤ 3 * n * s := Nat.mul_le_mul_right s (by omega)
  have h4n := four_mul_add_four_le_two_pow hn
  have h4 : 4 * ((2 * n + 2) * s + n + 1) ≤ 4 * 2 ^ n := by
    calc 4 * ((2 * n + 2) * s + n + 1)
      _ ≤ 4 * (3 * n * s + n + 1) := by omega
      _ = 3 * (4 * n * s) + (4 * n + 4) := by ring
      _ ≤ 3 * 2 ^ n + 2 ^ n := by omega
      _ = 4 * 2 ^ n := by ring
  omega

/-- **Quantitative $2^n / (4n)$ Shannon Counting Inequality:** for every integer $n \ge 2$, setting
$s := \lfloor 2^n / (4n) \rfloor$ satisfies
$2 \cdot 3^s (n + s + 2)^{2s + 1} \le 2^{2^n}$. -/
theorem shannon_count_bound_quarter_div {n : ℕ} (hn : 2 ≤ n) :
    2 * (3 ^ (2 ^ n / (4 * n)) * (n + 2 ^ n / (4 * n) + 2) ^ (2 * (2 ^ n / (4 * n)) + 1)) ≤
      2 ^ (2 ^ n) := by
  by_cases hn5 : n < 5
  · interval_cases n
    · norm_num
    · norm_num
    · norm_num
  · push Not at hn5
    set s := 2 ^ n / (4 * n)
    have hbase : n + s + 2 ≤ 2 ^ n := add_quarter_div_add_two_le_two_pow hn5
    have h3 : 3 ^ s ≤ 2 ^ (2 * s) := by
      calc 3 ^ s ≤ (2 ^ 2) ^ s := Nat.pow_le_pow_left (by decide) s
        _ = 2 ^ (2 * s) := (pow_mul 2 2 s).symm
    have hw : (n + s + 2) ^ (2 * s + 1) ≤ 2 ^ (n * (2 * s + 1)) := by
      calc (n + s + 2) ^ (2 * s + 1) ≤ (2 ^ n) ^ (2 * s + 1) :=
            Nat.pow_le_pow_left hbase (2 * s + 1)
        _ = 2 ^ (n * (2 * s + 1)) := (pow_mul 2 n (2 * s + 1)).symm
    calc 2 * (3 ^ s * (n + s + 2) ^ (2 * s + 1))
      _ ≤ 2 * (2 ^ (2 * s) * 2 ^ (n * (2 * s + 1))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul h3 hw)
      _ = 2 ^ ((2 * n + 2) * s + n + 1) := by
          rw [← pow_add, show 2 * (2 ^ (2 * s + n * (2 * s + 1))) =
            2 ^ 1 * 2 ^ (2 * s + n * (2 * s + 1)) by ring, ← pow_add]
          congr 1; ring
      _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) (shannon_exp_le_two_pow hn5)

/-- Equivalence between the floor-division lower bound $\lfloor 2^n / (4n) \rfloor <
\mathrm{size}_{\min}(f)$ and the division-free inequality $2^n < 4n \cdot \mathrm{size}_{\min}(f)$
for any $n > 0$. -/
lemma quarter_div_lt_minCircuitSize_iff {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    2 ^ n / (4 * n) < minCircuitSize f ↔ 2 ^ n < 4 * n * minCircuitSize f := by
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 * n), mul_comm]

/-- **Shannon's Exponential Circuit Lower Bound (Floor-Division Form):** for every $n \ge 2$, at
least half of all $n$-variable Boolean functions $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ require De Morgan circuit size strictly greater than $\lfloor 2^n / (4n) \rfloor$. -/
theorem half_bool_functions_hard {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ n) ≤
      2 * Nat.card {f : (Fin n → Bool) → Bool // 2 ^ n / (4 * n) < minCircuitSize f} := by
  have h := half_card_le_card_lt_minCircuitSize_of_le (α := Fin n) (s := 2 ^ n / (4 * n))
    (by simpa only [Fintype.card_fin] using shannon_count_bound_quarter_div hn)
  simpa only [Fintype.card_fin] using h

/-- **Shannon's Exponential Circuit Lower Bound (Division-Free Form):** for every $n \ge 2$, at
least half of all $n$-variable Boolean functions $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$ satisfy $2^n < 4n \cdot \mathrm{size}_{\min}(f)$. -/
theorem half_bool_functions_mul_hard {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ n) ≤
      2 * Nat.card {f : (Fin n → Bool) → Bool // 2 ^ n < 4 * n * minCircuitSize f} := by
  have heq : Nat.card {f : (Fin n → Bool) → Bool // 2 ^ n / (4 * n) < minCircuitSize f} =
      Nat.card {f : (Fin n → Bool) → Bool // 2 ^ n < 4 * n * minCircuitSize f} :=
    Nat.card_congr
      (Equiv.subtypeEquivRight (quarter_div_lt_minCircuitSize_iff (by omega : 0 < n)))
  rw [← heq]
  exact half_bool_functions_hard hn

/-- **Existence of Exponentially Hard Boolean Functions:** for every $n \ge 2$, there exists an
$n$-variable Boolean function $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathrm{Bool}$
satisfying both $\lfloor 2^n / (4n) \rfloor < \mathrm{size}_{\min}(f)$ and
$2^n < 4n \cdot \mathrm{size}_{\min}(f)$. -/
theorem exists_hard_bool_function {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      2 ^ n / (4 * n) < minCircuitSize f ∧ 2 ^ n < 4 * n * minCircuitSize f := by
  have hhalf := half_bool_functions_hard hn
  have htwo : 0 < 2 ^ (2 ^ n) := by positivity
  have hpos : 0 < Nat.card {f : (Fin n → Bool) → Bool // 2 ^ n / (4 * n) < minCircuitSize f} := by
    omega
  obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨f, hf, (quarter_div_lt_minCircuitSize_iff (by omega) f).mp hf⟩

end ShannonLowerBound

end BooleanCircuit
