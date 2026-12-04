module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Sequences

import Mathlib.Tactic.Ring

/-!
# Fréchet $\Lim$-Spaces, Orbits, and Subsequential Limits

This module develops Fréchet limit spaces (`PaperLib.LimitSpace.LimSpace`) over arbitrary carriers
`X : Type u`, sequence operations (constant sequences `PaperLib.LimitSpace.constSeq`, periodic
sequences `PaperLib.LimitSpace.periodicSeq`, alternating sequences `PaperLib.LimitSpace.altSeq`,
Picard orbits `PaperLib.LimitSpace.orbitSeq` and `PaperLib.LimitSpace.orbitSet`),
$\mathfrak{A}$-Fréchet uniqueness (`PaperLib.LimitSpace.LimSpace.IsFrechet`), weak orbital
continuity (`PaperLib.LimitSpace.LimSpace.IsWeaklyOrbitalContinuous`), and the canonical
subsequential-limit realization on topological and metric spaces
(`PaperLib.LimitSpace.LimSpace.ofTopologicalSpace`).

## Main definitions

- `PaperLib.LimitSpace.constSeq`, `PaperLib.LimitSpace.periodicSeq`, `PaperLib.LimitSpace.altSeq`:
  constant, periodic, and alternating sequence constructors.
- `PaperLib.LimitSpace.orbitSeq`, `PaperLib.LimitSpace.orbitSeqFrom`,
  `PaperLib.LimitSpace.orbitSet`, `PaperLib.LimitSpace.orbitSetFrom`,
  `PaperLib.LimitSpace.orbitsSeq`: forward Picard orbit sequences and orbit sets.
- `PaperLib.LimitSpace.LimSpace`, `PaperLib.LimitSpace.LimSpace.convergent`,
  `PaperLib.LimitSpace.LimSpace.IsFrechet`, `PaperLib.LimitSpace.LimSpace.ConvergesTo`,
  `PaperLib.LimitSpace.LimSpace.IsWeaklyOrbitalContinuous`: axiomatic $\Lim$-spaces with
  shift-invariant limit sets, singleton-limit convergence, and orbit commutativity.
- `PaperLib.LimitSpace.LimSpace.ofTopologicalSpace`, `PaperLib.LimitSpace.LimSpace.ofTendsto`:
  canonical $\Lim$-spaces of cluster limits and ordinary limits on a topological space.

## Main results

- `PaperLib.LimitSpace.orbitSeqFrom_periodic_of_iterate_eq`: periodicity of shifted Picard orbits
  with repeated iterates.
- `PaperLib.LimitSpace.LimSpace.mem_ofTopologicalSpace_lim_iff_exists_strictMono`: subsequential
  limit characterization on first-countable spaces.
- `PaperLib.LimitSpace.LimSpace.isFrechet_ofTopologicalSpace_tendsto`,
  `PaperLib.LimitSpace.LimSpace.isFrechet_ofTendsto`: Fréchet limit uniqueness on Hausdorff spaces.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, Dordrecht, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, Berlin, 1989, doi:10.1007/978-3-642-61703-4.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.LimitSpace

/-! ### Sequence Operations and Picard Orbits -/

section SequenceOps

variable {X : Type*}

/-- The constant sequence $\{x, x, x, \ldots\} : \mathbb{N} \to X$. -/
def constSeq (x : X) : ℕ → X :=
  Function.const ℕ x

/-- Definitional unfolding of `PaperLib.LimitSpace.constSeq`. -/
lemma constSeq_def (x : X) : constSeq x = Function.const ℕ x := by
  rfl

@[simp, grind =]
lemma constSeq_apply (x : X) (n : ℕ) : constSeq x n = x := by
  rfl

/-- The periodic sequence $\langle z_0, \ldots, z_n \rangle : \mathbb{N} \to X$ obtained by
cyclically repeating a nonempty finite tuple $z : \mathrm{Fin}(n + 1) \to X$. -/
def periodicSeq {n : ℕ} (z : Fin (n + 1) → X) : ℕ → X :=
  fun k ↦ z ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩

/-- Definitional unfolding of `PaperLib.LimitSpace.periodicSeq`. -/
lemma periodicSeq_def {n : ℕ} (z : Fin (n + 1) → X) :
    periodicSeq z = fun k ↦ z ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ := by
  rfl

@[simp]
lemma periodicSeq_apply {n : ℕ} (z : Fin (n + 1) → X) (k : ℕ) :
    periodicSeq z k = z ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ := by
  rfl

/-- Evaluation of `PaperLib.LimitSpace.periodicSeq` within the initial period. -/
lemma periodicSeq_apply_lt {n : ℕ} (z : Fin (n + 1) → X) {k : ℕ} (hk : k < n + 1) :
    periodicSeq z k = z ⟨k, hk⟩ := by
  simp [Nat.mod_eq_of_lt hk]

/-- Evaluation of `PaperLib.LimitSpace.periodicSeq` at index $0$. -/
lemma periodicSeq_zero {n : ℕ} (z : Fin (n + 1) → X) :
    periodicSeq z 0 = z 0 := by
  rfl

/-- Evaluation of `PaperLib.LimitSpace.periodicSeq` at the final index of a period. -/
lemma periodicSeq_last {n : ℕ} (z : Fin (n + 1) → X) :
    periodicSeq z n = z ⟨n, Nat.lt_succ_self n⟩ :=
  periodicSeq_apply_lt z (Nat.lt_succ_self n)

/-- Periodicity of `PaperLib.LimitSpace.periodicSeq` under adding a full period. -/
lemma periodicSeq_add_period {n : ℕ} (z : Fin (n + 1) → X) (k : ℕ) :
    periodicSeq z (k + (n + 1)) = periodicSeq z k := by
  simp [Nat.add_mod_right]

@[simp]
lemma periodicSeq_const (x : X) :
    periodicSeq (fun _ : Fin 1 ↦ x) = constSeq x := by
  rfl

/-- The alternating sequence $\{x_0, y_0, x_1, y_1, \ldots\}$ interleaving
$x, y : \mathbb{N} \to X$. -/
def altSeq (x y : ℕ → X) : ℕ → X :=
  fun k ↦ if k % 2 = 0 then x (k / 2) else y (k / 2)

/-- Definitional unfolding of `PaperLib.LimitSpace.altSeq`. -/
lemma altSeq_def (x y : ℕ → X) :
    altSeq x y = fun k ↦ if k % 2 = 0 then x (k / 2) else y (k / 2) := by
  rfl

@[simp, grind =]
lemma altSeq_two_mul (x y : ℕ → X) (k : ℕ) :
    altSeq x y (2 * k) = x k := by
  simp [altSeq]

@[simp, grind =]
lemma altSeq_two_mul_add_one (x y : ℕ → X) (k : ℕ) :
    altSeq x y (2 * k + 1) = y k := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [altSeq, hmod, hdiv]

/-- Alternating two constant sequences yields the two-element periodic sequence
$\langle x, y \rangle$. -/
lemma altSeq_constSeq (x y : X) :
    altSeq (constSeq x) (constSeq y) = periodicSeq ![x, y] := by
  ext k
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with h0 | h1
  · simp [altSeq, h0]
  · simp [altSeq, h1]

/-- Shifting $\langle a \rangle \alt y$ by one index yields $y \alt \langle a \rangle$. -/
lemma altSeq_shift_const (a : X) (y : ℕ → X) :
    (fun k ↦ altSeq (constSeq a) y (k + 1)) = altSeq y (constSeq a) := by
  ext k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp
  · have h : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h, altSeq_two_mul, altSeq_two_mul_add_one, constSeq_apply, constSeq_apply]

/-- Shifting $\langle a \rangle \alt y$ by two indices yields
$\langle a \rangle \alt \{y_{k+1}\}$. -/
lemma altSeq_shift_two_const (a : X) (y : ℕ → X) :
    (fun k ↦ altSeq (constSeq a) y (k + 2)) = altSeq (constSeq a) (fun k ↦ y (k + 1)) := by
  ext k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h, altSeq_two_mul, altSeq_two_mul, constSeq_apply, constSeq_apply]
  · have h : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    rw [h, altSeq_two_mul_add_one, altSeq_two_mul_add_one]

/-- The Picard orbit sequence $\{f^n(x_0)\}_{n \in \mathbb{N}}$ of $f : X \to X$ starting at
$x_0$. -/
def orbitSeq (f : X → X) (x₀ : X) : ℕ → X :=
  fun n ↦ f^[n] x₀

/-- Definitional unfolding of `PaperLib.LimitSpace.orbitSeq`. -/
lemma orbitSeq_def (f : X → X) (x₀ : X) :
    orbitSeq f x₀ = fun n ↦ f^[n] x₀ := by
  rfl

@[simp, grind =]
lemma orbitSeq_apply (f : X → X) (x₀ : X) (n : ℕ) :
    orbitSeq f x₀ n = f^[n] x₀ := by
  rfl

/-- Initial term of `PaperLib.LimitSpace.orbitSeq`. -/
lemma orbitSeq_zero (f : X → X) (x₀ : X) :
    orbitSeq f x₀ 0 = x₀ := by
  rfl

/-- Recursive step identity for `PaperLib.LimitSpace.orbitSeq`. -/
lemma orbitSeq_succ (f : X → X) (x₀ : X) (n : ℕ) :
    orbitSeq f x₀ (n + 1) = f (orbitSeq f x₀ n) :=
  Function.iterate_succ_apply' f n x₀

/-- Composing $f$ with `orbitSeq f x₀` shifts the orbit index by $1$. -/
lemma comp_orbitSeq (f : X → X) (x₀ : X) :
    f ∘ orbitSeq f x₀ = fun n ↦ orbitSeq f x₀ (n + 1) := by
  ext n
  exact (Function.iterate_succ_apply' f n x₀).symm

/-- The orbit sequence of a fixed point is constant. -/
lemma orbitSeq_of_isFixedPt {f : X → X} {x : X} (hx : Function.IsFixedPt f x) :
    orbitSeq f x = constSeq x := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbitSeq_succ, ih, constSeq_apply, hx.eq]

/-- The $k$-shifted Picard orbit sequence $\{f^{k+n}(x_0)\}_{n \in \mathbb{N}}$. -/
def orbitSeqFrom (f : X → X) (x₀ : X) (k : ℕ) : ℕ → X :=
  fun n ↦ f^[k + n] x₀

/-- Definitional unfolding of `PaperLib.LimitSpace.orbitSeqFrom`. -/
lemma orbitSeqFrom_def (f : X → X) (x₀ : X) (k : ℕ) :
    orbitSeqFrom f x₀ k = fun n ↦ f^[k + n] x₀ := by
  rfl

@[simp, grind =]
lemma orbitSeqFrom_apply (f : X → X) (x₀ : X) (k n : ℕ) :
    orbitSeqFrom f x₀ k n = f^[k + n] x₀ := by
  rfl

@[simp]
lemma orbitSeqFrom_zero (f : X → X) (x₀ : X) :
    orbitSeqFrom f x₀ 0 = orbitSeq f x₀ := by
  ext n
  simp

/-- The $k$-shifted orbit from $x_0$ is the orbit starting at $f^k(x_0)$. -/
lemma orbitSeqFrom_eq_orbitSeq (f : X → X) (x₀ : X) (k : ℕ) :
    orbitSeqFrom f x₀ k = orbitSeq f (f^[k] x₀) := by
  ext n
  simp only [orbitSeqFrom_apply, orbitSeq_apply]
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- If $f^k(x_0) = f^l(x_0)$ with $k < l$, then the $k$-shifted orbit is periodic with period
$l - k$. -/
lemma orbitSeqFrom_periodic_of_iterate_eq {f : X → X} {x₀ : X} {k l : ℕ}
    (hkl : k < l) (heq : f^[k] x₀ = f^[l] x₀) :
    orbitSeqFrom f x₀ k =
      periodicSeq (fun i : Fin ((l - k - 1) + 1) ↦ f^[k + i.1] x₀) := by
  set p : ℕ := (l - k - 1) + 1
  have hp_eq : k + p = l := by omega
  have hper_step : ∀ q : ℕ, f^[k + q * p] x₀ = f^[k] x₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : k + (q + 1) * p = q * p + (k + p) := by ring
      rw [hsplit, Function.iterate_add_apply, hp_eq, ← heq, ← Function.iterate_add_apply,
        Nat.add_comm (q * p) k, ih]
  ext m
  have hdiv : m = m % p + (m / p) * p := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact (Nat.div_add_mod m p).symm
  rw [orbitSeqFrom_apply, periodicSeq_apply]
  have h1 : k + m = m % p + (k + (m / p) * p) := by omega
  rw [h1, Function.iterate_add_apply, hper_step (m / p), ← Function.iterate_add_apply,
    Nat.add_comm (m % p) k]

/-- The full forward orbit set $O(f, x_0) = \{f^n(x_0) \mid n \in \mathbb{N}\}$. -/
def orbitSet (f : X → X) (x₀ : X) : Set X :=
  Set.range (orbitSeq f x₀)

/-- Definitional unfolding of `PaperLib.LimitSpace.orbitSet`. -/
lemma orbitSet_def (f : X → X) (x₀ : X) :
    orbitSet f x₀ = Set.range (orbitSeq f x₀) := by
  rfl

@[grind =]
lemma mem_orbitSet_iff (f : X → X) (x₀ y : X) :
    y ∈ orbitSet f x₀ ↔ ∃ n : ℕ, f^[n] x₀ = y :=
  Iff.rfl

/-- Membership of $x_0$ in its own forward orbit. -/
lemma self_mem_orbitSet (f : X → X) (x₀ : X) :
    x₀ ∈ orbitSet f x₀ :=
  ⟨0, rfl⟩

/-- Forward invariance of `orbitSet f x₀` under $f$. -/
lemma apply_mem_orbitSet {f : X → X} {x₀ y : X} (hy : y ∈ orbitSet f x₀) :
    f y ∈ orbitSet f x₀ := by
  rcases hy with ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' f n x₀⟩

/-- The $k$-shifted forward orbit set $O_k(f, x_0) = \{f^{k+n}(x_0) \mid n \in \mathbb{N}\}$. -/
def orbitSetFrom (f : X → X) (x₀ : X) (k : ℕ) : Set X :=
  Set.range (orbitSeqFrom f x₀ k)

/-- Definitional unfolding of `PaperLib.LimitSpace.orbitSetFrom`. -/
lemma orbitSetFrom_def (f : X → X) (x₀ : X) (k : ℕ) :
    orbitSetFrom f x₀ k = Set.range (orbitSeqFrom f x₀ k) := by
  rfl

@[grind =]
lemma mem_orbitSetFrom_iff (f : X → X) (x₀ : X) (k : ℕ) (y : X) :
    y ∈ orbitSetFrom f x₀ k ↔ ∃ n : ℕ, f^[k + n] x₀ = y :=
  Iff.rfl

@[simp]
lemma orbitSetFrom_zero (f : X → X) (x₀ : X) :
    orbitSetFrom f x₀ 0 = orbitSet f x₀ := by
  ext y
  simp [mem_orbitSetFrom_iff, mem_orbitSet_iff]

/-- The shifted orbit sets $O_k(f, x_0)$ are antitone in $k$. -/
lemma orbitSetFrom_antitone (f : X → X) (x₀ : X) :
    Antitone (orbitSetFrom f x₀) := by
  intro j k hjk y hy
  rcases hy with ⟨n, rfl⟩
  refine ⟨(k - j) + n, ?_⟩
  simp only [orbitSeqFrom_apply]
  rw [show j + ((k - j) + n) = k + n by omega]

/-- Every shifted orbit set $O_k(f, x_0)$ is a subset of $O(f, x_0)$. -/
lemma orbitSetFrom_subset_orbitSet (f : X → X) (x₀ : X) (k : ℕ) :
    orbitSetFrom f x₀ k ⊆ orbitSet f x₀ := by
  simpa using orbitSetFrom_antitone f x₀ (Nat.zero_le k)

/-- Membership of $f^k(x_0)$ in $O_k(f, x_0)$. -/
lemma iterate_mem_orbitSetFrom (f : X → X) (x₀ : X) (k : ℕ) :
    f^[k] x₀ ∈ orbitSetFrom f x₀ k :=
  ⟨0, rfl⟩

/-- The family $O(f) = \{O(f, x_0) \mid x_0 \in X\}$ of all Picard orbit sequences of $f$. -/
def orbitsSeq (f : X → X) : Set (ℕ → X) :=
  Set.range (orbitSeq f)

/-- Definitional unfolding of `PaperLib.LimitSpace.orbitsSeq`. -/
lemma orbitsSeq_def (f : X → X) :
    orbitsSeq f = Set.range (orbitSeq f) := by
  rfl

@[grind =]
lemma mem_orbitsSeq_iff (f : X → X) (x : ℕ → X) :
    x ∈ orbitsSeq f ↔ ∃ x₀ : X, orbitSeq f x₀ = x :=
  Iff.rfl

end SequenceOps

/-! ### Axiomatic $\Lim$-Spaces, Fréchet Uniqueness, and Weak Orbital Continuity -/

section LimSpaceTheory

universe u

/-- A Fréchet–Novák $\Lim$-space $(X, \Lim)$ consists of a carrier type $X$ and a limit-set
operator $\Lim : (\mathbb{N} \to X) \to \mathcal{P}(X)$ invariant under forward sequence shifts:
$\Lim\{x_n\} = \Lim\{x_{n+1}\}$. -/
@[ext]
structure LimSpace (X : Type u) where
  /-- The set of limit points of a sequence $x : \mathbb{N} \to X$. -/
  lim : (ℕ → X) → Set X
  /-- Shift invariance of limit sets: $\Lim\{x_n\} = \Lim\{x_{n+1}\}$. -/
  lim_shift : ∀ x : ℕ → X, lim x = lim (fun n ↦ x (n + 1))

namespace LimSpace

variable {X : Type u} (L : LimSpace X)

/-- Iterated shift invariance: $\Lim\{x_n\} = \Lim\{x_{n+k}\}$ for all $k \in \mathbb{N}$. -/
lemma lim_shift_add (x : ℕ → X) (k : ℕ) :
    L.lim x = L.lim (fun n ↦ x (n + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, L.lim_shift (fun n ↦ x (n + k))]
    simp only [Nat.add_comm 1 k, Nat.add_assoc]

/-- The set $c(X)$ of convergent sequences in $(X, \Lim)$, i.e. sequences with nonempty limit
set. -/
def convergent : Set (ℕ → X) :=
  {x | (L.lim x).Nonempty}

/-- Definitional unfolding of `PaperLib.LimitSpace.LimSpace.convergent`. -/
lemma convergent_def :
    L.convergent = {x | (L.lim x).Nonempty} := by
  rfl

@[simp, grind =]
lemma mem_convergent_iff (x : ℕ → X) :
    x ∈ L.convergent ↔ (L.lim x).Nonempty :=
  Iff.rfl

/-- Shift invariance of sequence convergence in a $\Lim$-space. -/
lemma shift_mem_convergent_iff (x : ℕ → X) :
    (fun n ↦ x (n + 1)) ∈ L.convergent ↔ x ∈ L.convergent := by
  simp [convergent, ← L.lim_shift x]

/-- A $\Lim$-space $(X, \Lim)$ is $\mathfrak{A}$-Fréchet for a family $\mathfrak{A}$ of
sequences if every sequence in $c(X) \cap \mathfrak{A}$ has a singleton limit set. -/
def IsFrechet (A : Set (ℕ → X)) : Prop :=
  ∀ x ∈ L.convergent ∩ A, ∃ a : X, L.lim x = {a}

/-- Definitional unfolding of `PaperLib.LimitSpace.LimSpace.IsFrechet`. -/
lemma isFrechet_def (A : Set (ℕ → X)) :
    L.IsFrechet A = ∀ x ∈ L.convergent ∩ A, ∃ a : X, L.lim x = {a} := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.LimSpace.IsFrechet`. -/
lemma isFrechet_iff (A : Set (ℕ → X)) :
    L.IsFrechet A ↔ ∀ x ∈ L.convergent, x ∈ A → ∃ a : X, L.lim x = {a} := by
  simp [IsFrechet]

/-- Antitonicity of `IsFrechet` in the sequence family $\mathfrak{A}$. -/
lemma IsFrechet.mono {A B : Set (ℕ → X)} (hF : L.IsFrechet B) (hAB : A ⊆ B) :
    L.IsFrechet A :=
  fun x hx ↦ hF x ⟨hx.1, hAB hx.2⟩

/-- In an $\mathfrak{A}$-Fréchet space, every convergent sequence in $\mathfrak{A}$ has a unique
limit point. -/
lemma IsFrechet.existsUnique_lim {A : Set (ℕ → X)} (hF : L.IsFrechet A)
    {x : ℕ → X} (hc : x ∈ L.convergent) (ha : x ∈ A) :
    ∃! a : X, L.lim x = {a} := by
  rcases hF x ⟨hc, ha⟩ with ⟨a, hlim⟩
  refine ⟨a, hlim, fun b hb ↦ ?_⟩
  rw [hlim, Set.singleton_eq_singleton_iff] at hb
  exact hb.symm

/-- Singleton convergence $\{x_n\} \to a$ in a $\Lim$-space, meaning $\Lim\{x_n\} = \{a\}$. -/
def ConvergesTo (x : ℕ → X) (a : X) : Prop :=
  L.lim x = {a}

/-- Definitional unfolding of `PaperLib.LimitSpace.LimSpace.ConvergesTo`. -/
lemma convergesTo_def (x : ℕ → X) (a : X) :
    L.ConvergesTo x a = (L.lim x = {a}) := by
  rfl

@[simp, grind =]
lemma convergesTo_iff (x : ℕ → X) (a : X) :
    L.ConvergesTo x a ↔ L.lim x = {a} :=
  Iff.rfl

/-- A mapping $f : X \to X$ is *weakly orbital continuous* on $(X, \Lim)$ if
$\Lim\{f(x_n)\} = f(\Lim\{x_n\})$ for every convergent orbit $\{x_n\} \in O(f) \cap c(X)$. -/
def IsWeaklyOrbitalContinuous (f : X → X) : Prop :=
  ∀ x ∈ orbitsSeq f ∩ L.convergent, L.lim (f ∘ x) = f '' L.lim x

/-- Definitional unfolding of `PaperLib.LimitSpace.LimSpace.IsWeaklyOrbitalContinuous`. -/
lemma isWeaklyOrbitalContinuous_def (f : X → X) :
    L.IsWeaklyOrbitalContinuous f =
      ∀ x ∈ orbitsSeq f ∩ L.convergent, L.lim (f ∘ x) = f '' L.lim x := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.LimSpace.IsWeaklyOrbitalContinuous`. -/
lemma isWeaklyOrbitalContinuous_iff (f : X → X) :
    L.IsWeaklyOrbitalContinuous f ↔
      ∀ x₀ : X, orbitSeq f x₀ ∈ L.convergent →
        L.lim (f ∘ orbitSeq f x₀) = f '' L.lim (orbitSeq f x₀) := by
  constructor
  · intro hf x₀ hc
    exact hf (orbitSeq f x₀) ⟨⟨x₀, rfl⟩, hc⟩
  · rintro hf x ⟨⟨x₀, rfl⟩, hc⟩
    exact hf x₀ hc

end LimSpace

end LimSpaceTheory

/-! ### Canonical Topological and Metric $\Lim$-Space Realization -/

section TopologicalLimSpace

private lemma map_add_one_atTop :
    Filter.map (fun n : ℕ ↦ n + 1) Filter.atTop = Filter.atTop := by
  ext s
  rw [Filter.mem_map, Filter.mem_atTop_sets, Filter.mem_atTop_sets]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show (N + 1) + k = (N + k) + 1 by omega]
    exact hN (N + k) (Nat.le_add_right N k)
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN (n + 1) (Nat.le_succ_of_le hn)⟩

/-- The canonical $\Lim$-space on a topological space (and in particular on any metric space),
assigning to each sequence $\{x_n\}$ its set of cluster (partial/subsequential) limit points. -/
def LimSpace.ofTopologicalSpace (X : Type*) [TopologicalSpace X] : LimSpace X where
  lim x := {y | MapClusterPt y Filter.atTop x}
  lim_shift x := by
    ext y
    have hmap : Filter.map (fun n ↦ x (n + 1)) Filter.atTop = Filter.map x Filter.atTop := by
      have hcomp : (fun n ↦ x (n + 1)) = x ∘ (fun n : ℕ ↦ n + 1) := by rfl
      rw [hcomp, ← Filter.map_map, map_add_one_atTop]
    simp [MapClusterPt, hmap]

/-- Limit-set formula for `PaperLib.LimitSpace.LimSpace.ofTopologicalSpace`. -/
lemma LimSpace.ofTopologicalSpace_lim (X : Type*) [TopologicalSpace X] :
    (LimSpace.ofTopologicalSpace X).lim = fun x ↦ {y | MapClusterPt y Filter.atTop x} := by
  rfl

@[simp, grind =]
lemma LimSpace.mem_ofTopologicalSpace_lim_iff {X : Type*} [TopologicalSpace X]
    (x : ℕ → X) (y : X) :
    y ∈ (LimSpace.ofTopologicalSpace X).lim x ↔ MapClusterPt y Filter.atTop x :=
  Iff.rfl

/-- In a first-countable space (in particular any metric space), $y \in \Lim\{x_n\}$ iff $y$ is
the limit of a strictly increasing subsequence $\{x_{n_k}\}$. -/
lemma LimSpace.mem_ofTopologicalSpace_lim_iff_exists_strictMono
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (x : ℕ → X) (y : X) :
    y ∈ (LimSpace.ofTopologicalSpace X).lim x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds y) := by
  rw [LimSpace.mem_ofTopologicalSpace_lim_iff]
  constructor
  · exact MapClusterPt.tendsto_subseq
  · rintro ⟨φ, hφ_strict, htend⟩
    have hle : Filter.map (x ∘ φ) Filter.atTop ≤ Filter.map x Filter.atTop := by
      rw [← Filter.map_map]
      exact Filter.map_mono hφ_strict.tendsto_atTop
    exact ClusterPt.mono htend.mapClusterPt hle

/-- In a $T_2$ space, the constant sequence $\langle a \rangle$ has singleton limit set $\{a\}$. -/
@[simp]
lemma LimSpace.ofTopologicalSpace_lim_constSeq {X : Type*} [TopologicalSpace X] [T2Space X]
    (a : X) :
    (LimSpace.ofTopologicalSpace X).lim (constSeq a) = {a} := by
  ext y
  rw [LimSpace.mem_ofTopologicalSpace_lim_iff, Set.mem_singleton_iff]
  have hconst : Filter.map (constSeq a) Filter.atTop = pure a := Filter.map_const
  rw [MapClusterPt, hconst]
  constructor
  · intro hy
    exact @tendsto_nhds_unique X X _ _ id (nhds y ⊓ pure a) y a hy
      inf_le_left (inf_le_right.trans (pure_le_nhds a))
  · rintro rfl
    rw [ClusterPt, inf_of_le_right (pure_le_nhds y)]
    infer_instance

/-- Every constant sequence is convergent in `LimSpace.ofTopologicalSpace X`. -/
lemma LimSpace.constSeq_mem_ofTopologicalSpace_convergent {X : Type*} [TopologicalSpace X]
    (a : X) :
    constSeq a ∈ (LimSpace.ofTopologicalSpace X).convergent := by
  refine ⟨a, ?_⟩
  rw [LimSpace.mem_ofTopologicalSpace_lim_iff, MapClusterPt, show constSeq a = fun _ ↦ a from rfl,
    Filter.map_const, ClusterPt, inf_of_le_right (pure_le_nhds a)]
  infer_instance

/-- In a $T_2$ space, equality of limit sets of constant sequences implies equality of points. -/
lemma LimSpace.ofTopologicalSpace_lim_constSeq_inj {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b : X}
    (h : (LimSpace.ofTopologicalSpace X).lim (constSeq a) =
      (LimSpace.ofTopologicalSpace X).lim (constSeq b)) :
    a = b := by
  simpa using h

/-- If a sequence $x$ converges to $a$ in a $T_2$ space, its partial-limit set is $\{a\}$. -/
lemma LimSpace.ofTopologicalSpace_lim_eq_singleton_of_tendsto
    {X : Type*} [TopologicalSpace X] [T2Space X] {x : ℕ → X} {a : X}
    (hx : Filter.Tendsto x Filter.atTop (nhds a)) :
    (LimSpace.ofTopologicalSpace X).lim x = {a} := by
  ext y
  rw [LimSpace.mem_ofTopologicalSpace_lim_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hle : ClusterPt y (nhds a) := ClusterPt.mono hy hx
    exact @tendsto_nhds_unique X X _ _ id (nhds y ⊓ nhds a) y a hle inf_le_left inf_le_right
  · rintro rfl
    exact hx.mapClusterPt

/-- A $T_2$ space is $\mathfrak{A}$-Fréchet for the family $\mathfrak{A}$ of topologically
convergent sequences. -/
lemma LimSpace.isFrechet_ofTopologicalSpace_tendsto
    (X : Type*) [TopologicalSpace X] [T2Space X] :
    (LimSpace.ofTopologicalSpace X).IsFrechet
      {x : ℕ → X | ∃ a : X, Filter.Tendsto x Filter.atTop (nhds a)} := by
  rintro x ⟨_, a, ha⟩
  exact ⟨a, LimSpace.ofTopologicalSpace_lim_eq_singleton_of_tendsto ha⟩

/-- The $\Lim$-space of ordinary topological limits on $X$, assigning to each sequence $\{x_n\}$
the set $\{y \in X \mid x_n \to y\}$. -/
def LimSpace.ofTendsto (X : Type*) [TopologicalSpace X] : LimSpace X where
  lim x := {y | Filter.Tendsto x Filter.atTop (nhds y)}
  lim_shift x := by
    ext y
    exact (Filter.tendsto_add_atTop_iff_nat 1).symm

/-- Limit-set formula for `PaperLib.LimitSpace.LimSpace.ofTendsto`. -/
lemma LimSpace.ofTendsto_lim (X : Type*) [TopologicalSpace X] :
    (LimSpace.ofTendsto X).lim = fun x ↦ {y | Filter.Tendsto x Filter.atTop (nhds y)} := by
  rfl

@[simp, grind =]
lemma LimSpace.mem_ofTendsto_lim_iff {X : Type*} [TopologicalSpace X] (x : ℕ → X) (y : X) :
    y ∈ (LimSpace.ofTendsto X).lim x ↔ Filter.Tendsto x Filter.atTop (nhds y) :=
  Iff.rfl

/-- In a $T_2$ space, the constant sequence $\langle a \rangle$ has singleton topological limit
set $\{a\}$. -/
@[simp]
lemma LimSpace.ofTendsto_lim_constSeq {X : Type*} [TopologicalSpace X] [T2Space X] (a : X) :
    (LimSpace.ofTendsto X).lim (constSeq a) = {a} := by
  ext y
  simp only [LimSpace.mem_ofTendsto_lim_iff, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ tendsto_nhds_unique hy tendsto_const_nhds, fun hy ↦ hy ▸ tendsto_const_nhds⟩

/-- Every constant sequence is convergent in `LimSpace.ofTendsto X`. -/
lemma LimSpace.constSeq_mem_ofTendsto_convergent {X : Type*} [TopologicalSpace X] (a : X) :
    constSeq a ∈ (LimSpace.ofTendsto X).convergent :=
  ⟨a, tendsto_const_nhds⟩

/-- In a $T_2$ space, equality of topological limit sets of constant sequences implies equality of
points. -/
lemma LimSpace.ofTendsto_lim_constSeq_inj {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    (h : (LimSpace.ofTendsto X).lim (constSeq a) = (LimSpace.ofTendsto X).lim (constSeq b)) :
    a = b := by
  simpa using h

/-- A $T_2$ space is $\mathfrak{A}$-Fréchet for every sequence family $\mathfrak{A}$ under
ordinary topological convergence. -/
lemma LimSpace.isFrechet_ofTendsto (X : Type*) [TopologicalSpace X] [T2Space X]
    (A : Set (ℕ → X)) :
    (LimSpace.ofTendsto X).IsFrechet A := by
  rintro x ⟨⟨a, ha⟩, _⟩
  refine ⟨a, ?_⟩
  ext y
  simp only [LimSpace.mem_ofTendsto_lim_iff, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ tendsto_nhds_unique hy ha, fun hy ↦ hy ▸ ha⟩

end TopologicalLimSpace

end PaperLib.LimitSpace
