/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Restrict

/-!
# Iterates and Smooth Core of a Partial Linear Endomorphism

For a partially defined linear endomorphism `A : E →ₗ.[R] E`, `TauCeti` constructs the decreasing
sequence of iterated domains `A.domainPow n` (`D(A^n)`). This module constructs the corresponding
partial linear iterates `PaperLib.LinearPMap.iter A n` (`A^n`) with exact domain `A.domainPow n`,
relates them directly to `PaperLib.LinearPMap.id` and maximal partial composition
`PaperLib.LinearPMap.pcomp`, establishes the additive and multiplicative laws for iterated domains
and partial iterates, and defines the smooth core `PaperLib.LinearPMap.smoothCore A`
(`D^\infty(A) = \bigcap_{n \ge 0} D(A^n)`).

The smooth core is the largest `A`-invariant submodule contained in `A.domain`, and `A` restricts
to an everywhere-defined linear endomorphism `PaperLib.LinearPMap.smoothCoreEnd A` on
`smoothCore A` whose ordinary powers coincide with the partial iterates `iter A n`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LinearPMap.iter`: the `n`-th partial iterate `iter A n : E →ₗ.[R] E` with domain
  `A.domainPow n`.
* `PaperLib.LinearPMap.smoothCore`: the smooth core `⨅ n : ℕ, A.domainPow n` of `A`.
* `PaperLib.LinearPMap.smoothCoreEnd`: the canonical everywhere-defined linear endomorphism induced
  by `A` on `smoothCore A`.

## Main results

* `PaperLib.LinearPMap.toPMap_top_domainPow`, `PaperLib.LinearPMap.domainPow_zero_op`,
  `PaperLib.LinearPMap.domainPow_bot_succ`, `PaperLib.LinearPMap.domainPow_neg`,
  `PaperLib.LinearPMap.domainPow_mono`: behavior of iterated domains under global maps, zero,
  bottom, negation, and graph inclusion.
* `PaperLib.LinearPMap.iter_zero_eq_id`, `PaperLib.LinearPMap.iter_succ_eq_pcomp`,
  `PaperLib.LinearPMap.iter_succ_eq_pcomp'`, `PaperLib.LinearPMap.mem_domainPow_add`,
  `PaperLib.LinearPMap.iter_add_apply`, `PaperLib.LinearPMap.iter_add_eq_pcomp`,
  `PaperLib.LinearPMap.domainPow_mul`, `PaperLib.LinearPMap.iter_mul`,
  `PaperLib.LinearPMap.iter_mono`, `PaperLib.LinearPMap.toPMap_top_iter`: addition,
  maximal-composition, multiplication, monotonicity, and global-map compatibility laws for partial
  iterates.
* `PaperLib.LinearPMap.isInvariant_smoothCore`, `PaperLib.LinearPMap.le_smoothCore_of_isInvariant`,
  `PaperLib.LinearPMap.IsInvariant.le_smoothCore_iff`,
  `PaperLib.LinearPMap.coe_smoothCoreEnd_pow_apply`: invariance and maximality of the smooth core
  and compatibility of powers of `smoothCoreEnd A` with `iter A`.
* `PaperLib.LinearPMap.exists_domainPow_strict_chain`,
  `PaperLib.LinearPMap.exists_smoothCore_nontrivial`: nontrivial witnesses on `ℤ × ℤ`.

## References

* K.-J. Engel and R. J. Nagel, *One-Parameter Semigroups for Linear Evolution Equations* (2000),
  Springer, DOI 10.1007/b97696.
* E. Hille and R. S. Phillips, *Functional Analysis and Semi-groups* (1996), American Mathematical
  Society, DOI 10.1090/coll/031.
* [J. Weidmann, *Linear Operators in Hilbert Spaces*][weidmann_linear] (1980), Springer,
  DOI 10.1007/978-1-4612-6027-1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space* (2012), Springer,
  DOI 10.1007/978-94-007-4753-1.

## Tags

partial linear map, iterated domain, operator powers, smooth core, unbounded operator
-/

public section

open _root_.LinearPMap (domainPow_zero domainPow_one mem_domainPow_succ domainPow_succ_le_domain
  apply_mem_domainPow isInvariant_iff)

namespace PaperLib.LinearPMap

section Module

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-! ### Iterated domains -/

/-- Every iterated domain of an everywhere-defined linear endomorphism is the whole module. -/
theorem toPMap_top_domainPow (f : Module.End R E) (n : ℕ) :
    (f.toPMap ⊤).domainPow n = ⊤ := by
  induction n with
  | zero => exact domainPow_zero _
  | succ n ih =>
    ext x
    simp [mem_domainPow_succ, ih]

scoped[PaperLib.LinearPMap.Pow] attribute [simp] toPMap_top_domainPow

/-- Every iterated domain of the zero partial linear endomorphism is the whole module. -/
theorem domainPow_zero_op (n : ℕ) : (0 : E →ₗ.[R] E).domainPow n = ⊤ := by
  induction n with
  | zero => exact domainPow_zero _
  | succ n ih =>
    ext x
    simp [mem_domainPow_succ, ih]

scoped[PaperLib.LinearPMap.Pow] attribute [simp] domainPow_zero_op

/-- Every positive iterated domain of the bottom partial linear endomorphism is `⊥`. -/
theorem domainPow_bot_succ (n : ℕ) : (⊥ : E →ₗ.[R] E).domainPow (n + 1) = ⊥ :=
  eq_bot_iff.mpr (domainPow_succ_le_domain (⊥ : E →ₗ.[R] E) n)

scoped[PaperLib.LinearPMap.Pow] attribute [simp] domainPow_bot_succ

/-- Negating a partial linear endomorphism preserves all of its iterated domains. -/
theorem domainPow_neg (A : E →ₗ.[R] E) (n : ℕ) : (-A).domainPow n = A.domainPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    simp [mem_domainPow_succ, ih]

scoped[PaperLib.LinearPMap.Pow] attribute [simp] domainPow_neg

open scoped PaperLib.LinearPMap.Pow

/-- Iterated domains are monotone with respect to extension of partial linear endomorphisms. -/
theorem domainPow_mono {A B : E →ₗ.[R] E} (h : A ≤ B) (n : ℕ) :
    A.domainPow n ≤ B.domainPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨hAx, hmem⟩ := mem_domainPow_succ.mp hx
    refine mem_domainPow_succ.mpr ⟨h.1 hAx, ?_⟩
    have hEq : A ⟨x, hAx⟩ = B ⟨x, h.1 hAx⟩ := h.2 rfl
    exact hEq ▸ ih hmem

/-! ### Iterates of a partial linear endomorphism -/

/-- The `n`-th partial linear iterate of `A : E →ₗ.[R] E`, defined on `A.domainPow n` by applying
`A` `n` times in succession. -/
@[expose]
def iter (A : E →ₗ.[R] E) (n : ℕ) : E →ₗ.[R] E where
  domain := A.domainPow n
  toFun :=
    Nat.rec (motive := fun k ↦ A.domainPow k →ₗ[R] E)
      (A.domainPow 0).subtype
      (fun k ih ↦
        ih.comp
          ((A.toFun.comp (Submodule.inclusion (domainPow_succ_le_domain A k))).codRestrict
            (A.domainPow k) fun x ↦ apply_mem_domainPow x.2))
      n

/-- Explicit structural unfolding of `PaperLib.LinearPMap.iter`. -/
theorem iter_def (A : E →ₗ.[R] E) (n : ℕ) :
    iter A n =
      { domain := A.domainPow n
        toFun :=
          Nat.rec (motive := fun k ↦ A.domainPow k →ₗ[R] E)
            (A.domainPow 0).subtype
            (fun k ih ↦
              ih.comp
                ((A.toFun.comp (Submodule.inclusion (domainPow_succ_le_domain A k))).codRestrict
                  (A.domainPow k) fun x ↦ apply_mem_domainPow x.2))
            n } :=
  rfl

/-- The domain of the `n`-th iterate `iter A n` is `A.domainPow n`. -/
@[simp, grind =]
theorem iter_domain (A : E →ₗ.[R] E) (n : ℕ) : (iter A n).domain = A.domainPow n :=
  rfl

/-- The zeroth iterate of a partial linear endomorphism is the everywhere-defined identity map. -/
@[simp]
theorem iter_zero (A : E →ₗ.[R] E) : iter A 0 = (LinearMap.id : Module.End R E).toPMap ⊤ := by
  ext x hx₁ hx₂
  · simp
  · rfl

/-- The zeroth iterate `iter A 0` equals the identity partial endomorphism
`PaperLib.LinearPMap.id R E`. -/
theorem iter_zero_eq_id (A : E →ₗ.[R] E) : iter A 0 = PaperLib.LinearPMap.id R E :=
  (iter_zero A).trans (id_def R E).symm

/-- Evaluating the zeroth iterate `iter A 0` returns the underlying vector. -/
@[simp]
theorem iter_zero_apply (A : E →ₗ.[R] E) (x : (iter A 0).domain) :
    iter A 0 x = (x : E) :=
  rfl

/-- The first iterate of a partial linear endomorphism is the map itself. -/
@[simp]
theorem iter_one (A : E →ₗ.[R] E) : iter A 1 = A := by
  ext x hx₁ hx₂
  · simp
  · rfl

/-- Recursive evaluation of `(n + 1)`-st iterate as `iter A n` applied to `A x`. -/
@[simp, grind =]
theorem iter_succ_apply (A : E →ₗ.[R] E) (n : ℕ) (x : (iter A (n + 1)).domain) :
    iter A (n + 1) x =
      iter A n ⟨A ⟨x, domainPow_succ_le_domain A n x.2⟩, apply_mem_domainPow x.2⟩ :=
  rfl

/-- For `x ∈ A.domainPow (n + 1)`, the `n`-th iterate `iter A n` maps `x` into `A.domain`. -/
theorem iter_apply_mem_domain {A : E →ₗ.[R] E} {n : ℕ} {x : E}
    (hx : x ∈ A.domainPow (n + 1)) :
    iter A n ⟨x, A.domainPow_succ_le n hx⟩ ∈ A.domain := by
  induction n generalizing x with
  | zero =>
    rw [iter_zero_apply]
    simpa using hx
  | succ n ih =>
    rw [iter_succ_apply]
    exact ih (apply_mem_domainPow hx)

/-- Commuted recursive evaluation of `iter A (n + 1)` as `A` applied to `iter A n x`. -/
theorem iter_succ_apply' (A : E →ₗ.[R] E) (n : ℕ) (x : (iter A (n + 1)).domain) :
    iter A (n + 1) x =
      A ⟨iter A n ⟨x, A.domainPow_succ_le n x.2⟩, iter_apply_mem_domain x.2⟩ := by
  rcases x with ⟨x, hx⟩
  induction n generalizing x with
  | zero =>
    rfl
  | succ n ih =>
    rw [iter_succ_apply]
    have hstep := ih (A ⟨x, domainPow_succ_le_domain A (n + 1) hx⟩) (apply_mem_domainPow hx)
    refine hstep.trans (congrArg A (Subtype.ext ?_))
    symm
    exact iter_succ_apply A n ⟨x, A.domainPow_succ_le (n + 1) hx⟩

/-- Recursive maximal composition identity for iterates: `iter A (n + 1) = pcomp (iter A n) A`. -/
theorem iter_succ_eq_pcomp (A : E →ₗ.[R] E) (n : ℕ) :
    iter A (n + 1) = pcomp (iter A n) A := by
  refine _root_.LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext x
    rw [iter_domain, mem_domainPow_succ, mem_pcomp_domain, iter_domain]
  · rw [iter_succ_apply,
      pcomp_apply_mk (domainPow_succ_le_domain A n hx₁) (apply_mem_domainPow hx₁)]

/-- Commuted maximal composition identity for iterates: `iter A (n + 1) = pcomp A (iter A n)`. -/
theorem iter_succ_eq_pcomp' (A : E →ₗ.[R] E) (n : ℕ) :
    iter A (n + 1) = pcomp A (iter A n) := by
  induction n with
  | zero => rw [iter_succ_eq_pcomp, iter_zero_eq_id, id_pcomp, pcomp_id]
  | succ n ih =>
    calc
      iter A (n + 1 + 1) = pcomp (iter A (n + 1)) A := iter_succ_eq_pcomp A (n + 1)
      _ = pcomp (pcomp A (iter A n)) A := by rw [ih]
      _ = pcomp A (pcomp (iter A n) A) := pcomp_assoc A (iter A n) A
      _ = pcomp A (iter A (n + 1)) := by rw [← iter_succ_eq_pcomp]

/-- A vector belongs to `A.domainPow (m + n)` if and only if it belongs to `A.domainPow n` and its
image under `iter A n` belongs to `A.domainPow m`. -/
theorem mem_domainPow_add {A : E →ₗ.[R] E} {m n : ℕ} {x : E} :
    x ∈ A.domainPow (m + n) ↔
      ∃ hx : x ∈ A.domainPow n, iter A n ⟨x, hx⟩ ∈ A.domainPow m := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.add_zero, domainPow_zero, Submodule.mem_top, exists_true_left]
    exact Iff.rfl
  | succ n ih =>
    rw [Nat.add_succ, mem_domainPow_succ]
    constructor
    · rintro ⟨hx0, hAx⟩
      obtain ⟨hAxn, hiter⟩ := ih.mp hAx
      exact ⟨mem_domainPow_succ.mpr ⟨hx0, hAxn⟩, hiter⟩
    · rintro ⟨hx, hiter⟩
      obtain ⟨hx0, hAxn⟩ := mem_domainPow_succ.mp hx
      exact ⟨hx0, ih.mpr ⟨hAxn, hiter⟩⟩

/-- If `x ∈ A.domainPow (m + n)`, then `iter A n` maps `x` into `A.domainPow m`. -/
theorem iter_apply_mem_domainPow {A : E →ₗ.[R] E} {m n : ℕ} {x : E}
    (hx : x ∈ A.domainPow (m + n)) :
    iter A n ⟨x, A.domainPow_antitone (Nat.le_add_left n m) hx⟩ ∈ A.domainPow m := by
  obtain ⟨_, hmem⟩ := mem_domainPow_add.mp hx
  exact hmem

/-- Addition law for partial iterates: `iter A (m + n)` acts as `iter A m` after `iter A n`. -/
theorem iter_add_apply (A : E →ₗ.[R] E) (m n : ℕ) (x : (iter A (m + n)).domain) :
    iter A (m + n) x =
      iter A m ⟨iter A n ⟨x, A.domainPow_antitone (Nat.le_add_left n m) x.2⟩,
        iter_apply_mem_domainPow x.2⟩ := by
  rcases x with ⟨x, hx⟩
  induction n generalizing x with
  | zero =>
    exact congrArg (iter A m) (Subtype.ext rfl)
  | succ n ih =>
    change iter A ((m + n) + 1) ⟨x, hx⟩ = _
    rw [iter_succ_apply]
    have hstep := ih (A ⟨x, domainPow_succ_le_domain A (m + n) hx⟩) (apply_mem_domainPow hx)
    refine hstep.trans (congrArg (iter A m) (Subtype.ext ?_))
    symm
    exact iter_succ_apply A n ⟨x, A.domainPow_antitone (Nat.le_add_left (n + 1) m) hx⟩

/-- Addition law for partial iterates as a maximal partial composition:
`iter A (m + n) = pcomp (iter A m) (iter A n)`. -/
theorem iter_add_eq_pcomp (A : E →ₗ.[R] E) (m n : ℕ) :
    iter A (m + n) = pcomp (iter A m) (iter A n) := by
  induction n with
  | zero => rw [Nat.add_zero, iter_zero_eq_id, pcomp_id]
  | succ n ih => rw [Nat.add_succ, iter_succ_eq_pcomp, ih, pcomp_assoc, ← iter_succ_eq_pcomp]

/-- Multiplicative law for iterated domains: `(iter A m).domainPow n = A.domainPow (m * n)`. -/
theorem domainPow_mul (A : E →ₗ.[R] E) (m n : ℕ) :
    (iter A m).domainPow n = A.domainPow (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    rw [mem_domainPow_succ, Nat.mul_succ, mem_domainPow_add]
    simp only [iter_domain, ih]

/-- Multiplicative law for partial iterates: `iter (iter A m) n = iter A (m * n)`. -/
theorem iter_mul (A : E →ₗ.[R] E) (m n : ℕ) :
    iter (iter A m) n = iter A (m * n) := by
  have hval : ∀ (k : ℕ) {x : E} (hx₁ : x ∈ (iter A m).domainPow k)
      (hx₂ : x ∈ A.domainPow (m * k)),
      iter (iter A m) k ⟨x, hx₁⟩ = iter A (m * k) ⟨x, hx₂⟩ := by
    intro k
    induction k with
    | zero =>
      intro x hx₁ hx₂
      rfl
    | succ k ih =>
      intro x hx₁ hx₂
      rw [iter_succ_apply]
      have hAm : iter A m ⟨x, domainPow_succ_le_domain (iter A m) k hx₁⟩ ∈
          A.domainPow (m * k) := by
        rw [← domainPow_mul]
        exact apply_mem_domainPow hx₁
      refine (ih (apply_mem_domainPow hx₁) hAm).trans ?_
      have hadd := iter_add_apply A (m * k) m ⟨x, hx₂⟩
      exact (hadd.trans (congrArg (iter A (m * k)) (Subtype.ext rfl))).symm
  exact _root_.LinearPMap.ext (by simp [domainPow_mul]) fun x hx₁ hx₂ ↦ hval n hx₁ hx₂

/-- Partial iterates are monotone with respect to extension of partial linear endomorphisms. -/
theorem iter_mono {A B : E →ₗ.[R] E} (h : A ≤ B) (n : ℕ) : iter A n ≤ iter B n := by
  have hval : ∀ (k : ℕ) {x : E} (hx : x ∈ A.domainPow k) (hy : x ∈ B.domainPow k),
      iter A k ⟨x, hx⟩ = iter B k ⟨x, hy⟩ := by
    intro k
    induction k with
    | zero =>
      intro x hx hy
      rfl
    | succ k ih =>
      intro x hx hy
      rw [iter_succ_apply, iter_succ_apply]
      have hEq : A ⟨x, domainPow_succ_le_domain A k hx⟩ =
          B ⟨x, domainPow_succ_le_domain B k hy⟩ := h.2 rfl
      have hA_mem : B ⟨x, domainPow_succ_le_domain B k hy⟩ ∈ A.domainPow k :=
        hEq ▸ apply_mem_domainPow hx
      have hsub :
          (⟨A ⟨x, domainPow_succ_le_domain A k hx⟩, apply_mem_domainPow hx⟩ :
            (iter A k).domain) =
            ⟨B ⟨x, domainPow_succ_le_domain B k hy⟩, hA_mem⟩ :=
        Subtype.ext hEq
      rw [hsub]
      exact ih hA_mem (apply_mem_domainPow hy)
  refine ⟨domainPow_mono h n, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ (rfl : x = y)
  exact hval n hx hy

/-- The `n`-th partial iterate of an everywhere-defined linear endomorphism agrees with its `n`-th
power in `Module.End R E`. -/
theorem toPMap_top_iter (f : Module.End R E) (n : ℕ) :
    iter (f.toPMap ⊤) n = (f ^ n).toPMap ⊤ := by
  have hval : ∀ (k : ℕ) {x : E} (hx : x ∈ (f.toPMap ⊤).domainPow k),
      iter (f.toPMap ⊤) k ⟨x, hx⟩ = (f ^ k) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [pow_zero, one_apply_eq_self]
      rfl
    | succ k ih =>
      intro x hx
      rw [iter_succ_apply, ih (apply_mem_domainPow hx), pow_succ, mul_apply_eq_comp]
      rfl
  exact _root_.LinearPMap.ext (by simp) fun x hx₁ _ ↦ hval n hx₁

/-! ### Smooth core of a partial linear endomorphism -/

/-- The smooth core `D^\infty(A) = \bigcap_{n \ge 0} D(A^n)` of a partial linear endomorphism `A`:
the submodule of vectors to which `A` can be applied arbitrarily many times. -/
def smoothCore (A : E →ₗ.[R] E) : Submodule R E :=
  ⨅ n : ℕ, A.domainPow n

/-- Unfold `PaperLib.LinearPMap.smoothCore` as the infimum of all iterated domains. -/
theorem smoothCore_def (A : E →ₗ.[R] E) : smoothCore A = ⨅ n : ℕ, A.domainPow n :=
  (rfl)

/-- A vector belongs to `smoothCore A` if and only if it belongs to every `A.domainPow n`. -/
@[simp, grind =]
theorem mem_smoothCore {A : E →ₗ.[R] E} {x : E} :
    x ∈ smoothCore A ↔ ∀ n : ℕ, x ∈ A.domainPow n := by
  rw [smoothCore_def, Submodule.mem_iInf]

/-- The smooth core is contained in every iterated domain `A.domainPow n`. -/
theorem smoothCore_le_domainPow (A : E →ₗ.[R] E) (n : ℕ) :
    smoothCore A ≤ A.domainPow n := by
  rw [smoothCore_def]
  exact iInf_le A.domainPow n

/-- The smooth core is contained in the domain of `A`. -/
theorem smoothCore_le_domain (A : E →ₗ.[R] E) : smoothCore A ≤ A.domain :=
  A.domainPow_one ▸ smoothCore_le_domainPow A 1

/-- Applying `A` to a vector of `smoothCore A` produces a vector in `smoothCore A`. -/
theorem apply_mem_smoothCore {A : E →ₗ.[R] E} {x : E} (hx : x ∈ smoothCore A) :
    A ⟨x, smoothCore_le_domain A hx⟩ ∈ smoothCore A :=
  mem_smoothCore.mpr fun n ↦ apply_mem_domainPow (mem_smoothCore.mp hx (n + 1))

/-- The smooth core `smoothCore A` is invariant under `A`. -/
theorem isInvariant_smoothCore (A : E →ₗ.[R] E) : A.IsInvariant (smoothCore A) :=
  isInvariant_iff.mpr fun _ hx ↦ apply_mem_smoothCore hx

/-- Every partial iterate `iter A n` maps `smoothCore A` into `smoothCore A`. -/
theorem iter_apply_mem_smoothCore {A : E →ₗ.[R] E} (n : ℕ) {x : E} (hx : x ∈ smoothCore A) :
    iter A n ⟨x, smoothCore_le_domainPow A n hx⟩ ∈ smoothCore A :=
  mem_smoothCore.mpr fun m ↦ iter_apply_mem_domainPow (mem_smoothCore.mp hx (m + n))

/-- Maximality of the smooth core: every `A`-invariant submodule contained in `A.domain` is
contained in `smoothCore A`. -/
theorem le_smoothCore_of_isInvariant {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU_dom : U ≤ A.domain) (hU_inv : A.IsInvariant U) :
    U ≤ smoothCore A := by
  rw [smoothCore_def]
  refine le_iInf fun n ↦ ?_
  induction n with
  | zero =>
    rw [domainPow_zero]
    exact le_top
  | succ n ih =>
    intro x hxU
    exact mem_domainPow_succ.mpr ⟨hU_dom hxU, ih (hU_inv.apply_mem ⟨x, hU_dom hxU⟩ hxU)⟩

/-- An `A`-invariant submodule is contained in `smoothCore A` if and only if it is contained in
`A.domain`. -/
theorem IsInvariant.le_smoothCore_iff {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU_inv : A.IsInvariant U) :
    U ≤ smoothCore A ↔ U ≤ A.domain :=
  ⟨fun h ↦ h.trans (smoothCore_le_domain A), fun h ↦ le_smoothCore_of_isInvariant h hU_inv⟩

/-- The smooth core is monotone with respect to extension of partial linear endomorphisms. -/
theorem smoothCore_mono {A B : E →ₗ.[R] E} (h : A ≤ B) :
    smoothCore A ≤ smoothCore B := by
  rw [smoothCore_def, smoothCore_def]
  exact iInf_mono (domainPow_mono h)

/-- The smooth core of an everywhere-defined linear endomorphism is the whole module. -/
@[simp]
theorem toPMap_top_smoothCore (f : Module.End R E) : smoothCore (f.toPMap ⊤) = ⊤ := by
  simp [smoothCore_def]

/-- The canonical everywhere-defined linear endomorphism induced by `A` on `smoothCore A`. -/
def smoothCoreEnd (A : E →ₗ.[R] E) : Module.End R (smoothCore A) :=
  (A.toFun.comp (Submodule.inclusion (smoothCore_le_domain A))).codRestrict
    (smoothCore A) fun x ↦ apply_mem_smoothCore x.2

/-- Unfold `PaperLib.LinearPMap.smoothCoreEnd` as the restriction and codomain restriction of
`A.toFun`. -/
theorem smoothCoreEnd_def (A : E →ₗ.[R] E) :
    smoothCoreEnd A =
      (A.toFun.comp (Submodule.inclusion (smoothCore_le_domain A))).codRestrict
        (smoothCore A) fun x ↦ apply_mem_smoothCore x.2 :=
  (rfl)

/-- Coercing `smoothCoreEnd A x` to `E` evaluates `A` at `x`. -/
@[simp, grind =]
theorem coe_smoothCoreEnd_apply (A : E →ₗ.[R] E) (x : smoothCore A) :
    ((smoothCoreEnd A x : smoothCore A) : E) = A ⟨x, smoothCore_le_domain A x.2⟩ :=
  (rfl)

/-- Ordinary powers of `smoothCoreEnd A` agree with the partial iterates `iter A n` on
`smoothCore A`. -/
theorem coe_smoothCoreEnd_pow_apply (A : E →ₗ.[R] E) (n : ℕ) (x : smoothCore A) :
    (((smoothCoreEnd A ^ n) x : smoothCore A) : E) =
      iter A n ⟨x, smoothCore_le_domainPow A n x.2⟩ := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_apply_eq_self]
    rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (smoothCoreEnd A x), iter_succ_apply]
    exact congrArg (iter A n) (Subtype.ext (coe_smoothCoreEnd_apply A x))

end Module

/-! ### Nontriviality witnesses -/

/-- On `ℤ × ℤ`, there exists a partial linear endomorphism `A` whose first three iterated domains
form a strictly decreasing chain `A.domainPow 2 < A.domainPow 1 < A.domainPow 0`. -/
theorem exists_domainPow_strict_chain :
    ∃ A : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ),
      A.domainPow 2 < A.domainPow 1 ∧ A.domainPow 1 < A.domainPow 0 := by
  let D : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)
  let A : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := f.toPMap D
  refine ⟨A, ?_, ?_⟩
  · refine lt_of_le_of_ne (A.domainPow_succ_le 1) fun hEq ↦ ?_
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ A.domainPow 1 := by
      simp [A, D]
    have h2 : ((1 : ℤ), (0 : ℤ)) ∉ A.domainPow 2 := by
      rw [mem_domainPow_succ]
      rintro ⟨hx, hAx⟩
      have hAx' : A ⟨(1, 0), hx⟩ = (0, 1) := rfl
      rw [hAx', domainPow_one] at hAx
      have hzero : ((0 : ℤ), (1 : ℤ)).2 = 0 := LinearMap.mem_ker.mp hAx
      exact one_ne_zero hzero
    exact h2 (hEq ▸ h1)
  · refine lt_of_le_of_ne (A.domainPow_succ_le 0) fun hEq ↦ ?_
    have h0 : ((0 : ℤ), (1 : ℤ)) ∈ A.domainPow 0 := by simp
    have h1 : ((0 : ℤ), (1 : ℤ)) ∉ A.domainPow 1 := by
      rw [domainPow_one]
      intro hmem
      have hzero : ((0 : ℤ), (1 : ℤ)).2 = 0 := LinearMap.mem_ker.mp hmem
      exact one_ne_zero hzero
    exact h1 (hEq.symm ▸ h0)

/-- On `ℤ × ℤ`, there exists a partial linear endomorphism `B` whose smooth core is strictly
between `⊥` and `⊤`. -/
theorem exists_smoothCore_nontrivial :
    ∃ B : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ), smoothCore B ≠ ⊥ ∧ smoothCore B ≠ ⊤ := by
  let D : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let B : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (LinearMap.id : Module.End ℤ (ℤ × ℤ)).toPMap D
  have hD_inv : B.IsInvariant D := by
    rw [isInvariant_iff]
    intro x hx
    exact hx
  have hle : D ≤ smoothCore B := le_smoothCore_of_isInvariant le_rfl hD_inv
  refine ⟨B, ?_, ?_⟩
  · intro hbot
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ smoothCore B := hle (by simp [D])
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro htop
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ smoothCore B := htop ▸ Submodule.mem_top
    have hdom : ((0 : ℤ), (1 : ℤ)) ∈ D := smoothCore_le_domain B hmem
    have hzero : ((0 : ℤ), (1 : ℤ)).2 = 0 := LinearMap.mem_ker.mp hdom
    exact one_ne_zero hzero

end PaperLib.LinearPMap
