module

public import PaperLib.Order.Lattice.ResiduatedFrameFEP
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Weak-Commutativity, Block Normalization, and Knotted WQO Finiteness

This module proves the Cardona--Galatos well-quasi-order (WQO) finiteness theorem for partial-
subalgebra frames of residuated lattices satisfying a knotted inequality and a weak-commutativity
identity under standard Lean axioms:

1. **Alternating products and weak-commutativity identities**: `altProd`, `frontProd`,
   `backProd`, `SatisfiesWeakCommId`, and the **Middle-Swap Lemma**
   (`middle_swap_of_satisfiesWeakCommId`).
2. **Run-length block normalization**: `evalBlocks`, `normBlocks`, evaluation invariance
   (`evalBlocks_normBlocks`), and the uniform block-count bound (`length_normBlocks_le`).
3. **Knotted modular order and Cardona--Galatos finiteness**: `knottedOrd`,
   `wellQuasiOrdered_knottedOrd`, `Frame.finite_galoisAlgebra_ofSubset_of_knotted_weakComm`,
   and positive/negative witnesses for `SatisfiesWeakCommId`.

## Main declarations

* `ResiduatedLattice.altProd`, `ResiduatedLattice.frontProd`, `ResiduatedLattice.backProd`,
  `ResiduatedLattice.SatisfiesWeakCommId`,
  `ResiduatedLattice.middle_swap_of_satisfiesWeakCommId`.
* `ResiduatedLattice.evalBlocks`, `ResiduatedLattice.normBlocks`,
  `ResiduatedLattice.evalBlocks_normBlocks`, `ResiduatedLattice.length_normBlocks_le`.
* `ResiduatedLattice.knottedOrd`, `ResiduatedLattice.wellQuasiOrdered_knottedOrd`,
  `ResiduatedLattice.Frame.finite_galoisAlgebra_ofSubset_of_knotted_weakComm`,
  `ResiduatedLattice.not_satisfiesWeakCommId_freeMonoid_bool`,
  `ResiduatedLattice.satisfiesWeakCommId_intRL`.
-/

public section

namespace ResiduatedLattice

open Order
open scoped List

section KnottedWeakComm

/-- Alternating monoid product `x ^ (e 0) * ys 0 * x ^ (e 1) * ... * ys (r - 1) * x ^ (e r)`. -/
def altProd {M : Type*} [Monoid M] (x : M) :
    ∀ {r : ℕ}, (Fin r → M) → (Fin (r + 1) → ℕ) → M
  | 0, _, e => x ^ e 0
  | _ + 1, ys, e => x ^ e 0 * ys 0 * altProd x (fun i ↦ ys i.succ) (fun i ↦ e i.succ)

/-- Base case of `altProd` at `r = 0`. -/
@[simp]
theorem altProd_zero {M : Type*} [Monoid M] (x : M) (ys : Fin 0 → M) (e : Fin 1 → ℕ) :
    altProd x ys e = x ^ e 0 := by
  rw [altProd]

/-- Recursive step of `altProd` at `r + 1`. -/
@[simp]
theorem altProd_succ {M : Type*} [Monoid M] (x : M) {r : ℕ} (ys : Fin (r + 1) → M)
    (e : Fin (r + 2) → ℕ) :
    altProd x ys e = x ^ e 0 * ys 0 * altProd x (fun i ↦ ys i.succ) (fun i ↦ e i.succ) := by
  rw [altProd]

/-- Left-alternating prefix product `(x * vs 0) * (x * vs 1) * ... * (x * vs (P - 1))`. -/
def frontProd {M : Type*} [Monoid M] (x : M) : ∀ {P : ℕ}, (Fin P → M) → M
  | 0, _ => 1
  | _ + 1, vs => x * vs 0 * frontProd x (fun i ↦ vs i.succ)

/-- Base case of `frontProd` at `P = 0`. -/
@[simp]
theorem frontProd_zero {M : Type*} [Monoid M] (x : M) (vs : Fin 0 → M) :
    frontProd x vs = 1 := by
  rw [frontProd]

/-- Recursive step of `frontProd` at `P + 1`. -/
@[simp]
theorem frontProd_succ {M : Type*} [Monoid M] (x : M) {P : ℕ} (vs : Fin (P + 1) → M) :
    frontProd x vs = x * vs 0 * frontProd x (fun i ↦ vs i.succ) := by
  rw [frontProd]

/-- Right-alternating suffix product `(ws 0 * x) * (ws 1 * x) * ... * (ws (Q - 1) * x)`. -/
def backProd {M : Type*} [Monoid M] (x : M) : ∀ {Q : ℕ}, (Fin Q → M) → M
  | 0, _ => 1
  | _ + 1, ws => ws 0 * x * backProd x (fun i ↦ ws i.succ)

/-- Base case of `backProd` at `Q = 0`. -/
@[simp]
theorem backProd_zero {M : Type*} [Monoid M] (x : M) (ws : Fin 0 → M) :
    backProd x ws = 1 := by
  rw [backProd]

/-- Recursive step of `backProd` at `Q + 1`. -/
@[simp]
theorem backProd_succ {M : Type*} [Monoid M] (x : M) {Q : ℕ} (ws : Fin (Q + 1) → M) :
    backProd x ws = ws 0 * x * backProd x (fun i ↦ ws i.succ) := by
  rw [backProd]

/-- A monoid `M` satisfies the weak-commutativity identity of arity `r` and exponent vector
`exps : Fin (r + 1) → ℕ` if `x * ys 0 * x * ... * ys (r - 1) * x = altProd x ys exps` for all
`x : M` and `ys : Fin r → M`. -/
def SatisfiesWeakCommId {M : Type*} [Monoid M] (r : ℕ) (exps : Fin (r + 1) → ℕ) : Prop :=
  ∀ (x : M) (ys : Fin r → M), altProd x ys (fun _ ↦ 1) = altProd x ys exps

/-- Definitional characterization of `SatisfiesWeakCommId`. -/
@[simp]
theorem satisfiesWeakCommId_iff {M : Type*} [Monoid M] {r : ℕ} {exps : Fin (r + 1) → ℕ} :
    SatisfiesWeakCommId (M := M) r exps ↔
      ∀ (x : M) (ys : Fin r → M), altProd x ys (fun _ ↦ 1) = altProd x ys exps := Iff.rfl

private theorem mul_backProd_eq_altProd_ones {M : Type*} [Monoid M] (x : M) :
    ∀ {r : ℕ} (ws : Fin r → M), x * backProd x ws = altProd x ws (fun _ ↦ 1)
  | 0, _ => by simp
  | _ + 1, ws => by
    simp only [backProd_succ, altProd_succ, pow_one]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (x * ws 0), mul_backProd_eq_altProd_ones]

private theorem frontProd_mul_eq_altProd_ones {M : Type*} [Monoid M] (x : M) :
    ∀ {r : ℕ} (vs : Fin r → M), frontProd x vs * x = altProd x vs (fun _ ↦ 1)
  | 0, _ => by simp
  | _ + 1, vs => by
    simp only [frontProd_succ, altProd_succ, pow_one]
    rw [mul_assoc, frontProd_mul_eq_altProd_ones]

private def mulLast {M : Type*} [Monoid M] :
    ∀ {n : ℕ}, (Fin (n + 1) → M) → M → (Fin (n + 1) → M)
  | 0, vs, z => fun _ ↦ vs 0 * z
  | _ + 1, vs, z => Fin.cons (vs 0) (mulLast (fun i ↦ vs i.succ) z)

private theorem frontProd_mulLast {M : Type*} [Monoid M] (x : M) :
    ∀ {n : ℕ} (vs : Fin (n + 1) → M) (z : M),
      frontProd x (mulLast vs z) = frontProd x vs * z
  | 0, vs, z => by simp [mulLast, mul_assoc]
  | _ + 1, vs, z => by
    conv_lhs => rw [frontProd_succ]
    conv_rhs => rw [frontProd_succ]
    simp only [mulLast, Fin.cons_zero, Fin.cons_succ]
    rw [frontProd_mulLast]
    simp only [mul_assoc]

private theorem altProd_mulLast_of_last_zero {M : Type*} [Monoid M] (x : M) :
    ∀ {n : ℕ} (vs : Fin (n + 1) → M) (z : M) (e : Fin (n + 2) → ℕ),
      e (Fin.last (n + 1)) = 0 →
      altProd x (mulLast vs z) e = altProd x vs e * z
  | 0, vs, z, e, he => by
    have h1 : e 1 = 0 := he
    simp [mulLast, h1, mul_assoc]
  | _ + 1, vs, z, e, he => by
    conv_lhs => rw [altProd_succ]
    conv_rhs => rw [altProd_succ]
    simp only [mulLast, Fin.cons_zero, Fin.cons_succ]
    rw [altProd_mulLast_of_last_zero x _ z (fun i ↦ e i.succ) he]
    simp only [mul_assoc]

private def joinL {M : Type*} [Monoid M] :
    ∀ {a b : ℕ}, (Fin (a + 1) → M) → M → (Fin (b + 1) → M) → Fin (b + 1 + (a + 1)) → M
  | 0, _, vs, u, ws => Fin.cons (vs 0 * u) ws
  | _ + 1, _, vs, u, ws => Fin.cons (vs 0) (joinL (fun i ↦ vs i.succ) u ws)

private def joinR {M : Type*} [Monoid M] :
    ∀ {a b : ℕ}, (Fin (a + 1) → M) → M → (Fin (b + 1) → M) → Fin (b + 1 + (a + 1)) → M
  | 0, _, vs, u, ws => Fin.cons (vs 0) (Fin.cons (u * ws 0) (fun i ↦ ws i.succ))
  | _ + 1, _, vs, u, ws => Fin.cons (vs 0) (joinR (fun i ↦ vs i.succ) u ws)

private theorem altProd_joinL_ones {M : Type*} [Monoid M] (x : M) :
    ∀ {a b : ℕ} (vs : Fin (a + 1) → M) (u : M) (ws : Fin (b + 1) → M),
      altProd x (joinL vs u ws) (fun _ ↦ 1) = frontProd x vs * (u * x) * backProd x ws
  | 0, _, vs, u, ws => by
    rw [altProd_succ]
    simp only [joinL, Fin.cons_zero, Fin.cons_succ, pow_one, ← mul_backProd_eq_altProd_ones]
    simp [mul_assoc]
  | _ + 1, _, vs, u, ws => by
    have ih := altProd_joinL_ones x (fun i ↦ vs i.succ) u ws
    rw [altProd_succ]
    simp only [joinL, Fin.cons_zero, Fin.cons_succ, pow_one]
    change x * vs 0 * altProd x (joinL (fun i ↦ vs i.succ) u ws) (fun _ ↦ 1) = _
    rw [ih]
    conv_rhs => rw [frontProd_succ]
    simp only [mul_assoc]

private theorem altProd_joinR_ones {M : Type*} [Monoid M] (x : M) :
    ∀ {a b : ℕ} (vs : Fin (a + 1) → M) (u : M) (ws : Fin (b + 1) → M),
      altProd x (joinR vs u ws) (fun _ ↦ 1) = frontProd x vs * (x * u) * backProd x ws
  | 0, _, vs, u, ws => by
    rw [altProd_succ]
    simp only [joinR, Fin.cons_zero, Fin.cons_succ, pow_one, ← mul_backProd_eq_altProd_ones]
    simp [mul_assoc]
  | _ + 1, _, vs, u, ws => by
    have ih := altProd_joinR_ones x (fun i ↦ vs i.succ) u ws
    rw [altProd_succ]
    simp only [joinR, Fin.cons_zero, Fin.cons_succ, pow_one]
    change x * vs 0 * altProd x (joinR (fun i ↦ vs i.succ) u ws) (fun _ ↦ 1) = _
    rw [ih]
    conv_rhs => rw [frontProd_succ]
    simp only [mul_assoc]

private theorem altProd_cast {M : Type*} [Monoid M] (x : M) {r r' : ℕ} (h : r = r')
    (ys : Fin r → M) (e : Fin (r' + 1) → ℕ) :
    altProd x ys (fun i ↦ e ⟨i.val, by omega⟩) =
      altProd x (fun i : Fin r' ↦ ys ⟨i.val, by omega⟩) e := by
  subst h
  rfl

private theorem frontProd_cast {M : Type*} [Monoid M] (x : M) {P P' : ℕ} (h : P = P')
    (vs : Fin P → M) :
    frontProd x vs = frontProd x (vs ∘ Fin.cast h.symm) := by
  subst h
  rfl

private theorem backProd_cast {M : Type*} [Monoid M] (x : M) {Q Q' : ℕ} (h : Q = Q')
    (ws : Fin Q → M) :
    backProd x ws = backProd x (ws ∘ Fin.cast h.symm) := by
  subst h
  rfl

private theorem altProd_joinL_eq_joinR_of_mid_zero {M : Type*} [Monoid M] (x : M) :
    ∀ {a b r : ℕ} (hr : b + 1 + (a + 1) = r)
      (vs : Fin (a + 1) → M) (u : M) (ws : Fin (b + 1) → M)
      (e : Fin (r + 1) → ℕ),
      e ⟨a + 1, by omega⟩ = 0 →
      altProd x (joinL vs u ws) (fun i ↦ e ⟨i.val, by omega⟩) =
        altProd x (joinR vs u ws) (fun i ↦ e ⟨i.val, by omega⟩)
  | 0, _, r, hr, vs, u, ws, e, he => by
    have he1 : e ⟨1, by omega⟩ = 0 := he
    rw [altProd_succ, altProd_succ]
    simp only [joinL, joinR, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    rw [altProd_succ, altProd_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_add, he1,
      pow_zero, one_mul, mul_assoc]
  | a + 1, b, r, hr, vs, u, ws, e, he => by
    have hr' : b + 1 + (a + 1) = r - 1 := by omega
    let e' : Fin ((r - 1) + 1) → ℕ := fun i ↦ e ⟨i.val + 1, by omega⟩
    have he' : e' ⟨a + 1, by omega⟩ = 0 := by simpa [e'] using he
    have ih := altProd_joinL_eq_joinR_of_mid_zero x hr' (fun i ↦ vs i.succ) u ws e' he'
    rw [altProd_succ, altProd_succ]
    simp only [joinL, joinR, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    exact congrArg (x ^ e ⟨0, by omega⟩ * vs 0 * ·) ih

/-- Middle-Swap Lemma: if a monoid `M` satisfies a weak-commutativity identity
`SatisfiesWeakCommId r exps` with `0 < r` and `exps i₀ = 0`, then with `P = max i₀.val 1` and
`Q = max (r - i₀.val) 1`, `x` commutes across any element `u` surrounded by `P` prefix copies
and `Q` suffix copies of `x`. -/
theorem middle_swap_of_satisfiesWeakCommId {M : Type*} [Monoid M] {r : ℕ}
    {exps : Fin (r + 1) → ℕ} (hr : 0 < r) {i₀ : Fin (r + 1)} (hi₀ : exps i₀ = 0)
    (hwc : SatisfiesWeakCommId (M := M) r exps) (x u : M)
    (vs : Fin (max i₀.val 1) → M) (ws : Fin (max (r - i₀.val) 1) → M) :
    frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws := by
  by_cases h0 : i₀.val = 0
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hP : max i₀.val 1 = 1 := by omega
    have hQ : max (r' + 1 - i₀.val) 1 = r' + 1 := by omega
    have hi0' : i₀ = 0 := Fin.ext h0
    subst hi0'
    let vs' : Fin 1 → M := vs ∘ Fin.cast hP.symm
    let ws' : Fin (r' + 1) → M := ws ∘ Fin.cast hQ.symm
    rw [frontProd_cast x hP vs, backProd_cast x hQ ws]
    change frontProd x vs' * (u * x) * backProd x ws' =
      frontProd x vs' * (x * u) * backProd x ws'
    have hvs : frontProd x vs' = x * vs' 0 := by simp [frontProd]
    rw [hvs]
    have hpull : ∀ z : M, x * z * backProd x ws' =
        z * (ws' 0 * altProd x (fun i ↦ ws' i.succ) (fun i ↦ exps i.succ)) := by
      intro z
      have h1 : x * z * backProd x ws' =
          altProd x (Fin.cons (z * ws' 0) (fun i ↦ ws' i.succ)) (fun _ ↦ 1) := by
        simp only [backProd_succ, altProd_succ, pow_one, Fin.cons_zero, Fin.cons_succ]
        rw [← mul_backProd_eq_altProd_ones]
        simp [mul_assoc]
      rw [h1, hwc]
      simp [hi₀, mul_assoc]
    calc
      x * vs' 0 * (u * x) * backProd x ws'
          = x * (vs' 0 * u) * (x * 1 * backProd x ws') := by simp [mul_assoc]
      _ = x * (vs' 0 * u) *
            (1 * (ws' 0 * altProd x (fun i ↦ ws' i.succ) (fun i ↦ exps i.succ))) := by
        rw [hpull 1]
      _ = x * vs' 0 * (u * (ws' 0 * altProd x (fun i ↦ ws' i.succ) (fun i ↦ exps i.succ))) := by
        simp [mul_assoc]
      _ = x * vs' 0 * (x * u * backProd x ws') := by rw [← hpull u]
      _ = x * vs' 0 * (x * u) * backProd x ws' := by simp [mul_assoc]
  · by_cases hr_eq : i₀.val = r
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      have hP : max i₀.val 1 = r' + 1 := by omega
      have hQ : max (r' + 1 - i₀.val) 1 = 1 := by omega
      have hi_last : i₀ = Fin.last (r' + 1) := Fin.ext hr_eq
      subst hi_last
      let vs' : Fin (r' + 1) → M := vs ∘ Fin.cast hP.symm
      let ws' : Fin 1 → M := ws ∘ Fin.cast hQ.symm
      rw [frontProd_cast x hP vs, backProd_cast x hQ ws]
      change frontProd x vs' * (u * x) * backProd x ws' =
        frontProd x vs' * (x * u) * backProd x ws'
      have hws : backProd x ws' = ws' 0 * x := by simp [backProd]
      rw [hws]
      have hpush : ∀ z : M, frontProd x vs' * z * x = altProd x vs' exps * z := by
        intro z
        rw [← frontProd_mulLast, frontProd_mul_eq_altProd_ones, hwc,
          altProd_mulLast_of_last_zero x vs' z exps hi₀]
      calc
        frontProd x vs' * (u * x) * (ws' 0 * x)
            = (frontProd x vs' * u * x) * (ws' 0 * x) := by simp [mul_assoc]
        _ = (altProd x vs' exps * u) * (ws' 0 * x) := by rw [hpush u]
        _ = (altProd x vs' exps * 1) * (u * ws' 0 * x) := by simp [mul_assoc]
        _ = (frontProd x vs' * 1 * x) * (u * ws' 0 * x) := by rw [← hpush 1]
        _ = frontProd x vs' * (x * u) * (ws' 0 * x) := by simp [mul_assoc]
    · have hi_pos : 0 < i₀.val := Nat.pos_of_ne_zero h0
      have hi_lt : i₀.val < r := lt_of_le_of_ne (Nat.le_of_lt_succ i₀.isLt) hr_eq
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hi_lt).ne'
      have hP : max i₀.val 1 = a + 1 := by omega
      have hQ : max (r - i₀.val) 1 = b + 1 := by omega
      have hr_ab : b + 1 + (a + 1) = r := by omega
      let vs' : Fin (a + 1) → M := vs ∘ Fin.cast hP.symm
      let ws' : Fin (b + 1) → M := ws ∘ Fin.cast hQ.symm
      rw [frontProd_cast x hP vs, backProd_cast x hQ ws]
      change frontProd x vs' * (u * x) * backProd x ws' =
        frontProd x vs' * (x * u) * backProd x ws'
      have hi_mid : exps ⟨a + 1, by omega⟩ = 0 := by
        have hfin : (⟨a + 1, by omega⟩ : Fin (r + 1)) = i₀ := Fin.ext ha.symm
        rw [hfin, hi₀]
      rw [← altProd_joinL_ones, ← altProd_joinR_ones]
      calc
        altProd x (joinL vs' u ws') (fun _ ↦ 1)
            = altProd x (fun i : Fin r ↦ joinL vs' u ws' ⟨i.val, by omega⟩) (fun _ ↦ 1) :=
          altProd_cast x hr_ab (joinL vs' u ws') (fun _ ↦ 1)
        _ = altProd x (fun i : Fin r ↦ joinL vs' u ws' ⟨i.val, by omega⟩) exps := hwc x _
        _ = altProd x (joinL vs' u ws') (fun i ↦ exps ⟨i.val, by omega⟩) :=
          (altProd_cast x hr_ab (joinL vs' u ws') exps).symm
        _ = altProd x (joinR vs' u ws') (fun i ↦ exps ⟨i.val, by omega⟩) :=
          altProd_joinL_eq_joinR_of_mid_zero x hr_ab vs' u ws' exps hi_mid
        _ = altProd x (fun i : Fin r ↦ joinR vs' u ws' ⟨i.val, by omega⟩) exps :=
          altProd_cast x hr_ab (joinR vs' u ws') exps
        _ = altProd x (fun i : Fin r ↦ joinR vs' u ws' ⟨i.val, by omega⟩) (fun _ ↦ 1) :=
          (hwc x _).symm
        _ = altProd x (joinR vs' u ws') (fun _ ↦ 1) :=
          (altProd_cast x hr_ab (joinR vs' u ws') (fun _ ↦ 1)).symm

/-- Monoid evaluation of a run-length block list `bl : List (B × ℕ)`. -/
def evalBlocks {M : Type*} [Monoid M] {B : Set M} (bl : List (B × ℕ)) : M :=
  (bl.map fun p ↦ (p.1 : M) ^ p.2).prod

/-- Empty block list evaluates to `1`. -/
@[simp]
theorem evalBlocks_nil {M : Type*} [Monoid M] {B : Set M} :
    evalBlocks (M := M) (B := B) [] = 1 := by
  simp [evalBlocks]

/-- Cons step for `evalBlocks`. -/
@[simp]
theorem evalBlocks_cons {M : Type*} [Monoid M] {B : Set M} (p : B × ℕ) (bl : List (B × ℕ)) :
    evalBlocks (p :: bl) = (p.1 : M) ^ p.2 * evalBlocks bl := by
  simp [evalBlocks]

/-- Append law for `evalBlocks`. -/
@[simp]
theorem evalBlocks_append {M : Type*} [Monoid M] {B : Set M} (bl₁ bl₂ : List (B × ℕ)) :
    evalBlocks (bl₁ ++ bl₂) = evalBlocks bl₁ * evalBlocks bl₂ := by
  simp [evalBlocks]

private def splitFirst {α : Type*} (p : α → Bool) : ℕ → List α → List α × List α
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | n + 1, a :: l =>
    if p a then
      let res := splitFirst p n l
      (a :: res.1, res.2)
    else
      let res := splitFirst p (n + 1) l
      (a :: res.1, res.2)

private theorem splitFirst_append {α : Type*} (p : α → Bool) :
    ∀ (n : ℕ) (l : List α), (splitFirst p n l).1 ++ (splitFirst p n l).2 = l
  | 0, _ => by simp [splitFirst]
  | _ + 1, [] => by simp [splitFirst]
  | n + 1, a :: l => by
    simp only [splitFirst]
    split_ifs
    · simp [splitFirst_append p n l]
    · simp [splitFirst_append p (n + 1) l]

private theorem splitFirst_filter_length {α : Type*} (p : α → Bool) :
    ∀ (n : ℕ) (l : List α), n ≤ (l.filter p).length → ((splitFirst p n l).1.filter p).length = n
  | 0, _, _ => by simp [splitFirst]
  | _ + 1, [], h => by simp at h
  | n + 1, a :: l, h => by
    simp only [splitFirst]
    split_ifs with ha
    · simp only [List.filter_cons, ha] at h ⊢
      exact congrArg Nat.succ (splitFirst_filter_length p n l (Nat.le_of_succ_le_succ h))
    · simp only [List.filter_cons, ha] at h ⊢
      exact splitFirst_filter_length p (n + 1) l h

private def mergeOne {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B) (bl : List (B × ℕ)) :
    List (B × ℕ) :=
  let pred : B × ℕ → Bool := fun p ↦ decide (p.1 = b)
  if (bl.filter pred).length ≤ P + Q then
    bl
  else
    let sp1 := splitFirst pred P bl
    let sp2 := splitFirst pred Q sp1.2.reverse
    let mid := sp2.2.reverse
    let midExp := ((mid.filter pred).map Prod.snd).sum
    let midRest := mid.filter fun p ↦ !pred p
    sp1.1 ++ (b, midExp) :: (midRest ++ sp2.1.reverse)

private theorem mergeOne_split_spec {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B)
    (bl : List (B × ℕ)) (hgt : ¬ (bl.filter fun p ↦ decide (p.1 = b)).length ≤ P + Q) :
    let pred : B × ℕ → Bool := fun p ↦ decide (p.1 = b)
    let sp1 := splitFirst pred P bl
    let sp2 := splitFirst pred Q sp1.2.reverse
    sp1.1 ++ (sp2.2.reverse ++ sp2.1.reverse) = bl ∧
      (sp1.1.filter pred).length = P ∧
      (sp2.1.reverse.filter pred).length = Q ∧
      0 < (sp2.2.reverse.filter pred).length := by
  intro pred sp1 sp2
  have hgt' : P + Q < (bl.filter pred).length := Nat.lt_of_not_ge hgt
  have hsplit : sp1.1 ++ (sp2.2.reverse ++ sp2.1.reverse) = bl := by
    have h2 : sp2.2.reverse ++ sp2.1.reverse = sp1.2 := by
      rw [← List.reverse_append, splitFirst_append, List.reverse_reverse]
    rw [h2, splitFirst_append]
  have hP : (sp1.1.filter pred).length = P :=
    splitFirst_filter_length pred P bl (by omega)
  have hlen : (bl.filter pred).length =
      (sp1.1.filter pred).length + (sp1.2.filter pred).length := by
    conv_lhs => rw [← splitFirst_append pred P bl]
    simp [List.filter_append, sp1]
  have hQ : (sp2.1.reverse.filter pred).length = Q := by
    rw [List.filter_reverse, List.length_reverse]
    apply splitFirst_filter_length pred Q sp1.2.reverse
    rw [List.filter_reverse, List.length_reverse]
    omega
  have hcnt : (bl.filter pred).length =
      (sp1.1.filter pred).length + (sp2.2.reverse.filter pred).length +
        (sp2.1.reverse.filter pred).length := by
    conv_lhs => rw [← hsplit]
    simp [List.filter_append, Nat.add_assoc]
  exact ⟨hsplit, hP, hQ, by omega⟩

/-- Run-length block normalization of a word `l : List B` with respect to alphabet list `bs`
and middle-swap thresholds `P, Q`. -/
def normBlocks {B : Type*} [DecidableEq B] (P Q : ℕ) (bs : List B) (l : List B) :
    List (B × ℕ) :=
  bs.foldl (fun acc b ↦ mergeOne P Q b acc) (l.map fun b ↦ (b, 1))

private theorem frontProd_mul_right {M : Type*} [Monoid M] (x : M) :
    ∀ {P : ℕ} (a z : M) (vs : Fin P → M),
      ∃ (a' : M) (vs' : Fin P → M), a * frontProd x vs * z = a' * frontProd x vs'
  | 0, a, z, _ => ⟨a * z, Fin.elim0, by simp⟩
  | _ + 1, a, z, vs => ⟨a, mulLast vs z, by rw [mul_assoc, frontProd_mulLast]⟩

private theorem mul_left_backProd {M : Type*} [Monoid M] (x : M) :
    ∀ {Q : ℕ} (z c : M) (ws : Fin Q → M),
      ∃ (ws' : Fin Q → M) (c' : M), z * (backProd x ws * c) = backProd x ws' * c'
  | 0, z, c, _ => ⟨Fin.elim0, z * c, by simp⟩
  | _ + 1, z, c, ws =>
    ⟨Fin.cons (z * ws 0) (fun i ↦ ws i.succ), c, by simp [mul_assoc]⟩

private theorem middle_swap_pow {M : Type*} [Monoid M] {P Q : ℕ}
    (hswap : ∀ (x u : M) (vs : Fin P → M) (ws : Fin Q → M),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws)
    (x u : M) (vs : Fin P → M) (ws : Fin Q → M) :
    ∀ k : ℕ, frontProd x vs * (u * x ^ k) * backProd x ws =
      frontProd x vs * (x ^ k * u) * backProd x ws
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ']
    obtain ⟨ws₁, c₁, h₁⟩ := mul_left_backProd x (x ^ k) (1 : M) ws
    have hstep1 : frontProd x vs * (u * (x * x ^ k)) * backProd x ws =
        frontProd x vs * (x * u) * (x ^ k * backProd x ws) := by
      calc
        frontProd x vs * (u * (x * x ^ k)) * backProd x ws
            = frontProd x vs * (u * x) * (x ^ k * (backProd x ws * 1)) := by simp [mul_assoc]
        _ = frontProd x vs * (u * x) * (backProd x ws₁ * c₁) := by rw [h₁]
        _ = (frontProd x vs * (u * x) * backProd x ws₁) * c₁ := by simp [mul_assoc]
        _ = (frontProd x vs * (x * u) * backProd x ws₁) * c₁ := by rw [hswap x u vs ws₁]
        _ = frontProd x vs * (x * u) * (backProd x ws₁ * c₁) := by simp [mul_assoc]
        _ = frontProd x vs * (x * u) * (x ^ k * (backProd x ws * 1)) := by rw [← h₁]
        _ = frontProd x vs * (x * u) * (x ^ k * backProd x ws) := by simp [mul_assoc]
    obtain ⟨a₂, vs₂, h₂⟩ := frontProd_mul_right x (1 : M) x vs
    rw [hstep1]
    calc
      frontProd x vs * (x * u) * (x ^ k * backProd x ws)
          = (1 * frontProd x vs * x) * (u * x ^ k) * backProd x ws := by simp [mul_assoc]
      _ = a₂ * (frontProd x vs₂ * (u * x ^ k) * backProd x ws) := by rw [h₂]; simp [mul_assoc]
      _ = a₂ * (frontProd x vs₂ * (x ^ k * u) * backProd x ws) := by
        rw [middle_swap_pow hswap x u vs₂ ws k]
      _ = (a₂ * frontProd x vs₂) * (x ^ k * u) * backProd x ws := by simp [mul_assoc]
      _ = (1 * frontProd x vs * x) * (x ^ k * u) * backProd x ws := by rw [← h₂]
      _ = frontProd x vs * (x * x ^ k * u) * backProd x ws := by simp [mul_assoc]

private theorem exists_frontProd_of_count_ge {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    (b : B) : ∀ {P : ℕ} (bl : List (B × ℕ)),
      (∀ p ∈ bl, 1 ≤ p.2) →
      P ≤ (bl.filter fun p ↦ decide (p.1 = b)).length →
      ∃ (a : M) (vs : Fin P → M), evalBlocks bl = a * frontProd (b : M) vs
  | 0, bl, _, _ => ⟨evalBlocks bl, Fin.elim0, by simp⟩
  | _ + 1, [], _, h => by simp at h
  | P + 1, (b', e) :: bl', hpos, hcnt => by
    have hpos' : ∀ p ∈ bl', 1 ≤ p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
    by_cases hb : b' = b
    · subst hb
      have he : 1 ≤ e := hpos (b', e) List.mem_cons_self
      simp only [List.filter_cons, decide_true] at hcnt
      obtain ⟨a', vs', ha'⟩ :=
        exists_frontProd_of_count_ge b' bl' hpos' (Nat.le_of_succ_le_succ hcnt)
      refine ⟨(b' : M) ^ (e - 1), Fin.cons a' vs', ?_⟩
      simp only [evalBlocks_cons, frontProd_succ, Fin.cons_zero, Fin.cons_succ]
      have hpow : (b' : M) ^ e = (b' : M) ^ (e - 1) * (b' : M) := by
        rw [← pow_succ (b' : M) (e - 1), Nat.sub_add_cancel he]
      rw [ha', hpow]
      simp [mul_assoc]
    · simp only [List.filter_cons, decide_eq_false hb] at hcnt
      obtain ⟨a', vs', ha'⟩ := exists_frontProd_of_count_ge b bl' hpos' hcnt
      refine ⟨(b' : M) ^ e * a', vs', ?_⟩
      simp only [evalBlocks_cons, ha', mul_assoc]

private theorem exists_backProd_of_count_ge {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    (b : B) : ∀ {Q : ℕ} (bl : List (B × ℕ)),
      (∀ p ∈ bl, 1 ≤ p.2) →
      Q ≤ (bl.filter fun p ↦ decide (p.1 = b)).length →
      ∃ (ws : Fin Q → M) (c : M), evalBlocks bl = backProd (b : M) ws * c
  | 0, bl, _, _ => ⟨Fin.elim0, evalBlocks bl, by simp⟩
  | _ + 1, [], _, h => by simp at h
  | Q + 1, (b', e) :: bl', hpos, hcnt => by
    have hpos' : ∀ p ∈ bl', 1 ≤ p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
    by_cases hb : b' = b
    · subst hb
      have he : 1 ≤ e := hpos (b', e) List.mem_cons_self
      simp only [List.filter_cons, decide_true] at hcnt
      obtain ⟨ws', c', hc'⟩ :=
        exists_backProd_of_count_ge b' bl' hpos' (Nat.le_of_succ_le_succ hcnt)
      refine ⟨Fin.cons ((b' : M) ^ (e - 1)) ws', c', ?_⟩
      simp only [evalBlocks_cons, backProd_succ, Fin.cons_zero, Fin.cons_succ]
      have hpow : (b' : M) ^ e = (b' : M) ^ (e - 1) * (b' : M) := by
        rw [← pow_succ (b' : M) (e - 1), Nat.sub_add_cancel he]
      rw [hc', hpow]
      simp [mul_assoc]
    · simp only [List.filter_cons, decide_eq_false hb] at hcnt
      obtain ⟨ws', c', hc'⟩ := exists_backProd_of_count_ge b bl' hpos' hcnt
      refine ⟨Fin.cons ((b' : M) ^ e * ws' 0) (fun i ↦ ws' i.succ), c', ?_⟩
      simp only [evalBlocks_cons, backProd_succ, Fin.cons_zero, Fin.cons_succ, hc']
      simp [mul_assoc]

private theorem eval_mid_gather {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    {P Q : ℕ} (hswap : ∀ (x u : M) (vs : Fin P → M) (ws : Fin Q → M),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws)
    (b : B) : ∀ (mid : List (B × ℕ)) (a c : M) (vs : Fin P → M) (ws : Fin Q → M),
      a * frontProd (b : M) vs * evalBlocks mid * backProd (b : M) ws * c =
      a * frontProd (b : M) vs *
        ((b : M) ^ ((mid.filter fun p ↦ decide (p.1 = b)).map Prod.snd).sum *
          evalBlocks (mid.filter fun p ↦ !decide (p.1 = b))) *
        backProd (b : M) ws * c
  | [], _, _, _, _ => by simp
  | (b', e) :: m', a, c, vs, ws => by
    by_cases hb : b' = b
    · subst hb
      obtain ⟨a₁, vs₁, h₁⟩ := frontProd_mul_right (b' : M) a ((b' : M) ^ e) vs
      have ih := eval_mid_gather hswap b' m' a₁ c vs₁ ws
      have hfil : (((b', e) :: m').filter fun p ↦ decide (p.1 = b')) =
          (b', e) :: m'.filter (fun p ↦ decide (p.1 = b')) := by simp
      have hnfil : (((b', e) :: m').filter fun p ↦ !decide (p.1 = b')) =
          m'.filter (fun p ↦ !decide (p.1 = b')) := by simp
      rw [hfil, hnfil]
      simp only [evalBlocks_cons, List.map_cons, List.sum_cons, pow_add]
      calc
        a * frontProd (b' : M) vs * ((b' : M) ^ e * evalBlocks m') * backProd (b' : M) ws * c
            = (a * frontProd (b' : M) vs * (b' : M) ^ e) *
                evalBlocks m' * backProd (b' : M) ws * c := by simp [mul_assoc]
        _ = a₁ * frontProd (b' : M) vs₁ * evalBlocks m' * backProd (b' : M) ws * c := by rw [h₁]
        _ = a₁ * frontProd (b' : M) vs₁ *
              ((b' : M) ^ ((m'.filter fun p ↦ decide (p.1 = b')).map Prod.snd).sum *
                evalBlocks (m'.filter fun p ↦ !decide (p.1 = b'))) *
              backProd (b' : M) ws * c := ih
        _ = (a * frontProd (b' : M) vs * (b' : M) ^ e) *
              ((b' : M) ^ ((m'.filter fun p ↦ decide (p.1 = b')).map Prod.snd).sum *
                evalBlocks (m'.filter fun p ↦ !decide (p.1 = b'))) *
              backProd (b' : M) ws * c := by rw [← h₁]
        _ = a * frontProd (b' : M) vs *
              ((b' : M) ^ e * (b' : M) ^ ((m'.filter fun p ↦ decide (p.1 = b')).map Prod.snd).sum *
                evalBlocks (m'.filter fun p ↦ !decide (p.1 = b'))) *
              backProd (b' : M) ws * c := by simp [mul_assoc]
    · obtain ⟨a₁, vs₁, h₁⟩ := frontProd_mul_right (b : M) a ((b' : M) ^ e) vs
      have ih := eval_mid_gather hswap b m' a₁ c vs₁ ws
      set k := ((m'.filter fun p ↦ decide (p.1 = b)).map Prod.snd).sum
      set rest := evalBlocks (m'.filter fun p ↦ !decide (p.1 = b))
      obtain ⟨ws₂, c₂, h₂⟩ := mul_left_backProd (b : M) rest c ws
      have hfil : (((b', e) :: m').filter fun p ↦ decide (p.1 = b)) =
          m'.filter (fun p ↦ decide (p.1 = b)) := by simp [hb]
      have hnfil : (((b', e) :: m').filter fun p ↦ !decide (p.1 = b)) =
          (b', e) :: m'.filter (fun p ↦ !decide (p.1 = b)) := by simp [hb]
      rw [hfil, hnfil]
      simp only [evalBlocks_cons]
      calc
        a * frontProd (b : M) vs * ((b' : M) ^ e * evalBlocks m') * backProd (b : M) ws * c
            = (a * frontProd (b : M) vs * (b' : M) ^ e) *
                evalBlocks m' * backProd (b : M) ws * c := by simp [mul_assoc]
        _ = a₁ * frontProd (b : M) vs₁ * evalBlocks m' * backProd (b : M) ws * c := by rw [h₁]
        _ = a₁ * frontProd (b : M) vs₁ * ((b : M) ^ k * rest) * backProd (b : M) ws * c := ih
        _ = (a * frontProd (b : M) vs * (b' : M) ^ e) * ((b : M) ^ k * rest) *
              backProd (b : M) ws * c := by rw [← h₁]
        _ = a * (frontProd (b : M) vs * ((b' : M) ^ e * (b : M) ^ k) *
              (rest * (backProd (b : M) ws * c))) := by simp [mul_assoc]
        _ = a * (frontProd (b : M) vs * ((b' : M) ^ e * (b : M) ^ k) *
              (backProd (b : M) ws₂ * c₂)) := by rw [h₂]
        _ = a * (frontProd (b : M) vs * ((b' : M) ^ e * (b : M) ^ k) *
              backProd (b : M) ws₂ * c₂) := by simp [mul_assoc]
        _ = a * (frontProd (b : M) vs * ((b : M) ^ k * (b' : M) ^ e) *
              backProd (b : M) ws₂ * c₂) := by
          rw [middle_swap_pow hswap (b : M) ((b' : M) ^ e) vs ws₂ k]
        _ = a * (frontProd (b : M) vs * ((b : M) ^ k * (b' : M) ^ e) *
              (backProd (b : M) ws₂ * c₂)) := by simp [mul_assoc]
        _ = a * (frontProd (b : M) vs * ((b : M) ^ k * (b' : M) ^ e) *
              (rest * (backProd (b : M) ws * c))) := by rw [← h₂]
        _ = a * frontProd (b : M) vs * ((b : M) ^ k * ((b' : M) ^ e * rest)) *
              backProd (b : M) ws * c := by simp [mul_assoc]

private theorem mergeOne_elim {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B)
    (bl : List (B × ℕ)) {p : List (B × ℕ) → Prop}
    (hle : (bl.filter fun q ↦ decide (q.1 = b)).length ≤ P + Q → p bl)
    (hgt : ∀ (pre mid suf : List (B × ℕ)),
      pre ++ (mid ++ suf) = bl →
      (pre.filter fun q ↦ decide (q.1 = b)).length = P →
      (suf.filter fun q ↦ decide (q.1 = b)).length = Q →
      0 < (mid.filter fun q ↦ decide (q.1 = b)).length →
      p (pre ++ (b, ((mid.filter fun q ↦ decide (q.1 = b)).map Prod.snd).sum) ::
        ((mid.filter fun q ↦ !decide (q.1 = b)) ++ suf))) :
    p (mergeOne P Q b bl) := by
  unfold mergeOne
  dsimp only
  split_ifs with h
  · exact hle h
  · obtain ⟨hsplit, hP, hQ, hmid⟩ := mergeOne_split_spec P Q b bl h
    exact hgt _ _ _ hsplit hP hQ hmid

private theorem mergeOne_pos {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B)
    (bl : List (B × ℕ)) (hpos : ∀ p ∈ bl, 1 ≤ p.2) :
    ∀ p ∈ mergeOne P Q b bl, 1 ≤ p.2 := by
  refine mergeOne_elim (p := fun l ↦ ∀ p ∈ l, 1 ≤ p.2) P Q b bl (fun _ ↦ hpos)
    fun pre mid suf hsplit _ _ hmid_pos ↦ ?_
  have hpre_sub : ∀ p ∈ pre, p ∈ bl := fun p hp ↦ hsplit ▸ List.mem_append_left _ hp
  have hmid_sub : ∀ p ∈ mid, p ∈ bl := fun p hp ↦
    hsplit ▸ List.mem_append_right _ (List.mem_append_left _ hp)
  have hsuf_sub : ∀ p ∈ suf, p ∈ bl := fun p hp ↦
    hsplit ▸ List.mem_append_right _ (List.mem_append_right _ hp)
  intro p hp
  simp only [List.mem_append, List.mem_cons] at hp
  rcases hp with hp | rfl | hp | hp
  · exact hpos p (hpre_sub p hp)
  · obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hmid_pos
    have h1 : 1 ≤ q.2 := hpos q (hmid_sub q (List.mem_filter.mp hq).1)
    have hle_sum : ∀ {x : ℕ} {xs : List ℕ}, x ∈ xs → x ≤ xs.sum := by
      intro x xs hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_add_right _ _
        · exact (ih hx').trans (Nat.le_add_left _ _)
    exact h1.trans (hle_sum (List.mem_map_of_mem hq))
  · exact hpos p (hmid_sub p (List.mem_filter.mp hp).1)
  · exact hpos p (hsuf_sub p hp)

private theorem evalBlocks_mergeOne {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    {P Q : ℕ} (hswap : ∀ (x u : M) (vs : Fin P → M) (ws : Fin Q → M),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws)
    (b : B) (bl : List (B × ℕ)) (hpos : ∀ p ∈ bl, 1 ≤ p.2) :
    evalBlocks (mergeOne P Q b bl) = evalBlocks bl := by
  refine mergeOne_elim (p := fun l ↦ evalBlocks l = evalBlocks bl) P Q b bl (fun _ ↦ rfl)
    fun pre mid suf hsplit hP hQ _ ↦ ?_
  have hpre_pos : ∀ p ∈ pre, 1 ≤ p.2 := fun p hp ↦ hpos p (hsplit ▸ List.mem_append_left _ hp)
  have hsuf_pos : ∀ p ∈ suf, 1 ≤ p.2 := fun p hp ↦
    hpos p (hsplit ▸ List.mem_append_right _ (List.mem_append_right _ hp))
  obtain ⟨a, vs, ha⟩ := exists_frontProd_of_count_ge b pre hpre_pos hP.ge
  obtain ⟨ws, c, hc⟩ := exists_backProd_of_count_ge b suf hsuf_pos hQ.ge
  conv_rhs => rw [← hsplit]
  simp only [evalBlocks_append, evalBlocks_cons]
  rw [ha, hc]
  have hmid := eval_mid_gather hswap b mid a c vs ws
  simpa [mul_assoc] using hmid.symm

private theorem mergeOne_count_self {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B)
    (bl : List (B × ℕ)) :
    ((mergeOne P Q b bl).filter fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1 := by
  refine mergeOne_elim
      (p := fun l ↦ (l.filter fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1)
      P Q b bl (fun h ↦ by omega) fun pre mid suf _ hP hQ _ ↦ ?_
  let pred : B × ℕ → Bool := fun p ↦ decide (p.1 = b)
  have hrest : ((mid.filter fun p ↦ !pred p).filter pred).length = 0 := by
    rw [List.filter_filter]
    have hfalse : (fun a ↦ pred a && !pred a) = fun _ ↦ false := by
      funext p; cases pred p <;> rfl
    rw [hfalse, List.filter_false, List.length_nil]
  have hcons : ((b, ((mid.filter pred).map Prod.snd).sum) ::
      (mid.filter (fun p ↦ !pred p) ++ suf)).filter pred =
      (b, ((mid.filter pred).map Prod.snd).sum) ::
      (mid.filter (fun p ↦ !pred p) ++ suf).filter pred := by
    simp [pred]
  change ((pre ++ (b, ((mid.filter pred).map Prod.snd).sum) ::
      (mid.filter (fun p ↦ !pred p) ++ suf)).filter pred).length ≤ P + Q + 1
  rw [List.filter_append, hcons, List.filter_append]
  simp only [List.length_append, List.length_cons, hrest]
  change (pre.filter pred).length = P at hP
  change (suf.filter pred).length = Q at hQ
  omega

private theorem mergeOne_count_ne {B : Type*} [DecidableEq B] (P Q : ℕ) {b b' : B}
    (hne : b' ≠ b) (bl : List (B × ℕ)) :
    ((mergeOne P Q b bl).filter fun p ↦ decide (p.1 = b')).length =
      (bl.filter fun p ↦ decide (p.1 = b')).length := by
  refine mergeOne_elim
      (p := fun l ↦ (l.filter fun p ↦ decide (p.1 = b')).length =
        (bl.filter fun p ↦ decide (p.1 = b')).length)
      P Q b bl (fun _ ↦ rfl) fun pre mid suf hsplit _ _ _ ↦ ?_
  let pred : B × ℕ → Bool := fun p ↦ decide (p.1 = b)
  let pred' : B × ℕ → Bool := fun p ↦ decide (p.1 = b')
  have hmid_eq : (mid.filter fun p ↦ !pred p).filter pred' = mid.filter pred' := by
    rw [List.filter_filter]
    congr 1
    funext p
    by_cases hp : p.1 = b'
    · simp [pred, pred', hp, hne]
    · simp [pred', hp]
  have hcons : ((b, ((mid.filter pred).map Prod.snd).sum) ::
      (mid.filter (fun p ↦ !pred p) ++ suf)).filter pred' =
      (mid.filter (fun p ↦ !pred p) ++ suf).filter pred' := by
    simp only [List.filter_cons, pred', decide_eq_false hne.symm, Bool.false_eq_true, ↓reduceIte]
  change ((pre ++ (b, ((mid.filter pred).map Prod.snd).sum) ::
      (mid.filter (fun p ↦ !pred p) ++ suf)).filter pred').length = (bl.filter pred').length
  conv_rhs => rw [← hsplit]
  rw [List.filter_append, hcons, List.filter_append, List.filter_append, List.filter_append,
    hmid_eq]

private theorem mergeOne_mem_fst {B : Type*} [DecidableEq B] (P Q : ℕ) (b : B)
    (bl : List (B × ℕ)) (S : Set B) (hS : ∀ p ∈ bl, p.1 ∈ S) (hb : b ∈ S) :
    ∀ p ∈ mergeOne P Q b bl, p.1 ∈ S := by
  refine mergeOne_elim (p := fun l ↦ ∀ p ∈ l, p.1 ∈ S) P Q b bl (fun _ ↦ hS)
    fun pre mid suf hsplit _ _ _ ↦ ?_
  intro p hp
  simp only [List.mem_append, List.mem_cons] at hp
  rcases hp with hp | rfl | hp | hp
  · exact hS p (hsplit ▸ List.mem_append_left _ hp)
  · exact hb
  · exact hS p (hsplit ▸ List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.mp hp).1))
  · exact hS p (hsplit ▸ List.mem_append_right _ (List.mem_append_right _ hp))

private theorem foldl_mergeOne_props {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    {P Q : ℕ} (hswap : ∀ (x u : M) (vs : Fin P → M) (ws : Fin Q → M),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws) :
    ∀ (bs : List B) (bl : List (B × ℕ)),
      (∀ p ∈ bl, 1 ≤ p.2) →
      (∀ p ∈ bs.foldl (fun acc b ↦ mergeOne P Q b acc) bl, 1 ≤ p.2) ∧
      evalBlocks (bs.foldl (fun acc b ↦ mergeOne P Q b acc) bl) = evalBlocks bl ∧
      (∀ b ∈ bs, ((bs.foldl (fun acc b ↦ mergeOne P Q b acc) bl).filter
        fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1) ∧
      (∀ b, b ∉ bs → ((bs.foldl (fun acc b ↦ mergeOne P Q b acc) bl).filter
        fun p ↦ decide (p.1 = b)).length = (bl.filter fun p ↦ decide (p.1 = b)).length)
  | [], bl, hpos => ⟨hpos, rfl, (fun _ h ↦ nomatch h), fun _ _ ↦ rfl⟩
  | b :: bs', bl, hpos => by
    have hpos1 := mergeOne_pos P Q b bl hpos
    have hev1 := evalBlocks_mergeOne hswap b bl hpos
    obtain ⟨hpos2, hev2, hcnt_in, hcnt_out⟩ :=
      foldl_mergeOne_props hswap bs' (mergeOne P Q b bl) hpos1
    refine ⟨hpos2, hev2.trans hev1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · by_cases hmem : x ∈ bs'
        · exact hcnt_in x hmem
        · change (List.filter (fun p ↦ decide (p.1 = x))
            (bs'.foldl (fun acc b ↦ mergeOne P Q b acc) (mergeOne P Q x bl))).length ≤ P + Q + 1
          rw [hcnt_out x hmem]
          exact mergeOne_count_self P Q x bl
      · exact hcnt_in x hx'
    · intro x hx
      have hne : x ≠ b := fun h ↦ hx (List.mem_cons.mpr (Or.inl h))
      have hnot : x ∉ bs' := fun h ↦ hx (List.mem_cons.mpr (Or.inr h))
      change (List.filter (fun p ↦ decide (p.1 = x))
          (bs'.foldl (fun acc b ↦ mergeOne P Q b acc) (mergeOne P Q b bl))).length = _
      rw [hcnt_out x hnot, mergeOne_count_ne P Q hne bl]

private theorem length_le_sum_filter_counts {α : Type*} [DecidableEq α] :
    ∀ (bs : List α) (l : List (α × ℕ)),
      (∀ p ∈ l, p.1 ∈ bs) →
      l.length ≤ (bs.map fun b ↦ (l.filter fun p ↦ decide (p.1 = b)).length).sum
  | [], l, hall => by
    cases l with
    | nil => simp
    | cons p _ => exact False.elim (List.not_mem_nil (hall p List.mem_cons_self))
  | b :: bs', l, hall => by
    have hpart : l.length = (l.filter fun p ↦ decide (p.1 = b)).length +
        (l.filter fun p ↦ !decide (p.1 = b)).length := by
      clear hall
      induction l with
      | nil => simp
      | cons p t ih =>
        by_cases hp : p.1 = b
        · simp [hp]; omega
        · simp [hp]; omega
    have hsub : ∀ p ∈ l.filter (fun p ↦ !decide (p.1 = b)), p.1 ∈ bs' := by
      intro p hp
      have ⟨hmem, hne⟩ := List.mem_filter.mp hp
      rcases List.mem_cons.mp (hall p hmem) with heq | hin
      · simp [heq] at hne
      · exact hin
    have ih := length_le_sum_filter_counts bs' (l.filter fun p ↦ !decide (p.1 = b)) hsub
    have hmono : (bs'.map fun x ↦ ((l.filter fun p ↦ !decide (p.1 = b)).filter
        fun p ↦ decide (p.1 = x)).length).sum ≤
        (bs'.map fun x ↦ (l.filter fun p ↦ decide (p.1 = x)).length).sum := by
      clear ih hpart hsub hall
      induction bs' with
      | nil => simp
      | cons x xs ihxs =>
        simp only [List.map_cons, List.sum_cons]
        have hle : ((l.filter fun p ↦ !decide (p.1 = b)).filter
            fun p ↦ decide (p.1 = x)).length ≤ (l.filter fun p ↦ decide (p.1 = x)).length := by
          clear ihxs
          rw [List.filter_filter]
          induction l with
          | nil => simp
          | cons p t iht =>
            simp only [List.filter_cons]
            cases decide (p.1 = x) <;> cases decide (p.1 = b) <;> simp <;> omega
        omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Run-length block normalization preserves evaluation under the middle-swap law. -/
theorem evalBlocks_normBlocks {M : Type*} [Monoid M] {B : Set M} [DecidableEq B]
    {P Q : ℕ} (hswap : ∀ (x u : M) (vs : Fin P → M) (ws : Fin Q → M),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws)
    (bs : List B) (l : List B) :
    evalBlocks (normBlocks P Q bs l) = (l.map Subtype.val).prod := by
  have hpos : ∀ p ∈ l.map (fun b ↦ (b, 1)), 1 ≤ p.2 := by
    rintro p hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact le_rfl
  have hev := (foldl_mergeOne_props hswap bs (l.map fun b ↦ (b, 1)) hpos).2.1
  rw [normBlocks, hev]
  clear hpos hev
  induction l with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, evalBlocks_cons, pow_one, List.prod_cons, ih]

/-- Run-length block normalization bounds the number of blocks by `bs.length * (P + Q + 1)`. -/
theorem length_normBlocks_le {B : Type*} [DecidableEq B] (P Q : ℕ) (bs l : List B)
    (hmem : ∀ b ∈ l, b ∈ bs) :
    (normBlocks P Q bs l).length ≤ bs.length * (P + Q + 1) := by
  let S : Set B := {b | b ∈ bs}
  have hfold_mem : ∀ (cs : List B) (bl : List (B × ℕ)),
      (∀ b ∈ cs, b ∈ S) → (∀ p ∈ bl, p.1 ∈ S) →
      ∀ p ∈ cs.foldl (fun acc b ↦ mergeOne P Q b acc) bl, p.1 ∈ S := by
    intro cs
    induction cs with
    | nil => intro _ _ hbl; exact hbl
    | cons c cs' ih =>
      intro bl hcs hbl
      exact ih _ (fun b hb ↦ hcs b (List.mem_cons_of_mem _ hb))
        (mergeOne_mem_fst P Q c bl S hbl (hcs c List.mem_cons_self))
  have hall : ∀ p ∈ normBlocks P Q bs l, p.1 ∈ bs := by
    apply hfold_mem bs (l.map fun b ↦ (b, 1)) (fun b hb ↦ hb)
    rintro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact hmem b hb
  have hcnt : ∀ b ∈ bs,
      ((normBlocks P Q bs l).filter fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1 := by
    have hfold_cnt : ∀ (cs : List B) (bl : List (B × ℕ)),
        (∀ b ∈ cs, ((cs.foldl (fun acc b ↦ mergeOne P Q b acc) bl).filter
          fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1) ∧
        (∀ b, b ∉ cs → ((cs.foldl (fun acc b ↦ mergeOne P Q b acc) bl).filter
          fun p ↦ decide (p.1 = b)).length = (bl.filter fun p ↦ decide (p.1 = b)).length) := by
      intro cs
      induction cs with
      | nil => intro _; exact ⟨(fun _ h ↦ nomatch h), fun _ _ ↦ rfl⟩
      | cons c cs' ih =>
        intro bl
        obtain ⟨hin, hout⟩ := ih (mergeOne P Q c bl)
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · by_cases hx'' : x ∈ cs'
            · exact hin x hx''
            · change (List.filter (fun p ↦ decide (p.1 = x))
                (cs'.foldl (fun acc b ↦ mergeOne P Q b acc) (mergeOne P Q x bl))).length ≤
                P + Q + 1
              rw [hout x hx'']
              exact mergeOne_count_self P Q x bl
          · exact hin x hx'
        · intro x hx
          have hne : x ≠ c := fun h ↦ hx (List.mem_cons.mpr (Or.inl h))
          have hnot : x ∉ cs' := fun h ↦ hx (List.mem_cons.mpr (Or.inr h))
          change (List.filter (fun p ↦ decide (p.1 = x))
              (cs'.foldl (fun acc b ↦ mergeOne P Q b acc) (mergeOne P Q c bl))).length = _
          rw [hout x hnot, mergeOne_count_ne P Q hne bl]
    exact (hfold_cnt bs (l.map fun b ↦ (b, 1))).1
  have hsum : ∀ cs : List B, (∀ b ∈ cs,
      ((normBlocks P Q bs l).filter fun p ↦ decide (p.1 = b)).length ≤ P + Q + 1) →
      (cs.map fun b ↦ ((normBlocks P Q bs l).filter fun p ↦ decide (p.1 = b)).length).sum ≤
        cs.length * (P + Q + 1) := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons b cs' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hcs b List.mem_cons_self
      have h2 := ih (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
      omega
  exact (length_le_sum_filter_counts bs (normBlocks P Q bs l) hall).trans (hsum bs hcnt)

/-- Knotted modular order on `ℕ`: `knottedOrd hi lo a b` holds when `a = b` or `lo ≤ a`,
`hi ≤ b`, `a < b`, and `a ≡ b (mod hi - lo)`. -/
def knottedOrd (hi lo a b : ℕ) : Prop :=
  a = b ∨ (lo ≤ a ∧ hi ≤ b ∧ a < b ∧ a % (hi - lo) = b % (hi - lo))

/-- Definitional characterization of `knottedOrd`. -/
@[simp]
theorem knottedOrd_iff {hi lo a b : ℕ} :
    knottedOrd hi lo a b ↔
      a = b ∨ (lo ≤ a ∧ hi ≤ b ∧ a < b ∧ a % (hi - lo) = b % (hi - lo)) := Iff.rfl

/-- Whenever `lo < hi`, `knottedOrd hi lo` is a well-quasi-order on `ℕ`. -/
theorem wellQuasiOrdered_knottedOrd {lo hi : ℕ} (h : lo < hi) :
    WellQuasiOrdered (knottedOrd hi lo) := by
  intro f
  by_cases hdup : ∃ i j : ℕ, i < j ∧ f i = f j
  · obtain ⟨i, j, hij, heq⟩ := hdup
    exact ⟨i, j, hij, Or.inl heq⟩
  · have hinj : Function.Injective f := by
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdup ⟨i, j, hlt, heq⟩
      · exact hdup ⟨j, i, hgt, heq.symm⟩
    have hfin : (f ⁻¹' Set.Iio hi).Finite :=
      (Set.finite_lt_nat hi).preimage hinj.injOn
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N, hi ≤ f k := by
      obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨M + 1, fun k hk ↦ ?_⟩
      by_contra hlt
      have hmem : k ∈ f ⁻¹' Set.Iio hi := Nat.lt_of_not_ge hlt
      have : k ≤ M := hM hmem
      omega
    have hd : 0 < hi - lo := Nat.sub_pos_of_lt h
    let g : ℕ → Fin (hi - lo) × ℕ := fun k ↦ (⟨f (N + k) % (hi - lo), Nat.mod_lt _ hd⟩, f (N + k))
    obtain ⟨i, j, hij, hmod, hle⟩ := Order.exists_lt_fst_eq_and_snd_le_of_finite g
    have hij' : N + i < N + j := Nat.add_lt_add_left hij N
    have hlt : f (N + i) < f (N + j) :=
      lt_of_le_of_ne hle fun heq ↦ hij'.ne (hinj heq)
    have hmod' : f (N + i) % (hi - lo) = f (N + j) % (hi - lo) := congrArg Fin.val hmod
    have hlo : lo ≤ f (N + i) := le_trans h.le (hN (N + i) (Nat.le_add_right N i))
    have hhi : hi ≤ f (N + j) := hN (N + j) (Nat.le_add_right N j)
    exact ⟨N + i, N + j, hij', Or.inr ⟨hlo, hhi, hlt, hmod'⟩⟩

private theorem dvd_sub_of_mod_eq {d a b : ℕ} (hd : 0 < d) (hab : a ≤ b) (hmod : a % d = b % d) :
    d ∣ (b - a) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (a + (b - a)) % d = a % d := by rw [Nat.add_sub_of_le hab, hmod]
  rw [Nat.add_mod] at h1
  have hlt1 : a % d < d := Nat.mod_lt a hd
  have hlt2 : (b - a) % d < d := Nat.mod_lt (b - a) hd
  have hsum : a % d + (b - a) % d < 2 * d := by omega
  rcases Nat.lt_or_ge (a % d + (b - a) % d) d with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have hsub : a % d + (b - a) % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at h1; omega

private theorem pow_le_pow_of_knottedOrd_contr {A : Type*} [ResiduatedLattice A]
    {n m : ℕ} (hnm : n < m) (hkn : ∀ x : A, x ^ n ≤ x ^ m) (x : A) {a b : ℕ}
    (h : knottedOrd m n a b) : x ^ a ≤ x ^ b := by
  rcases h with rfl | ⟨hna, _, hab, hmod⟩
  · exact le_rfl
  · obtain ⟨k, hk⟩ := dvd_sub_of_mod_eq (Nat.sub_pos_of_lt hnm) hab.le hmod
    have hba : b = a + (m - n) * k := by omega
    rw [hba]
    clear hba hk hmod hab
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a + (m - n) * k = (a - n + (m - n) * k) + n := by omega
      have h2 : a + (m - n) * (k + 1) = (a - n + (m - n) * k) + m := by
        rw [Nat.mul_succ]; omega
      calc
        x ^ a ≤ x ^ (a + (m - n) * k) := ih
        _ = x ^ (a - n + (m - n) * k) * x ^ n := by rw [h1, pow_add]
        _ ≤ x ^ (a - n + (m - n) * k) * x ^ m := mul_le_mul_left (hkn x) _
        _ = x ^ (a + (m - n) * (k + 1)) := by rw [← pow_add, h2]

private theorem pow_le_pow_of_knottedOrd_weak {A : Type*} [ResiduatedLattice A]
    {n m : ℕ} (hmn : m < n) (hkn : ∀ x : A, x ^ n ≤ x ^ m) (x : A) {a b : ℕ}
    (h : knottedOrd n m a b) : x ^ b ≤ x ^ a := by
  rcases h with rfl | ⟨hma, _, hab, hmod⟩
  · exact le_rfl
  · obtain ⟨k, hk⟩ := dvd_sub_of_mod_eq (Nat.sub_pos_of_lt hmn) hab.le hmod
    have hba : b = a + (n - m) * k := by omega
    rw [hba]
    clear hba hk hmod hab
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : a + (n - m) * (k + 1) = (a - m + (n - m) * k) + n := by
        rw [Nat.mul_succ]; omega
      have h2 : a + (n - m) * k = (a - m + (n - m) * k) + m := by omega
      calc
        x ^ (a + (n - m) * (k + 1))
            = x ^ (a - m + (n - m) * k) * x ^ n := by rw [h1, pow_add]
        _ ≤ x ^ (a - m + (n - m) * k) * x ^ m := mul_le_mul_left (hkn x) _
        _ = x ^ (a + (n - m) * k) := by rw [← pow_add, h2]
        _ ≤ x ^ a := ih

private theorem evalBlocks_le_of_forall₂ {A : Type*} [ResiduatedLattice A] {B : Set A}
    {r : ℕ → ℕ → Prop} (hr : ∀ (b : B) {e₁ e₂ : ℕ}, r e₁ e₂ → (b : A) ^ e₁ ≤ (b : A) ^ e₂)
    {bl₁ bl₂ : List (B × ℕ)} (h : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ r p.2 q.2) bl₁ bl₂) :
    evalBlocks bl₁ ≤ evalBlocks bl₂ := by
  induction h with
  | nil => exact le_rfl
  | @cons p q l₁ l₂ hpq _ ih =>
    simp only [evalBlocks_cons]
    rcases hpq with ⟨hb, hre⟩
    rw [← hb]
    exact mul_le_mul (hr p.1 hre) ih

private theorem evalBlocks_ge_of_forall₂ {A : Type*} [ResiduatedLattice A] {B : Set A}
    {r : ℕ → ℕ → Prop} (hr : ∀ (b : B) {e₁ e₂ : ℕ}, r e₁ e₂ → (b : A) ^ e₂ ≤ (b : A) ^ e₁)
    {bl₁ bl₂ : List (B × ℕ)} (h : List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ r p.2 q.2) bl₁ bl₂) :
    evalBlocks bl₂ ≤ evalBlocks bl₁ := by
  induction h with
  | nil => exact le_rfl
  | @cons p q l₁ l₂ hpq _ ih =>
    simp only [evalBlocks_cons]
    rcases hpq with ⟨hb, hre⟩
    rw [← hb]
    exact mul_le_mul (hr p.1 hre) ih

private theorem wellQuasiOrdered_eq_of_finite_aux {α : Type*} [Finite α] :
    WellQuasiOrdered (· = · : α → α → Prop) := by
  intro f
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hgt, heq.symm⟩

private theorem exists_list_prod_eq_submonoid_aux {M : Type*} [Monoid M] {B : Set M}
    (w : Submonoid.closure B) :
    ∃ l : List B, (l.map Subtype.val).prod = (w : M) := by
  rcases w with ⟨w, hw⟩
  induction hw using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨lx, hlx⟩ := ihx
    obtain ⟨ly, hly⟩ := ihy
    exact ⟨lx ++ ly, by simp only [List.map_append, List.prod_append, hlx, hly]⟩

private theorem wellQuasiOrdered_boundedBlocks {B : Type*} [Finite B] {lo hi : ℕ} (h : lo < hi)
    (L : ℕ) :
    WellQuasiOrdered (fun (u v : {bl : List (B × ℕ) // bl.length ≤ L}) ↦
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ knottedOrd hi lo p.2 q.2) u.1 v.1) := by
  let rPair : (B × ℕ) → (B × ℕ) → Prop := fun p q ↦ p.1 = q.1 ∧ knottedOrd hi lo p.2 q.2
  have hrPair : WellQuasiOrdered rPair :=
    (wellQuasiOrdered_eq_of_finite_aux (α := B)).prod_rel (wellQuasiOrdered_knottedOrd h)
  have hdom : WellQuasiOrdered (DominatedSubword rPair) := hrPair.dominatedSubword
  have hprod := (wellQuasiOrdered_eq_of_finite_aux (α := Fin (L + 1))).prod_rel hdom
  refine hprod.onFun (fun u : {bl : List (B × ℕ) // bl.length ≤ L} ↦
    (⟨u.1.length, Nat.lt_succ_of_le u.2⟩, u.1)) ?_
  intro u v ⟨hlen, hsub⟩
  exact Order.forall₂_iff_dominatedSubword_and_length_eq.mpr ⟨hsub, congrArg Fin.val hlen⟩

/-- Cardona--Galatos WQO finiteness theorem: if `A` is a residuated lattice satisfying a knotted
inequality `x ^ n ≤ x ^ m` (`m ≠ n`) and either commutativity or a non-trivial
weak-commutativity equation, then `(Frame.ofSubset A B).GaloisAlgebra` is finite for every
finite subset `B ⊆ A`. -/
theorem Frame.finite_galoisAlgebra_ofSubset_of_knotted_weakComm {A : Type*} [ResiduatedLattice A]
    {B : Set A} (hB : B.Finite) {n m : ℕ} (hmn : m ≠ n)
    (hkn : ∀ x : A, x ^ n ≤ x ^ m)
    (hcomm : IsComm A ∨ ∃ (r : ℕ) (exps : Fin (r + 1) → ℕ),
      0 < r ∧ (∑ i, exps i = r + 1) ∧ (∃ i, exps i = 0) ∧
        SatisfiesWeakCommId (M := A) r exps) :
    Finite (Frame.ofSubset A B).GaloisAlgebra := by
  classical
  have hFinB : Finite B := hB.to_subtype
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨P, Q, hswap⟩ : ∃ P Q : ℕ, ∀ (x u : A) (vs : Fin P → A) (ws : Fin Q → A),
      frontProd x vs * (u * x) * backProd x ws = frontProd x vs * (x * u) * backProd x ws := by
    rcases hcomm with hc | ⟨r, exps, hr, _, ⟨i₀, hi₀⟩, hwc⟩
    · refine ⟨0, 0, fun x u _ _ ↦ ?_⟩
      simp [hc u x]
    · exact ⟨max i₀.val 1, max (r - i₀.val) 1,
        fun x u vs ws ↦ middle_swap_of_satisfiesWeakCommId hr hi₀ hwc x u vs ws⟩
  let bs : List B := Finset.univ.toList
  have hbs : ∀ b : B, b ∈ bs := fun b ↦ Finset.mem_toList.mpr (Finset.mem_univ b)
  choose rep hrep using fun w : Submonoid.closure B ↦ exists_list_prod_eq_submonoid_aux w
  let L : ℕ := bs.length * (P + Q + 1)
  let nb : Submonoid.closure B → {bl : List (B × ℕ) // bl.length ≤ L} := fun w ↦
    ⟨normBlocks P Q bs (rep w), length_normBlocks_le P Q bs (rep w) (fun b _ ↦ hbs b)⟩
  have hnb_eval : ∀ w : Submonoid.closure B, evalBlocks (nb w).1 = (w : A) := by
    intro w
    rw [evalBlocks_normBlocks hswap, hrep w]
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · let rW : Submonoid.closure B → Submonoid.closure B → Prop := fun w₁ w₂ ↦
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ knottedOrd n m p.2 q.2) (nb w₁).1 (nb w₂).1
    let rW' : (Submonoid.closure B × B × Submonoid.closure B) →
        (Submonoid.closure B × B × Submonoid.closure B) → Prop :=
      fun z₁ z₂ ↦ z₁.2.1 = z₂.2.1 ∧ rW z₁.1 z₂.1 ∧ rW z₁.2.2 z₂.2.2
    have hrW : WellQuasiOrdered rW :=
      (wellQuasiOrdered_boundedBlocks (B := B) hlt L).onFun nb fun _ _ h ↦ h
    have hrW' : WellQuasiOrdered rW' :=
      ((wellQuasiOrdered_eq_of_finite_aux (α := B)).prod_rel (hrW.prod_rel hrW)).onFun
        (fun z ↦ (z.2.1, (z.1, z.2.2))) fun _ _ h ↦ h
    refine Frame.finite_galoisAlgebra_of_wqo_upward (Frame.ofSubset A B) hrW hrW' ?_ ?_
    · intro z w₁ w₂ hr hrel
      rw [Frame.ofSubset_rel_iff] at hrel ⊢
      have hle : (w₂ : A) ≤ (w₁ : A) := by
        rw [← hnb_eval w₂, ← hnb_eval w₁]
        exact evalBlocks_ge_of_forall₂ (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_weak hlt hkn b h) hr
      exact (mul_le_mul (mul_le_mul_left hle _) le_rfl).trans hrel
    · intro z₁ z₂ ⟨hb, h1, h2⟩ w hrel
      rw [Frame.ofSubset_rel_iff] at hrel ⊢
      have hle1 : (z₂.1 : A) ≤ (z₁.1 : A) := by
        rw [← hnb_eval z₂.1, ← hnb_eval z₁.1]
        exact evalBlocks_ge_of_forall₂ (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_weak hlt hkn b h) h1
      have hle2 : (z₂.2.2 : A) ≤ (z₁.2.2 : A) := by
        rw [← hnb_eval z₂.2.2, ← hnb_eval z₁.2.2]
        exact evalBlocks_ge_of_forall₂ (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_weak hlt hkn b h) h2
      rw [← hb]
      exact (mul_le_mul (mul_le_mul_right hle1 _) hle2).trans hrel
  · let rW : Submonoid.closure B → Submonoid.closure B → Prop := fun w₁ w₂ ↦
      List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ knottedOrd m n p.2 q.2) (nb w₁).1 (nb w₂).1
    let rW' : (Submonoid.closure B × B × Submonoid.closure B) →
        (Submonoid.closure B × B × Submonoid.closure B) → Prop :=
      fun z₁ z₂ ↦ z₁.2.1 = z₂.2.1 ∧ rW z₁.1 z₂.1 ∧ rW z₁.2.2 z₂.2.2
    have hrW : WellQuasiOrdered rW :=
      (wellQuasiOrdered_boundedBlocks (B := B) hgt L).onFun nb fun _ _ h ↦ h
    have hrW' : WellQuasiOrdered rW' :=
      ((wellQuasiOrdered_eq_of_finite_aux (α := B)).prod_rel (hrW.prod_rel hrW)).onFun
        (fun z ↦ (z.2.1, (z.1, z.2.2))) fun _ _ h ↦ h
    refine Frame.finite_galoisAlgebra_of_wqo_downward (Frame.ofSubset A B) hrW hrW' ?_ ?_
    · intro z w₁ w₂ hr hrel
      rw [Frame.ofSubset_rel_iff] at hrel ⊢
      have hle : (w₁ : A) ≤ (w₂ : A) := by
        rw [← hnb_eval w₁, ← hnb_eval w₂]
        exact evalBlocks_le_of_forall₂
          (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_contr hgt hkn b h) hr
      exact (mul_le_mul (mul_le_mul_left hle _) le_rfl).trans hrel
    · intro z₁ z₂ ⟨hb, h1, h2⟩ w hrel
      rw [Frame.ofSubset_rel_iff] at hrel ⊢
      have hle1 : (z₁.1 : A) ≤ (z₂.1 : A) := by
        rw [← hnb_eval z₁.1, ← hnb_eval z₂.1]
        exact evalBlocks_le_of_forall₂
          (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_contr hgt hkn b h) h1
      have hle2 : (z₁.2.2 : A) ≤ (z₂.2.2 : A) := by
        rw [← hnb_eval z₁.2.2, ← hnb_eval z₂.2.2]
        exact evalBlocks_le_of_forall₂
          (fun b _ _ h ↦ pow_le_pow_of_knottedOrd_contr hgt hkn b h) h2
      rw [hb]
      exact (mul_le_mul (mul_le_mul_right hle1 _) hle2).trans hrel

/-- Negative witness for `SatisfiesWeakCommId`: the free monoid `FreeMonoid Bool` fails the
weak-commutativity identity `x * y * x = y * x ^ 2`. -/
theorem not_satisfiesWeakCommId_freeMonoid_bool :
    ¬ SatisfiesWeakCommId (M := FreeMonoid Bool) 1
      (fun i : Fin 2 ↦ if i.val = 0 then 0 else 2) := by
  intro h
  have hval := h (FreeMonoid.of true) (fun _ ↦ FreeMonoid.of false)
  have hlist := congrArg FreeMonoid.toList hval
  simp [altProd] at hlist

/-- Positive witness for `SatisfiesWeakCommId`: the commutative residuated lattice `IntRL`
satisfies `x * y * x = y * x ^ 2`. -/
theorem satisfiesWeakCommId_intRL :
    SatisfiesWeakCommId (M := IntRL) 1 (fun i : Fin 2 ↦ if i.val = 0 then 0 else 2) := by
  intro x ys
  apply IntRL.ext
  simp [altProd, pow_two, IntRL.val_mul]
  omega

end KnottedWeakComm

end ResiduatedLattice
