/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Acyclic Parent Counts, Combinatorial Identities, and the Permutation BEST Theorem

Self-contained combinatorial infrastructure for the Harer--Zagier one-vertex formula, proved under
standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.compositions`: finite set of weak `k`-compositions of `n`.
* `PaperLib.CellGraph.IsAcyclicParent`: in-arborescence predicate for a parent map rooted at `r`.
* `PaperLib.CellGraph.outdeg`, `PaperLib.CellGraph.indeg`, `PaperLib.CellGraph.IsEulerianPerm`:
  vertex degrees and single-cycle Eulerian edge permutations on a finite directed multigraph.

## Main results

* `PaperLib.CellGraph.sum_prod_choose_eq`, `PaperLib.CellGraph.card_fun_fiber_mul_prod_factorial`,
  `PaperLib.CellGraph.two_mul_factorial_eq_doubleFactorial`: binomial convolution, multinomial
  fiber counts, and double-factorial identities.
* `PaperLib.CellGraph.card_isAcyclicParent_degSeq`: Cayley's degree-sequence in-arborescence count.
* `PaperLib.CellGraph.card_eulerianPerm_eq`, `PaperLib.CellGraph.card_singleCycle_perm`,
  `PaperLib.CellGraph.exists_equiv_finRotate_of_orbitCount_eq_one`: permutation-level BEST theorem
  bijection, single-cycle counts, and conjugacy to `finRotate`.

## References

* T. van Aardenne-Ehrenfest and N. G. de Bruijn, *Circuits and trees in oriented linear graphs*,
  Simon Stevin **28** (1951), 203–217.
* B. Lass, *Démonstration combinatoire de la formule de Harer–Zagier*, C. R. Acad. Sci. Paris
  Sér. I Math. **333** (2001), 155–160.
-/

public section

open Finset
open scoped BigOperators Nat

namespace PaperLib.CellGraph

/-! ### 1. Combinatorial Identities (Compositions, Binomial Convolution, Multinomial Fibers) -/

/-- The finite set of weak `k`-part compositions of `S` (`a : Fin k → ℕ` summing to `S`). -/
def compositions (k S : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (S + 1)).filter fun a ↦ ∑ v : Fin k, a v = S

/-- Membership characterization for `compositions k S`. -/
@[simp] theorem mem_compositions {k S : ℕ} {a : Fin k → ℕ} :
    a ∈ compositions k S ↔ ∑ v : Fin k, a v = S := by
  simp only [compositions, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun v ↦ ?_, h⟩⟩
  have hle : a v ≤ ∑ w : Fin k, a w := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v)
  omega

/-- Hockey-stick binomial identity
`∑ t ∈ range (n + 1), (t + k).choose k = (n + k + 1).choose (k + 1)`. -/
theorem sum_range_add_choose (n k : ℕ) :
    ∑ t ∈ Finset.range (n + 1), (t + k).choose k = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + k = n + k + 1 by omega,
      Nat.choose_succ_succ (n + k + 1) k, add_comm]

/-- Multivariate binomial convolution over pairs of `k`-part compositions of `A` and `B`:
`∑ b ∈ compositions k A, ∑ a ∈ compositions k B, ∏ v, (a v + b v).choose (b v) =
(A + B + k - 1).choose (k - 1) * (A + B).choose A`. -/
theorem sum_prod_choose_eq :
    ∀ (k : ℕ), 1 ≤ k → ∀ (A B : ℕ),
      ∑ b ∈ compositions k A, ∑ a ∈ compositions k B, ∏ v : Fin k, (a v + b v).choose (b v) =
        (A + B + k - 1).choose (k - 1) * (A + B).choose A
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, A, B => by
    have hcomp : ∀ S : ℕ, compositions 1 S = {fun _ : Fin 1 ↦ S} := fun S ↦ by
      ext f; simp only [mem_compositions, mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ by rw [h]⟩
    rw [hcomp A, hcomp B]; simp [add_comm]
  | k + 2, _, A, B => by
    have ih := sum_prod_choose_eq (k + 1) (by omega)
    have hsplit : ∀ S : ℕ, ∀ f : (Fin (k + 2) → ℕ) → ℕ,
        ∑ x ∈ compositions (k + 2) S, f x =
          ∑ i ∈ Finset.range (S + 1),
            ∑ x' ∈ compositions (k + 1) (S - i), f (Fin.snoc (α := fun _ ↦ ℕ) x' i) := fun S f ↦ by
      symm
      rw [← Finset.sum_sigma (Finset.range (S + 1)) (fun i ↦ compositions (k + 1) (S - i))
        (fun p ↦ f (Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1))]
      refine Finset.sum_bij (fun p _ ↦ Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro p hp
        rw [mem_sigma, mem_range, mem_compositions] at hp
        rw [mem_compositions, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
      · intro p₁ _ p₂ _ heq
        exact Sigma.ext (by simpa using congrFun heq (Fin.last (k + 1)))
          (heq_of_eq <| funext fun j ↦ by simpa using congrFun heq j.castSucc)
      · intro x hx; rw [mem_compositions] at hx
        have hle : x (Fin.last (k + 1)) ≤ S := by
          rw [← hx]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
        refine ⟨⟨x (Fin.last (k + 1)), Fin.init x⟩, ?_, Fin.snoc_init_self x⟩
        rw [mem_sigma, mem_range, mem_compositions]; rw [Fin.sum_univ_castSucc] at hx
        dsimp only
        exact ⟨by omega, by change ∑ i : Fin (k + 1), x i.castSucc = _; omega⟩
    rw [hsplit A]; simp_rw [hsplit B]
    have hterm : ∀ i ∈ Finset.range (A + 1), ∀ j ∈ Finset.range (B + 1),
        ∑ b' ∈ compositions (k + 1) (A - i), ∑ a' ∈ compositions (k + 1) (B - j),
          ∏ v : Fin (k + 2),
            (Fin.snoc (α := fun _ ↦ ℕ) a' j v + Fin.snoc (α := fun _ ↦ ℕ) b' i v).choose
              (Fin.snoc (α := fun _ ↦ ℕ) b' i v) =
        (j + i).choose i *
          (((A - i) + (B - j) + (k + 1) - 1).choose k * ((A - i) + (B - j)).choose (A - i)) := by
      intro i _ j _
      have hprod : ∀ (b' a' : Fin (k + 1) → ℕ),
          ∏ v : Fin (k + 2),
            (Fin.snoc (α := fun _ ↦ ℕ) a' j v + Fin.snoc (α := fun _ ↦ ℕ) b' i v).choose
              (Fin.snoc (α := fun _ ↦ ℕ) b' i v) =
          (j + i).choose i * ∏ v : Fin (k + 1), (a' v + b' v).choose (b' v) := fun b' a' ↦ by
        rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      simp_rw [hprod, ← Finset.mul_sum]; rw [ih (A - i) (B - j)]; simp
    calc
      ∑ i ∈ Finset.range (A + 1), ∑ b' ∈ compositions (k + 1) (A - i),
          ∑ j ∈ Finset.range (B + 1), ∑ a' ∈ compositions (k + 1) (B - j),
            ∏ v : Fin (k + 2),
              (Fin.snoc (α := fun _ ↦ ℕ) a' j v + Fin.snoc (α := fun _ ↦ ℕ) b' i v).choose
                (Fin.snoc (α := fun _ ↦ ℕ) b' i v)
          = ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1),
              ∑ b' ∈ compositions (k + 1) (A - i), ∑ a' ∈ compositions (k + 1) (B - j),
                ∏ v : Fin (k + 2),
                  (Fin.snoc (α := fun _ ↦ ℕ) a' j v + Fin.snoc (α := fun _ ↦ ℕ) b' i v).choose
                    (Fin.snoc (α := fun _ ↦ ℕ) b' i v) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.range (A + 1), ∑ j ∈ Finset.range (B + 1),
            (j + i).choose i *
              (((A - i) + (B - j) + (k + 1) - 1).choose k *
                ((A - i) + (B - j)).choose (A - i)) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
      _ = ∑ p ∈ Finset.range (A + 1) ×ˢ Finset.range (B + 1),
            (p.2 + p.1).choose p.1 *
              (((A - p.1) + (B - p.2) + k).choose k * ((A - p.1) +
                (B - p.2)).choose (A - p.1)) := by
            rw [Finset.sum_product]; simp
      _ = ∑ s ∈ Finset.range (A + B + 1),
            ∑ p ∈ (Finset.range (A + 1) ×ˢ Finset.range (B + 1)).filter (fun p ↦ p.1 + p.2 = s),
              (p.2 + p.1).choose p.1 *
                (((A - p.1) + (B - p.2) + k).choose k *
                  ((A - p.1) + (B - p.2)).choose (A - p.1)) := by
            symm; refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _
            rw [mem_product, mem_range, mem_range] at hp; rw [mem_range]; omega
      _ = ∑ s ∈ Finset.range (A + B + 1), (A + B - s + k).choose k * (A + B).choose A := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [mem_range] at hs
            have hfib :
                ∑ p ∈ (Finset.range (A + 1) ×ˢ Finset.range (B + 1)).filter
                    (fun p ↦ p.1 + p.2 = s),
                  (p.2 + p.1).choose p.1 *
                    (((A - p.1) + (B - p.2) + k).choose k *
                      ((A - p.1) + (B - p.2)).choose (A - p.1)) =
                (A + B - s + k).choose k *
                  ∑ q ∈ Finset.antidiagonal A, s.choose q.1 * (A + B - s).choose q.2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1, A - p.1)) ?_ ?_ ?_ ?_
              · intro p hp _; rw [mem_filter, mem_product, mem_range, mem_range] at hp
                rw [mem_antidiagonal]; omega
              · intro p₁ hp₁ _ p₂ hp₂ _ heq; rw [mem_filter] at hp₁ hp₂
                exact Prod.ext (Prod.mk.inj heq).1 (by have := (Prod.mk.inj heq).1; omega)
              · intro q hq hnz; rw [mem_antidiagonal] at hq
                have hq1 : q.1 ≤ s := by
                  by_contra hlt; push Not at hlt
                  exact hnz (by rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, mul_zero])
                have hq2 : q.2 ≤ A + B - s := by
                  by_contra hlt; push Not at hlt
                  exact hnz (by rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, mul_zero])
                refine ⟨(q.1, s - q.1), ?_, ?_, Prod.ext rfl (by omega)⟩
                · rw [mem_filter, mem_product, mem_range, mem_range]; omega
                · intro h0
                  rw [show s - q.1 + q.1 = s by omega,
                    show A - q.1 + (B - (s - q.1)) = A + B - s by omega,
                    show A - q.1 = q.2 by omega] at h0; exact hnz (by linarith)
              · intro p hp _; rw [mem_filter, mem_product, mem_range, mem_range] at hp
                rw [show p.2 + p.1 = s by omega, show A - p.1 + (B - p.2) = A + B - s by omega]
                ring
            rw [hfib, ← Nat.add_choose_eq s (A + B - s) A, Nat.add_sub_of_le (by omega : s ≤ A + B)]
      _ = (∑ s ∈ Finset.range (A + B + 1), (A + B - s + k).choose k) * (A + B).choose A := by
            rw [← Finset.sum_mul]
      _ = (∑ t ∈ Finset.range (A + B + 1), (t + k).choose k) * (A + B).choose A := by
            congr 1; refine Finset.sum_bij (fun s _ ↦ A + B - s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro s hs; rw [mem_range] at hs ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ h; rw [mem_range] at hs₁ hs₂; omega
            · intro t ht; rw [mem_range] at ht
              exact ⟨A + B - t, by rw [mem_range]; omega, by omega⟩
      _ = (A + B + (k + 2) - 1).choose ((k + 2) - 1) * (A + B).choose A := by
            rw [sum_range_add_choose (A + B) k]
            simp [show A + B + (k + 2) - 1 = A + B + k + 1 by omega]

/-- Multinomial fiber count: the number of functions `f : ι → V` with prescribed fiber sizes
`a : V → ℕ` summing to `Fintype.card ι` satisfies `count * ∏ v, (a v)! = (Fintype.card ι)!`. -/
theorem card_fun_fiber_mul_prod_factorial {ι V : Type*} [Fintype ι] [Fintype V]
    [DecidableEq V] (a : V → ℕ) (hsum : ∑ v : V, a v = Fintype.card ι) :
    Nat.card {f : ι → V // ∀ v : V, (Finset.univ.filter fun i ↦ f i = v).card = a v} *
      ∏ v : V, (a v).factorial = (Fintype.card ι).factorial := by
  classical
  rw [Nat.card_eq_fintype_card]
  let T := Σ v : V, Fin (a v)
  have hcast : ∀ (v : V) (p : T) (hp : p.1 = v), (⟨v, Fin.cast (by rw [hp]) p.2⟩ : T) = p := by
    rintro v ⟨v', j'⟩ rfl; rfl
  let equivSigma : (T ≃ ι) ≃
      Σ f : {f : ι → V // ∀ v : V, (Finset.univ.filter fun i ↦ f i = v).card = a v},
        ∀ v : V, Fin (a v) ≃ {i : ι // f.1 i = v} :=
    { toFun := fun e ↦
        ⟨⟨fun i ↦ (e.symm i).1, fun v ↦ by
            have hbi : (Finset.univ.filter fun i : ι ↦ (e.symm i).1 = v).card =
                Fintype.card (Fin (a v)) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr
                { toFun := fun i ↦ Fin.cast (by rw [(mem_filter.mp i.2).2]) (e.symm i.1).2
                  invFun := fun j ↦ ⟨e ⟨v, j⟩, by simp⟩
                  left_inv := fun i ↦ Subtype.ext <| by
                    dsimp only; rw [hcast v (e.symm i.1) (mem_filter.mp i.2).2, e.apply_symm_apply]
                  right_inv := fun j ↦ Fin.ext <| by
                    change ((e.symm (e ⟨v, j⟩)).2).1 = j.1; rw [e.symm_apply_apply] }
            simpa using hbi⟩,
          fun v ↦
            { toFun := fun j ↦ ⟨e ⟨v, j⟩, by simp⟩
              invFun := fun i ↦ Fin.cast (by rw [show (e.symm i.1).1 = v from i.2]) (e.symm i.1).2
              left_inv := fun j ↦ Fin.ext <| by
                change ((e.symm (e ⟨v, j⟩)).2).1 = j.1; rw [e.symm_apply_apply]
              right_inv := fun i ↦ Subtype.ext <| by
                dsimp only; rw [hcast v (e.symm i.1) i.2, e.apply_symm_apply] }⟩
      invFun := fun ⟨f, g⟩ ↦
        { toFun := fun p ↦ (g p.1 p.2).1
          invFun := fun i ↦ ⟨f.1 i, (g (f.1 i)).symm ⟨i, rfl⟩⟩
          left_inv := fun ⟨v, j⟩ ↦ Sigma.ext (g v j).2 <| by
            have h1 : ∀ (w : V) (hw : w = v), HEq ((g w).symm ⟨(g v j).1, hw ▸ (g v j).2⟩) j := by
              rintro _ rfl; exact heq_of_eq (by simp)
            exact h1 (f.1 (g v j).1) (g v j).2
          right_inv := fun _ ↦ by simp }
      left_inv := fun _ ↦ Equiv.ext fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦
        Sigma.ext (Subtype.ext <| funext fun _ ↦ rfl)
          (heq_of_eq <| funext fun _ ↦ Equiv.ext fun _ ↦ rfl) }
  have h1 : Fintype.card (T ≃ ι) = (Fintype.card ι).factorial := by
    let e0 : T ≃ ι := Fintype.equivOfCardEq (by simp [T, hsum])
    rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl ι)), Fintype.card_perm]
  rw [← h1, Fintype.card_congr equivSigma, Fintype.card_sigma]
  have hfiber : ∀ f : {f : ι → V // ∀ v : V, (Finset.univ.filter fun i ↦ f i = v).card = a v},
      Fintype.card (∀ v : V, Fin (a v) ≃ {i : ι // f.1 i = v}) = ∏ v : V, (a v).factorial :=
        fun f ↦ by
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun v _ ↦ ?_
    let ev : {i : ι // f.1 i = v} ≃ Fin (a v) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact f.2 v)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) ev), Fintype.card_perm,
      Fintype.card_fin]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Even factorial factorization `(2 * m)! = (2 * m - 1)‼ * (2 ^ m * m!)` for `m ≥ 1`. -/
theorem two_mul_factorial_eq_doubleFactorial (m : ℕ) (hm : 1 ≤ m) :
    (2 * m).factorial = (2 * m - 1)‼ * (2 ^ m * m.factorial) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have ih' := ih (by omega)
      have h2 : 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      have h1 : 2 * (m + 2) = (2 * (m + 1) + 1) + 1 := by omega
      rw [h2, h1, Nat.factorial_succ, Nat.factorial_succ, ih', Nat.doubleFactorial_add_two,
        pow_succ, Nat.factorial_succ (m + 1),
        show 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 by omega]; ring

/-! ### 2. Cayley Degree-Sequence In-Arborescence Formula -/

/-- Predicate that a parent function `p : {v : V // v ≠ r} → V` defines an in-arborescence
rooted at `r` (every non-root vertex reaches `r` by iterating `p`). -/
def IsAcyclicParent {V : Type*} (r : V) (p : {v : V // v ≠ r} → V) : Prop :=
  ∀ v : {v : V // v ≠ r},
    Relation.ReflTransGen (fun x y : V ↦ ∃ h : x ≠ r, p ⟨x, h⟩ = y) v.1 r

/-- Unfolding equivalence for `IsAcyclicParent`. -/
theorem isAcyclicParent_iff {V : Type*} (r : V) (p : {v : V // v ≠ r} → V) :
    IsAcyclicParent r p ↔
      ∀ v : {v : V // v ≠ r},
        Relation.ReflTransGen (fun x y : V ↦ ∃ h : x ≠ r, p ⟨x, h⟩ = y) v.1 r := Iff.rfl

/-- An acyclic parent function has no fixed points. -/
theorem IsAcyclicParent.ne_self {V : Type*} {r : V} {p : {v : V // v ≠ r} → V}
    (hp : IsAcyclicParent r p) (v : {v : V // v ≠ r}) : p v ≠ v.1 := by
  intro hself
  have hstay : ∀ y, Relation.ReflTransGen (fun x y : V ↦ ∃ h : x ≠ r, p ⟨x, h⟩ = y) v.1 y →
      y = v.1 := fun y hy ↦ by
    induction hy with
    | refl => rfl
    | @tail _ _ _ hbc ih => rcases hbc with ⟨_, rfl⟩; subst ih; exact hself
  exact v.2 (hstay r (hp v)).symm

/-- An acyclic parent function has no 2-cycles `p v = w` and `p w = v`. -/
theorem IsAcyclicParent.not_two_cycle {V : Type*} {r : V} {p : {v : V // v ≠ r} → V}
    (hp : IsAcyclicParent r p) {v w : {u : V // u ≠ r}} (hvw : p v = w.1) (hwv : p w = v.1) :
    False := by
  have hstay : ∀ y, Relation.ReflTransGen (fun x y : V ↦ ∃ h : x ≠ r, p ⟨x, h⟩ = y) v.1 y →
      y = v.1 ∨ y = w.1 := fun y hy ↦ by
    induction hy with
    | refl => exact Or.inl rfl
    | @tail _ _ _ hbc ih =>
      rcases hbc with ⟨_, rfl⟩; rcases ih with rfl | rfl
      · exact Or.inr hvw
      · exact Or.inl hwv
  rcases hstay r (hp v) with hr | hr
  · exact v.2 hr.symm
  · exact w.2 hr.symm

/-- Whenever there is at least one non-root vertex, an acyclic parent function sends some vertex
directly to the root `r`. -/
theorem IsAcyclicParent.exists_eq_root {V : Type*} {r : V} {p : {v : V // v ≠ r} → V}
    (hp : IsAcyclicParent r p) {v : V} (hv : v ≠ r) :
    ∃ u : {u : V // u ≠ r}, p u = r := by
  rcases Relation.ReflTransGen.cases_tail (hp ⟨v, hv⟩) with h | ⟨u, _, hu, hpu⟩
  · exact absurd h.symm hv
  · exact ⟨⟨u, hu⟩, hpu⟩

private lemma sum_subtype_ne_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → ℕ) (u : V) (hcu : c u = 0) :
    ∑ x : {v : V // v ≠ u}, c x.1 = ∑ v : V, c v := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V ↦ v ≠ u) c]
  have h1 : ∑ x : {v : V // ¬ v ≠ u}, c x.1 = c u := by
    rw [Finset.sum_eq_single ⟨u, by simp⟩]
    · intro x _ hx; exact absurd (Subtype.ext (not_not.mp x.2)) hx
    · intro h; exact absurd (mem_univ _) h
  rw [h1, hcu, add_zero]

private lemma card_filter_sub_eq_erase {V : Type*} [Fintype V] [DecidableEq V]
    {r u : V} (hu_ne : u ≠ r) (f : {v : V // v ≠ r} → V) (x : V) :
    (Finset.univ.filter fun v : {v : {y : V // y ≠ u} // v ≠ ⟨r, hu_ne.symm⟩} ↦
        f ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩ = x).card =
      ((Finset.univ.filter fun v : {v : V // v ≠ r} ↦ f v = x).erase ⟨u, hu_ne⟩).card := by
  refine Finset.card_bij (fun v _ ↦ ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩) ?_ ?_ ?_
  · intro v hv; rw [mem_filter] at hv; rw [mem_erase, mem_filter]
    exact ⟨fun h ↦ v.1.2 (congrArg Subtype.val h), mem_univ _, hv.2⟩
  · intro _ _ _ _ h; exact Subtype.ext (Subtype.ext (congrArg (fun z : {v : V // v ≠ r} ↦ z.1) h))
  · intro v hv; rw [mem_erase, mem_filter] at hv
    refine ⟨⟨⟨v.1, fun h ↦ hv.1 (Subtype.ext h)⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩,
      mem_filter.mpr ⟨mem_univ _, hv.2.2⟩, rfl⟩

/-- **Cayley's degree-sequence in-arborescence formula**: on an `n`-vertex set (`n ≥ 2`) with root
`r` and in-degree sequence `c : V → ℕ` satisfying `1 ≤ c r` and `∑ v, c v = n - 1`, the number of
acyclic parent maps `p` with fiber sizes `c` satisfies
`count * ((c r - 1)! * ∏ v ≠ r, (c v)!) = (n - 2)!`. -/
theorem card_isAcyclicParent_degSeq :
    ∀ (n : ℕ), 2 ≤ n → ∀ {V : Type*} [Fintype V] [DecidableEq V],
      Fintype.card V = n → ∀ (r : V) (c : V → ℕ),
        1 ≤ c r → ∑ v : V, c v = n - 1 →
        Nat.card {p : {v : V // v ≠ r} → V //
            IsAcyclicParent r p ∧ ∀ w : V, (Finset.univ.filter fun v ↦ p v = w).card = c w} *
          ((c r - 1).factorial * ∏ v ∈ Finset.univ.erase r, (c v).factorial) =
        (n - 2).factorial
  | 0, hn, _, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, hn, _, _, _, _, _, _, _, _ => absurd hn (by omega)
  | 2, _, V, _, _, hV, r, c, hcr, hsum => by
    classical
    rw [Nat.card_eq_fintype_card]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem (mem_univ r), Finset.card_univ, hV])
    have hu_ne : u ≠ r := (mem_erase.mp (hu_eq ▸ mem_singleton_self u)).1
    have hcr1 : c r = 1 := by
      have : c r ≤ ∑ v : V, c v :=
        Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
      omega
    have hcu0 : c u = 0 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ r), hu_eq, Finset.sum_singleton] at hsum; omega
    have hfac : (c r - 1).factorial * ∏ v ∈ Finset.univ.erase r, (c v).factorial = 1 := by
      rw [hu_eq, Finset.prod_singleton, hcr1, hcu0]; simp
    rw [hfac, mul_one]
    have hsub_u : ∀ v : {v : V // v ≠ r}, v = ⟨u, hu_ne⟩ := fun v ↦ Subtype.ext <| by
      have hv : v.1 ∈ Finset.univ.erase r := mem_erase.mpr ⟨v.2, mem_univ v.1⟩
      rw [hu_eq, mem_singleton] at hv; exact hv
    let p₀ : {v : V // v ≠ r} → V := fun _ ↦ r
    have hp₀ : IsAcyclicParent r p₀ ∧
        ∀ w : V, (Finset.univ.filter fun v ↦ p₀ v = w).card = c w := by
      refine ⟨fun v ↦ Relation.ReflTransGen.single ⟨v.2, rfl⟩, fun w ↦ ?_⟩
      by_cases hwr : w = r
      · subst w
        have : (Finset.univ.filter fun v : {v : V // v ≠ r} ↦ p₀ v = r) = {⟨u, hu_ne⟩} := by
          ext v; simp [p₀, hsub_u v]
        rw [this, Finset.card_singleton, hcr1]
      · have hwu : w = u := mem_singleton.mp (hu_eq ▸ mem_erase.mpr ⟨hwr, mem_univ w⟩)
        subst w
        have : (Finset.univ.filter fun v : {v : V // v ≠ r} ↦ p₀ v = u) = ∅ := by
          ext v; simp [p₀, hu_ne.symm]
        rw [this, Finset.card_empty, hcu0]
    have huniq : Unique {p : {v : V // v ≠ r} → V //
        IsAcyclicParent r p ∧ ∀ w : V, (Finset.univ.filter fun v ↦ p v = w).card = c w} :=
      { default := ⟨p₀, hp₀⟩
        uniq := fun ⟨p, hp⟩ ↦ Subtype.ext <| funext fun v ↦ by
          rw [hsub_u v]; by_contra hne
          exact hp.1.ne_self ⟨u, hu_ne⟩
            (mem_singleton.mp (hu_eq ▸ mem_erase.mpr ⟨hne, mem_univ _⟩)) }
    rw [Fintype.card_unique]; rfl
  | k + 3, _, V, _, _, hV, r, c, hcr, hsum => by
    classical
    rw [Nat.card_eq_fintype_card]
    have ih := @card_isAcyclicParent_degSeq (k + 2) (by omega)
    have hex_leaf : ∃ u : V, u ≠ r ∧ c u = 0 := by
      by_contra hall; push Not at hall
      have hge : k + 2 ≤ ∑ v ∈ Finset.univ.erase r, c v := by
        calc k + 2 = (Finset.univ.erase r).card := by
              rw [Finset.card_erase_of_mem (mem_univ r), Finset.card_univ, hV]; omega
          _ = ∑ _ ∈ Finset.univ.erase r, 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.erase r, c v :=
              Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (hall v (mem_erase.mp hv).1)
      rw [← Finset.add_sum_erase _ _ (mem_univ r)] at hsum; omega
    obtain ⟨u, hu_ne, hcu0⟩ := hex_leaf
    let V' := {v : V // v ≠ u}
    have hV' : Fintype.card V' = k + 2 := by
      rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = u} =
        1 from Fintype.card_unique,
        hV]; omega
    let r' : V' := ⟨r, hu_ne.symm⟩
    let S := {p : {v : V // v ≠ r} → V //
        IsAcyclicParent r p ∧ ∀ w : V, (Finset.univ.filter fun v ↦ p v = w).card = c w}
    have hno_u : ∀ (p : S) (v : {v : V // v ≠ r}), p.1 v ≠ u := fun p v hpu ↦ by
      have hpos : 0 < (Finset.univ.filter fun x : {v : V // v ≠ r} ↦ p.1 x = u).card :=
        Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hpu⟩⟩
      rw [p.2.2 u, hcu0] at hpos; exact Nat.lt_irrefl 0 hpos
    have hsumV' : ∑ x : V', c x.1 = k + 2 := by rw [sum_subtype_ne_of_zero c u hcu0]; omega
    let F := (c r - 1).factorial * ∏ v ∈ Finset.univ.erase r, (c v).factorial
    have hpart : Fintype.card S = ∑ w : V', Fintype.card {p : S // p.1 ⟨u, hu_ne⟩ = w.1} := by
      let eqP : S ≃ Σ w : V', {p : S // p.1 ⟨u, hu_ne⟩ = w.1} :=
        { toFun := fun p ↦ ⟨⟨p.1 ⟨u, hu_ne⟩, hno_u p ⟨u, hu_ne⟩⟩, ⟨p, rfl⟩⟩
          invFun := fun q ↦ q.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨w, ⟨p, hp⟩⟩ ↦ by
            have h1 : ∀ (w' : V') (h : w' = w) (q : {p : S // p.1 ⟨u, hu_ne⟩ = w'.1}),
                (⟨w', q⟩ : Σ w : V', {p : S // p.1 ⟨u, hu_ne⟩ = w.1}) = ⟨w, ⟨q.1, h ▸ q.2⟩⟩ := by
              rintro _ rfl _; rfl
            exact h1 ⟨p.1 ⟨u, hu_ne⟩, _⟩ (Subtype.ext hp) ⟨p, rfl⟩ }
      rw [Fintype.card_congr eqP, Fintype.card_sigma]
    have hterm_w : ∀ w : V',
        Fintype.card {p : S // p.1 ⟨u, hu_ne⟩ = w.1} * F =
          (if w = r' then c r - 1 else c w.1) * k.factorial := by
      intro w
      let cw : V' → ℕ := fun x ↦ if x = w then c x.1 - 1 else c x.1
      by_cases hvalid : (w = r' → 2 ≤ c r) ∧ (w ≠ r' → 1 ≤ c w.1)
      · have hcw_r : 1 ≤ cw r' := by
          dsimp only [cw]; split_ifs with hw
          · have := hvalid.1 hw.symm; change 1 ≤ c r - 1; omega
          · exact hcr
        have hcw_pos : 1 ≤ c w.1 := by
          by_cases hw : w = r'
          · rw [hw]; exact hcr
          · exact hvalid.2 hw
        have hcw_sum : ∑ x : V', cw x = k + 1 := by
          have hsplit : ∑ x : V', cw x = (c w.1 - 1) + ∑ x ∈ Finset.univ.erase w, c x.1 := by
            rw [← Finset.add_sum_erase _ cw (mem_univ w)]; simp only [cw, ↓reduceIte]
            congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [(mem_erase.mp hx).1]
          rw [← Finset.add_sum_erase _ (fun x : V' ↦ c x.1) (mem_univ w)] at hsumV'; omega
        let Sw := {p' : {v : V' // v ≠ r'} → V' //
            IsAcyclicParent r' p' ∧ ∀ x : V', (Finset.univ.filter fun v ↦ p' v = x).card = cw x}
        have heq_Sw : Fintype.card {p : S // p.1 ⟨u, hu_ne⟩ = w.1} = Fintype.card Sw := by
          refine Fintype.card_congr
            { toFun := fun ⟨p, hpw⟩ ↦
                ⟨fun v ↦ ⟨p.1 ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩, hno_u p _⟩, ?_, ?_⟩
              invFun := fun p' ↦
                ⟨⟨fun v ↦ if hv : v.1 = u then w.1 else
                    (p'.1 ⟨⟨v.1, hv⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩).1,
                  ?_, ?_⟩, by simp⟩
              left_inv := fun ⟨⟨p, hp⟩, hpw⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun v ↦ by
                by_cases hv : v.1 = u
                · have hv' : v = ⟨u, hu_ne⟩ := Subtype.ext hv; subst hv'; simpa using hpw.symm
                · simp [hv]
              right_inv := fun ⟨p',
                _⟩ ↦ Subtype.ext <| funext fun v ↦ Subtype.ext <| by simp [v.1.2] }
          · intro v
            have hlift : ∀ (y : V),
                Relation.ReflTransGen (fun x y : V ↦ ∃ h : x ≠ r, p.1 ⟨x, h⟩ = y) v.1.1 y →
                ∀ (hy : y ≠ u),
                  Relation.ReflTransGen
                    (fun x y : V' ↦ ∃ h : x ≠ r',
                      (⟨p.1 ⟨x.1, fun h' ↦ h (Subtype.ext h')⟩, hno_u p _⟩ : V') = y)
                    v.1 ⟨y, hy⟩ := by
              intro y hxy; induction hxy with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail b _ hab hbc ih =>
                intro _; rcases hbc with ⟨hb, rfl⟩
                have hbu : b ≠ u := by
                  intro hbu; subst b
                  have h1 : ∀ z, Relation.ReflTransGen
                      (fun x y : V ↦ ∃ h : x ≠ r, p.1 ⟨x, h⟩ = y) v.1.1 z → z ≠ u := fun z hz ↦ by
                    induction hz with
                    | refl => exact v.1.2
                    | @tail _ _ _ hde _ => rcases hde with ⟨_, rfl⟩; exact hno_u p _
                  exact h1 u hab rfl
                exact (ih hbu).tail ⟨fun h ↦ hb (congrArg Subtype.val h), Subtype.ext rfl⟩
            exact hlift r (p.2.1 ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩) hu_ne.symm
          · intro x
            have hcard_eq : (Finset.univ.filter fun v : {v : V' // v ≠ r'} ↦
                  (⟨p.1 ⟨v.1.1, fun h ↦ v.2 (Subtype.ext h)⟩, hno_u p _⟩ : V') = x).card =
                ((Finset.univ.filter fun v : {v : V // v ≠ r} ↦ p.1 v = x.1).erase
                  ⟨u, hu_ne⟩).card := by
              rw [← card_filter_sub_eq_erase hu_ne p.1 x.1]
              congr 1; ext v; simp [Subtype.ext_iff]
            rw [hcard_eq]; dsimp only [cw]; split_ifs with hxw
            · subst x
              rw [Finset.card_erase_of_mem (s := Finset.univ.filter fun v ↦ p.1 v = w.1)
                (mem_filter.mpr ⟨mem_univ _, hpw⟩), p.2.2 w.1]
            · rw [Finset.erase_eq_of_notMem (by
                rw [mem_filter]; push Not; intro _; rw [hpw]
                exact fun h ↦ hxw (Subtype.ext h.symm)), p.2.2 x.1]
          · intro v
            have hproj : ∀ (a b : V'),
                Relation.ReflTransGen (fun x y : V' ↦ ∃ h : x ≠ r', p'.1 ⟨x, h⟩ = y) a b →
                Relation.ReflTransGen
                  (fun x y : V ↦ ∃ h : x ≠ r,
                    (if hv : x = u then w.1 else
                      (p'.1 ⟨⟨x, hv⟩, fun h' ↦ h (congrArg Subtype.val h')⟩).1) = y)
                  a.1 b.1 := by
              intro a b hab; induction hab with
              | refl => exact Relation.ReflTransGen.refl
              | @tail c _ _ hcd ih =>
                rcases hcd with ⟨hc, rfl⟩
                exact ih.tail ⟨fun h ↦ hc (Subtype.ext h), by simp [c.2]⟩
            by_cases hvu : v.1 = u
            · have hstep : Relation.ReflTransGen
                  (fun x y : V ↦ ∃ h : x ≠ r,
                    (if hv : x = u then w.1 else
                      (p'.1 ⟨⟨x, hv⟩, fun h' ↦ h (congrArg Subtype.val h')⟩).1) = y)
                  v.1 w.1 := Relation.ReflTransGen.single ⟨v.2, by simp [hvu]⟩
              by_cases hwr : w = r'
              · have hwr1 : w.1 = r := congrArg Subtype.val hwr
                exact Relation.ReflTransGen.single ⟨v.2, by simp [hvu, hwr1]⟩
              · exact hstep.trans (hproj w r' (p'.2.1 ⟨w, hwr⟩))
            · exact hproj ⟨v.1, hvu⟩ r'
                (p'.2.1 ⟨⟨v.1, hvu⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩)
          · intro x
            by_cases hxu : x = u
            · subst x; rw [hcu0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro v _; dsimp only; split_ifs <;> [exact w.2; exact (p'.1 _).2]
            · let x' : V' := ⟨x, hxu⟩
              let f' : {v : V // v ≠ r} → V := fun v ↦
                if hv : v.1 = u then w.1 else
                  (p'.1 ⟨⟨v.1, hv⟩, fun h ↦ v.2 (congrArg Subtype.val h)⟩).1
              have hcard_eq : ((Finset.univ.filter fun v ↦ f' v = x).erase ⟨u, hu_ne⟩).card =
                  cw x' := by
                rw [← card_filter_sub_eq_erase hu_ne f' x, ← p'.2.2 x']
                congr 1; ext v
                simp only [mem_filter, mem_univ, true_and, f', v.1.2, ↓reduceDIte, x']
                have hv_eq : (⟨⟨v.1.1, v.1.2⟩, fun h ↦ v.2 (Subtype.ext (congrArg Subtype.val h))⟩ :
                    {v : V' // v ≠ r'}) = v := rfl
                rw [hv_eq]; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
              by_cases hxw : x' = w
              · have hxw1 : w.1 = x := (congrArg Subtype.val hxw).symm
                have hmem : ⟨u, hu_ne⟩ ∈ Finset.univ.filter fun v ↦ f' v = x :=
                  mem_filter.mpr ⟨mem_univ _, by simp [f', hxw1]⟩
                rw [Finset.card_erase_of_mem hmem] at hcard_eq
                have hpos_f := Finset.card_pos.mpr ⟨_, hmem⟩
                dsimp only [cw] at hcard_eq; simp only [hxw, ↓reduceIte] at hcard_eq
                have hcw_eq : c w.1 = c x := by rw [hxw1]
                change (Finset.univ.filter fun v ↦ f' v = x).card = c x
                omega
              · have hne_wx : w.1 ≠ x := fun h ↦ hxw (Subtype.ext h.symm)
                rw [Finset.erase_eq_of_notMem (by rw [mem_filter]; simp [f', hne_wx])] at hcard_eq
                simpa [cw, hxw] using hcard_eq
        have hFw : F = (if w = r' then c r - 1 else c w.1) *
            ((cw r' - 1).factorial * ∏ x ∈ Finset.univ.erase r', (cw x).factorial) := by
          have hprod_V : ∏ v ∈ Finset.univ.erase r, (c v).factorial =
              ∏ x ∈ Finset.univ.erase r', (c x.1).factorial := by
            rw [← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hu_ne, mem_univ u⟩),
              hcu0, Nat.factorial_zero, one_mul]
            refine Finset.prod_bij (fun v hv ↦ ⟨v, (mem_erase.mp hv).1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro v hv; rw [mem_erase] at hv ⊢
              exact ⟨fun h ↦ (mem_erase.mp hv.2).1 (congrArg Subtype.val h), mem_univ _⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro x hx; rw [mem_erase] at hx
              exact ⟨x.1, mem_erase.mpr ⟨x.2, mem_erase.mpr
                ⟨fun h ↦ hx.1 (Subtype.ext h), mem_univ _⟩⟩, rfl⟩
          dsimp only [F]; rw [hprod_V]
          by_cases hw : w = r'
          · subst hw; simp only [↓reduceIte, cw]
            have hprod_eq : ∏ x ∈ Finset.univ.erase r',
                  (if x = r' then c x.1 - 1 else c x.1).factorial =
                ∏ x ∈ Finset.univ.erase r', (c x.1).factorial :=
              Finset.prod_congr rfl fun x hx ↦ by simp [(mem_erase.mp hx).1]
            rw [hprod_eq]
            have hsub : c r - 1 = (c r - 1 - 1) + 1 := by have := hvalid.1 rfl; omega
            conv_lhs => rw [hsub, Nat.factorial_succ]
            rw [← hsub]; ring
          · simp only [hw, ↓reduceIte]
            have hcr_eq : cw r' = c r := by simp [cw, Ne.symm hw]; rfl
            rw [hcr_eq]
            have hw_mem : w ∈ Finset.univ.erase r' := mem_erase.mpr ⟨hw, mem_univ w⟩
            rw [← Finset.mul_prod_erase _ (fun x : V' ↦ (c x.1).factorial) hw_mem,
              ← Finset.mul_prod_erase _ (fun x : V' ↦ (cw x).factorial) hw_mem]
            have hprod_rest : ∏ x ∈ (Finset.univ.erase r').erase w, (cw x).factorial =
                ∏ x ∈ (Finset.univ.erase r').erase w, (c x.1).factorial :=
              Finset.prod_congr rfl fun x hx ↦ by simp [cw, (mem_erase.mp hx).1]
            rw [hprod_rest, show cw w = c w.1 - 1 by simp [cw]]
            have hfac_w : (c w.1).factorial = c w.1 * (c w.1 - 1).factorial := by
              have hsub : c w.1 = (c w.1 - 1) + 1 := by omega
              conv_lhs => rw [hsub, Nat.factorial_succ]
              rw [← hsub]
            rw [hfac_w]; ring
        rw [heq_Sw, hFw]
        have hih := ih hV' r' cw hcw_r hcw_sum; rw [Nat.card_eq_fintype_card] at hih
        calc Fintype.card Sw *
              ((if w = r' then c r - 1 else c w.1) *
                ((cw r' - 1).factorial * ∏ x ∈ Finset.univ.erase r', (cw x).factorial))
            = (if w = r' then c r - 1 else c w.1) *
                (Fintype.card Sw *
                  ((cw r' - 1).factorial * ∏ x ∈ Finset.univ.erase r', (cw x).factorial)) := by ring
          _ = (if w = r' then c r - 1 else c w.1) * k.factorial := by rw [hih]; simp
      · have hcoef : (if w = r' then c r - 1 else c w.1) = 0 := by
          split_ifs with hw
          · have : ¬ (2 ≤ c r) := fun h ↦ hvalid ⟨fun _ ↦ h, fun h' ↦ absurd hw h'⟩; omega
          · have : ¬ (1 ≤ c w.1) := fun h ↦ hvalid ⟨fun h' ↦ absurd h' hw, fun _ ↦ h⟩; omega
        have hemp : IsEmpty {p : S // p.1 ⟨u, hu_ne⟩ = w.1} := ⟨fun ⟨p, hpw⟩ ↦ by
          by_cases hw : w = r'
          · have hcr1 : c r = 1 := by
              have : ¬ (2 ≤ c r) := fun h ↦ hvalid ⟨fun _ ↦ h, fun h' ↦ absurd hw h'⟩; omega
            rw [congrArg Subtype.val hw] at hpw
            have hlt : 1 < (Finset.univ.erase r).card := by
              rw [Finset.card_erase_of_mem (mem_univ r), Finset.card_univ, hV]; omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
            obtain ⟨v₀, hv₀r, hv₀u⟩ : ∃ v : V, v ≠ r ∧ v ≠ u :=
              if hau : a = u then ⟨b, (mem_erase.mp hb).1, fun hbu ↦ hab (hau.trans hbu.symm)⟩
              else ⟨a, (mem_erase.mp ha).1, hau⟩
            have hstep : ∀ y, Relation.ReflTransGen
                (fun x y : V ↦ ∃ h : x ≠ r, p.1 ⟨x, h⟩ = y) v₀ y → y ≠ u := fun y hy ↦ by
              induction hy with
              | refl => exact hv₀u
              | @tail _ _ _ hde _ => rcases hde with ⟨_, rfl⟩; exact hno_u p _
            rcases Relation.ReflTransGen.cases_tail (p.2.1 ⟨v₀, hv₀r⟩) with h | ⟨z, hz, hzr, hpz⟩
            · exact hv₀r h.symm
            · have hne_uz : (⟨u, hu_ne⟩ : {v : V // v ≠ r}) ≠ ⟨z, hzr⟩ :=
                fun h ↦ hstep z hz (congrArg Subtype.val h).symm
              have hcard2 : 2 ≤ (Finset.univ.filter fun x : {v : V // v ≠ r} ↦ p.1 x = r).card := by
                calc 2 = ({⟨u, hu_ne⟩, ⟨z, hzr⟩} : Finset {v : V // v ≠ r}).card :=
                      (Finset.card_pair hne_uz).symm
                  _ ≤ _ := Finset.card_le_card fun x hx ↦ by
                      rw [mem_insert, mem_singleton] at hx
                      rw [mem_filter]; exact ⟨mem_univ _, hx.elim (· ▸ hpw) (· ▸ hpz)⟩
              rw [p.2.2 r, hcr1] at hcard2; omega
          · have hcw0 : c w.1 = 0 := by
              have : ¬ (1 ≤ c w.1) := fun h ↦ hvalid ⟨fun h' ↦ absurd h' hw, fun _ ↦ h⟩; omega
            have hpos : 0 < (Finset.univ.filter fun x : {v : V // v ≠ r} ↦ p.1 x = w.1).card :=
              Finset.card_pos.mpr ⟨⟨u, hu_ne⟩, mem_filter.mpr ⟨mem_univ _, hpw⟩⟩
            rw [p.2.2 w.1, hcw0] at hpos; exact Nat.lt_irrefl 0 hpos⟩
        rw [hcoef, Fintype.card_eq_zero, zero_mul, zero_mul]
    rw [hpart, Finset.sum_mul, Finset.sum_congr rfl fun w _ ↦ hterm_w w, ← Finset.sum_mul]
    have hsum_coef : ∑ w : V', (if w = r' then c r - 1 else c w.1) = k + 1 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ r')] at hsumV' ⊢
      simp only [↓reduceIte]
      have hrest : ∑ w ∈ Finset.univ.erase r', (if w = r' then c r - 1 else c w.1) =
          ∑ w ∈ Finset.univ.erase r', c w.1 :=
        Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hw).1
      have hcr' : c r'.1 = c r := rfl
      rw [hrest]; change (c r - 1) + _ = _; omega
    rw [hsum_coef, show k + 3 - 2 = k + 1 by omega, Nat.factorial_succ]

/-! ### 3. Permutation-Level BEST Theorem for Balanced Directed Multigraphs -/

/-- Out-degree of vertex `v` in a directed multigraph `(src, dst : E → V)`. -/
def outdeg {V E : Type*} [Fintype E] [DecidableEq V] (src : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E ↦ src e = v).card

/-- Definitional unfolding of `outdeg`. -/
theorem outdeg_def {V E : Type*} [Fintype E] [DecidableEq V] (src : E → V) (v : V) :
    outdeg src v = (Finset.univ.filter fun e : E ↦ src e = v).card := by
  unfold outdeg; rfl

/-- In-degree of vertex `v` in a directed multigraph `(src, dst : E → V)`. -/
def indeg {V E : Type*} [Fintype E] [DecidableEq V] (dst : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e : E ↦ dst e = v).card

/-- Definitional unfolding of `indeg`. -/
theorem indeg_def {V E : Type*} [Fintype E] [DecidableEq V] (dst : E → V) (v : V) :
    indeg dst v = (Finset.univ.filter fun e : E ↦ dst e = v).card := by
  unfold indeg; rfl

/-- Predicate that a permutation `σ : Equiv.Perm E` is a single Eulerian cycle of the directed
multigraph `(src, dst : E → V)`. -/
def IsEulerianPerm {V E : Type*} (src dst : E → V) (σ : Equiv.Perm E) : Prop :=
  TauCeti.orbitCount σ = 1 ∧ ∀ e : E, src (σ e) = dst e

/-- Unfolding equivalence for `IsEulerianPerm`. -/
theorem isEulerianPerm_iff {V E : Type*} (src dst : E → V) (σ : Equiv.Perm E) :
    IsEulerianPerm src dst σ ↔ TauCeti.orbitCount σ = 1 ∧ ∀ e : E, src (σ e) = dst e := Iff.rfl

private lemma finRotate_val_of_lt {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) :
    (finRotate n i).1 = i.1 + 1 := by
  cases n with
  | zero => omega
  | succ m => exact coe_finRotate_of_ne_last fun h ↦ by have : i.1 = m := congrArg Fin.val h; omega

private lemma finRotate_eq_zero_of_last {n : ℕ} (i : Fin n) (hi : i.1 + 1 = n) :
    finRotate n i = ⟨0, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    exact (congrArg (finRotate (m + 1)) (Fin.ext (show i.1 = m by omega) :
      i = ⟨m, Nat.lt_succ_self m⟩)).trans finRotate_last'

private lemma finRotate_pow_zero {n : ℕ} (hn : 0 < n) :
    ∀ k : ℕ, (hk : k < n) → (finRotate n ^ k) ⟨0, hn⟩ = ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero hn k (by omega)]
    exact Fin.ext (finRotate_val_of_lt ⟨k, by omega⟩ hk)

private lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    ∀ k : ℕ, ∀ a : α, (e.permCongr σ ^ k) (e a) = e ((σ ^ k) a)
  | 0, _ => by simp
  | k + 1, a => by
    rw [pow_succ', Equiv.Perm.mul_apply, permCongr_pow_apply e σ k a, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, pow_succ', Equiv.Perm.mul_apply]

private lemma sum_outdeg_eq_card {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src : E → V) : ∑ v : V, outdeg src v = Fintype.card E := by
  classical
  simp_rw [outdeg_def]
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)),
    show Finset.univ.biUnion (fun v : V ↦ Finset.univ.filter fun e : E ↦ src e = v) = Finset.univ
      from by ext e; simp, Finset.card_univ]

private lemma sum_range_filter_eq {V : Type*} [Fintype V] [DecidableEq V] (f : ℕ → V) (n : ℕ) :
    ∑ v : V, ((Finset.range n).filter fun i ↦ f i = v).card = n := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)),
    show Finset.univ.biUnion (fun v : V ↦ (Finset.range n).filter fun i ↦ f i = v) =
      Finset.range n from by ext i; simp, Finset.card_range]

private lemma card_filter_equiv_src {V E α : Type*} [DecidableEq V] [Fintype E] [Fintype α]
    (src : E → V) (P : α ≃ E) (v : V) :
    (Finset.univ.filter fun i : α ↦ src (P i) = v).card = outdeg src v := by
  rw [outdeg_def]
  refine Finset.card_bij (fun i _ ↦ P i) (fun i hi ↦ mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ P.injective h) fun e he ↦
    ⟨P.symm e, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp he).2⟩,
      P.apply_symm_apply e⟩

private noncomputable def singleCycleEquiv {E : Type*} [Fintype E]
    (σ : Equiv.Perm E) (hσ : TauCeti.orbitCount σ = 1) (e₀ : E) : Fin (Fintype.card E) ≃ E := by
  have hsame := TauCeti.orbitCount_le_one_iff.mp (le_of_eq hσ)
  let f : Fin (Fintype.card E) → E := fun i ↦ (σ ^ i.1) e₀
  have haux : ∀ i j : Fin (Fintype.card E), i.1 < j.1 → f i = f j → False := by
    intro i j hlt hij; let d := j.1 - i.1
    have hfix : (σ ^ d) e₀ = e₀ := (σ ^ i.1).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i.1 + d = j.1 by omega]; exact hij.symm
    have hsurj : Function.Surjective (fun k : Fin d ↦ (σ ^ k.1) e₀) := by
      intro x; obtain ⟨z, hz⟩ := hsame e₀ x
      have hnn : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (by omega))
      have hz_d : ∀ q : ℤ, (σ ^ ((d : ℤ) * q)) e₀ = e₀ := fun q ↦ by
        rw [zpow_mul]; have hpow : (σ ^ (d : ℤ)) e₀ = e₀ := by rw [zpow_natCast]; exact hfix
        induction q with
        | zero => simp
        | succ _ ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hpow, ih]
        | pred _ ih =>
          have hinv : (σ ^ (d : ℤ))⁻¹ e₀ = e₀ := (σ ^ (d : ℤ)).injective <| by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
            exact hpow.symm
          rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
      have h1 : (σ ^ ((z % (d : ℤ)) + (d : ℤ) * (z / d))) e₀ = x := by
        rw [add_comm, Int.mul_ediv_add_emod]; exact hz
      rw [zpow_add, Equiv.Perm.mul_apply, hz_d] at h1
      have hlt_d := Int.emod_lt_of_pos z (Int.natCast_pos.mpr (by omega : 0 < d))
      refine ⟨⟨(z % (d : ℤ)).toNat, by omega⟩, ?_⟩
      dsimp only; rw [← zpow_natCast, Int.toNat_of_nonneg hnn]; exact h1
    have hle : Fintype.card E ≤ d := by simpa using Fintype.card_le_of_surjective _ hsurj
    omega
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
    · exact haux i j hlt hij
    · exact haux j i hlt hij.symm
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

private lemma singleCycleEquiv_apply {E : Type*} [Fintype E]
    (σ : Equiv.Perm E) (hσ : TauCeti.orbitCount σ = 1) (e₀ : E) (i : Fin (Fintype.card E)) :
    singleCycleEquiv σ hσ e₀ i = (σ ^ i.1) e₀ := rfl

private lemma singleCycleEquiv_zero {E : Type*} [Fintype E]
    (σ : Equiv.Perm E) (hσ : TauCeti.orbitCount σ = 1) (e₀ : E) :
    singleCycleEquiv σ hσ e₀ ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ = e₀ := by
  simp [singleCycleEquiv_apply]

private lemma singleCycleEquiv_finRotate {E : Type*} [Fintype E]
    (σ : Equiv.Perm E) (hσ : TauCeti.orbitCount σ = 1) (e₀ : E) (i : Fin (Fintype.card E)) :
    singleCycleEquiv σ hσ e₀ (finRotate (Fintype.card E) i) = σ (singleCycleEquiv σ hσ e₀ i) := by
  have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  by_cases hi : i.1 + 1 < Fintype.card E
  · rw [singleCycleEquiv_apply, singleCycleEquiv_apply, finRotate_val_of_lt i hi,
      pow_succ', Equiv.Perm.mul_apply]
  · have hilast : i.1 + 1 = Fintype.card E := by omega
    rw [finRotate_eq_zero_of_last i hilast, singleCycleEquiv_zero]
    have hfix : (σ ^ Fintype.card E) e₀ = e₀ := by
      obtain ⟨j, hj⟩ := (singleCycleEquiv σ hσ e₀).surjective ((σ ^ Fintype.card E) e₀)
      by_cases hj0 : j.1 = 0
      · rw [← hj, singleCycleEquiv_apply, hj0, pow_zero, Equiv.Perm.one_apply]
      · exfalso
        have h1 : (σ ^ (Fintype.card E - j.1)) e₀ = e₀ := (σ ^ j.1).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add,
            show j.1 + (Fintype.card E - j.1) = Fintype.card E by omega]
          simpa [singleCycleEquiv_apply] using hj.symm
        have h2 := congrArg Fin.val ((singleCycleEquiv σ hσ e₀).injective
          (a₁ := ⟨Fintype.card E - j.1, by omega⟩) (a₂ := ⟨0, hm⟩)
          (by simp [singleCycleEquiv_apply, h1]))
        have := j.2
        simp only at h2
        omega
    have hpow_m : σ ^ Fintype.card E = 1 := by
      ext x; obtain ⟨j, rfl⟩ := (singleCycleEquiv σ hσ e₀).surjective x
      rw [singleCycleEquiv_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
        Equiv.Perm.mul_apply, hfix, Equiv.Perm.one_apply]
    rw [singleCycleEquiv_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hilast, hpow_m,
      Equiv.Perm.one_apply]

private structure GoodExitOrders {V E : Type*} [DecidableEq V] [Fintype E]
    (src dst : E → V) (e₀ : E) (hpos : ∀ v : V, 0 < outdeg src v) where
  ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}
  root_first : (ord (src e₀) ⟨0, hpos (src e₀)⟩).1 = e₀
  acyclic : IsAcyclicParent (src e₀) fun v ↦
    dst (ord v.1 ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1

private lemma GoodExitOrders.ext {V E : Type*} [DecidableEq V] [Fintype E]
    {src dst : E → V} {e₀ : E} {hpos : ∀ v : V, 0 < outdeg src v}
    {G₁ G₂ : GoodExitOrders src dst e₀ hpos} (h : G₁.ord = G₂.ord) : G₁ = G₂ := by
  cases G₁; cases G₂; congr

section Best
variable {V E : Type*} [DecidableEq V] [Fintype E]

private def greedyStep (src dst : E → V) (e₀ : E)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}) (st : E × (V → ℕ)) : E × (V → ℕ) :=
  let v := dst st.1
  if h : st.2 v < outdeg src v then
    ((ord v ⟨st.2 v, h⟩).1, Function.update st.2 v (st.2 v + 1))
  else (e₀, st.2)

private def greedyState (src dst : E → V) (e₀ : E)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}) (k : ℕ) : E × (V → ℕ) :=
  (greedyStep src dst e₀ ord)^[k] (e₀, Function.update (fun _ ↦ 0) (src e₀) 1)

private abbrev greedyEdge (src dst : E → V) (e₀ : E)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}) (k : ℕ) : E :=
  (greedyState src dst e₀ ord k).1

private abbrev greedyCount (src dst : E → V) (e₀ : E)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}) (k : ℕ) : V → ℕ :=
  (greedyState src dst e₀ ord k).2

private lemma greedyState_succ_of_lt (src dst : E → V) (e₀ : E)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v}) (k : ℕ)
    (h : greedyCount src dst e₀ ord k (dst (greedyEdge src dst e₀ ord k)) <
      outdeg src (dst (greedyEdge src dst e₀ ord k))) :
    greedyState src dst e₀ ord (k + 1) =
      ((ord (dst (greedyEdge src dst e₀ ord k))
          ⟨greedyCount src dst e₀ ord k (dst (greedyEdge src dst e₀ ord k)), h⟩).1,
        Function.update (greedyCount src dst e₀ ord k) (dst (greedyEdge src dst e₀ ord k))
          (greedyCount src dst e₀ ord k (dst (greedyEdge src dst e₀ ord k)) + 1)) := by
  unfold greedyState; rw [Function.iterate_succ_apply']
  change greedyStep src dst e₀ ord (greedyState src dst e₀ ord k) = _
  unfold greedyStep; dsimp only; split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma greedyWalk_invariants (src dst : E → V) (e₀ : E) (hpos : ∀ v : V, 0 < outdeg src v)
    (ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v})
    (h0 : (ord (src e₀) ⟨0, hpos (src e₀)⟩).1 = e₀) :
    ∀ k : ℕ,
      (∀ i < k, greedyCount src dst e₀ ord i (dst (greedyEdge src dst e₀ ord i)) <
        outdeg src (dst (greedyEdge src dst e₀ ord i))) →
      (∀ v : V, greedyCount src dst e₀ ord k v ≤ outdeg src v) ∧
      (∀ v : V, greedyCount src dst e₀ ord k v =
        ((Finset.range (k + 1)).filter fun i ↦ src (greedyEdge src dst e₀ ord i) = v).card) ∧
      (∀ i < k, src (greedyEdge src dst e₀ ord (i + 1)) = dst (greedyEdge src dst e₀ ord i)) ∧
      (∀ i ≤ k, ∀ (j : ℕ),
        j = ((Finset.range i).filter fun l ↦
          src (greedyEdge src dst e₀ ord l) = src (greedyEdge src dst e₀ ord i)).card →
        ∃ hj : j < outdeg src (src (greedyEdge src dst e₀ ord i)),
          greedyEdge src dst e₀ ord i = (ord (src (greedyEdge src dst e₀ ord i)) ⟨j, hj⟩).1) ∧
      (∀ i₁ ≤ k, ∀ i₂ ≤ k, greedyEdge src dst e₀ ord i₁ = greedyEdge src dst e₀ ord i₂ → i₁ = i₂) ∧
      (∀ v : V, ∀ l : Fin (outdeg src v),
        l.1 < greedyCount src dst e₀ ord k v ↔
          ∃ i ≤ k, greedyEdge src dst e₀ ord i = (ord v l).1) := by
  intro k; induction k with
  | zero =>
    intro _; have he0 : greedyEdge src dst e₀ ord 0 = e₀ := rfl
    refine ⟨?_, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_, fun _ h1 _ h2 _ ↦ by omega, ?_⟩
    · intro v; change Function.update (fun _ ↦ 0) (src e₀) 1 v ≤ outdeg src v
      by_cases hv : v = src e₀
      · subst hv; rw [Function.update_self]; exact hpos (src e₀)
      · rw [Function.update_of_ne hv]; exact Nat.zero_le _
    · intro v; change Function.update (fun _ ↦ 0) (src e₀) 1 v =
        ((Finset.range 1).filter fun i ↦ src (greedyEdge src dst e₀ ord i) = v).card
      rw [Finset.range_one, Finset.filter_singleton, he0]
      by_cases hv : v = src e₀
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    · intro i hi j hj; have hi0 : i = 0 := by omega
      subst hi0; simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty] at hj
      subst hj; exact ⟨hpos (src e₀), h0.symm⟩
    · intro v l; change l.1 < Function.update (fun _ ↦ 0) (src e₀) 1 v ↔ _
      refine ⟨fun hl ↦ ?_, fun ⟨i, hi, hwi⟩ ↦ ?_⟩
      · by_cases hv : v = src e₀
        · subst hv; rw [Function.update_self] at hl
          rw [show l = ⟨0, hpos (src e₀)⟩ from Fin.ext (Nat.lt_one_iff.mp hl), h0]
          exact ⟨0, le_rfl, rfl⟩
        · rw [Function.update_of_ne hv] at hl; omega
      · have hi0 : i = 0 := by omega
        subst hi0; rw [he0] at hwi
        have hv : src e₀ = v := by rw [hwi]; exact (ord v l).2
        subst hv
        rw [(ord (src e₀)).injective (Subtype.ext (hwi.symm.trans h0.symm)), Function.update_self]
        exact Nat.zero_lt_one
  | succ k ih =>
    intro hvalid
    obtain ⟨hu_le, hu_card, hchain, hord_at, hinj, hused⟩ :=
      ih fun i hi ↦ hvalid i (Nat.lt_succ_of_lt hi)
    have hstep_lt := hvalid k (Nat.lt_succ_self k)
    have hst_succ := greedyState_succ_of_lt src dst e₀ ord k hstep_lt
    let v₀ := dst (greedyEdge src dst e₀ ord k)
    have hw_succ : greedyEdge src dst e₀ ord (k + 1) =
        (ord v₀ ⟨greedyCount src dst e₀ ord k v₀, hstep_lt⟩).1 := congrArg Prod.fst hst_succ
    have hu_succ : greedyCount src dst e₀ ord (k + 1) =
        Function.update (greedyCount src dst e₀ ord k) v₀ (greedyCount src dst e₀ ord k v₀ + 1) :=
      congrArg Prod.snd hst_succ
    have hsrc_succ : src (greedyEdge src dst e₀ ord (k + 1)) = v₀ := by
      rw [hw_succ]; exact (ord v₀ _).2
    have hnew : ∀ i ≤ k, greedyEdge src dst e₀ ord i ≠ greedyEdge src dst e₀ ord (k + 1) :=
      fun i hi heq ↦ Nat.lt_irrefl _ ((hused v₀ ⟨greedyCount src dst e₀ ord k v₀, hstep_lt⟩).mpr
        ⟨i, hi, heq.trans hw_succ⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; rw [hu_succ]; by_cases hv : v = v₀
      · subst hv; rw [Function.update_self]; exact Nat.succ_le_of_lt hstep_lt
      · rw [Function.update_of_ne hv]; exact hu_le v
    · intro v; rw [hu_succ, Finset.range_add_one, Finset.filter_insert]
      by_cases hv : v = v₀
      · subst hv; simp only [Function.update_self, hsrc_succ, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp), hu_card v₀]
      · simp only [Function.update_of_ne hv, hsrc_succ, Ne.symm hv, ↓reduceIte]; exact hu_card v
    · intro i hi; by_cases hik : i < k
      · exact hchain i hik
      · have hik' : i = k := by omega
        subst hik'; exact hsrc_succ
    · intro i hi j hj; by_cases hik : i ≤ k
      · exact hord_at i hik j hj
      · have hik' : i = k + 1 := by omega
        subst hik'; rw [hsrc_succ] at hj ⊢; rw [← hu_card v₀] at hj; subst hj
        exact ⟨hstep_lt, hw_succ⟩
    · intro i₁ h1 i₂ h2 heq; by_cases hi1 : i₁ ≤ k <;> by_cases hi2 : i₂ ≤ k
      · exact hinj i₁ hi1 i₂ hi2 heq
      · have h2' : i₂ = k + 1 := by omega
        subst h2'; exact absurd heq (hnew i₁ hi1)
      · have h1' : i₁ = k + 1 := by omega
        subst h1'; exact absurd heq.symm (hnew i₂ hi2)
      · omega
    · intro v l; rw [hu_succ]; by_cases hv : v = v₀
      · subst hv; simp only [Function.update_self]; refine ⟨fun hl ↦ ?_, fun ⟨i, hi, hwi⟩ ↦ ?_⟩
        · by_cases hlt : l.1 < greedyCount src dst e₀ ord k v₀
          · obtain ⟨i, hi, hwi⟩ := (hused v₀ l).mp hlt; exact ⟨i, Nat.le_succ_of_le hi, hwi⟩
          · rw [show l = ⟨greedyCount src dst e₀ ord k v₀, hstep_lt⟩ from
              Fin.ext (show l.1 = greedyCount src dst e₀ ord k v₀ by omega)]
            exact ⟨k + 1, le_rfl, hw_succ⟩
        · by_cases hik : i ≤ k
          · have := (hused v₀ l).mpr ⟨i, hik, hwi⟩; omega
          · have hik' : i = k + 1 := by omega
            subst hik'; rw [hw_succ] at hwi
            rw [(ord v₀).injective (Subtype.ext hwi.symm)]; exact Nat.lt_succ_self _
      · simp only [Function.update_of_ne hv]; refine ⟨fun hl ↦ ?_, fun ⟨i, hi, hwi⟩ ↦ ?_⟩
        · obtain ⟨i, hi, hwi⟩ := (hused v l).mp hl; exact ⟨i, Nat.le_succ_of_le hi, hwi⟩
        · by_cases hik : i ≤ k
          · exact (hused v l).mpr ⟨i, hik, hwi⟩
          · have hik' : i = k + 1 := by omega
            subst hik'; exact absurd (by rw [← hsrc_succ, hwi]; exact (ord v l).2 : v₀ = v).symm hv

omit [Fintype E] in
private lemma walk_flow_balance (src dst : E → V) (w : ℕ → E) :
    ∀ k : ℕ, (∀ i < k, src (w (i + 1)) = dst (w i)) → ∀ v : V,
      ((Finset.range (k + 1)).filter fun i ↦ src (w i) = v).card +
        (if dst (w k) = v then 1 else 0) =
      ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = v).card +
        (if src (w 0) = v then 1 else 0)
  | 0, _, v => by
    rw [Finset.range_one, Finset.filter_singleton, Finset.filter_singleton]
    by_cases hs : src (w 0) = v <;> by_cases hd : dst (w 0) = v <;> simp [hs, hd]
  | k + 1, hchain, v => by
    have ih := walk_flow_balance src dst w k (fun i hi ↦ hchain i (Nat.lt_succ_of_lt hi)) v
    have h1 : k + 1 ∉ (Finset.range (k + 1)).filter (fun i ↦ src (w i) = v) := by simp
    have h2 : k + 1 ∉ (Finset.range (k + 1)).filter (fun i ↦ dst (w i) = v) := by simp
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert,
      hchain k (Nat.lt_succ_self k)]
    by_cases ha : dst (w k) = v <;> by_cases hb : dst (w (k + 1)) = v <;>
      simp only [ha, hb, ↓reduceIte, Finset.card_insert_of_notMem h1,
        Finset.card_insert_of_notMem h2] at ih ⊢ <;> omega

private lemma greedyWalk_valid_all [Finite V] (src dst : E → V) (e₀ : E)
    (hbal : ∀ v : V, outdeg src v = indeg dst v) (hpos : ∀ v : V, 0 < outdeg src v)
    (ord : GoodExitOrders src dst e₀ hpos) :
    ∀ k : ℕ, k + 1 < Fintype.card E →
      greedyCount src dst e₀ ord.ord k (dst (greedyEdge src dst e₀ ord.ord k)) <
        outdeg src (dst (greedyEdge src dst e₀ ord.ord k)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨hu_le, hu_card, hchain, _, hinj, hused⟩ :=
      greedyWalk_invariants src dst e₀ hpos ord.ord ord.root_first k fun i hi ↦ ih i hi (by omega)
    let w := greedyEdge src dst e₀ ord.ord; let u := greedyCount src dst e₀ ord.ord
    have hw0 : w 0 = e₀ := rfl
    have hin_le : ∀ v : V,
        ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = v).card ≤ indeg dst v := fun v ↦ by
      rw [indeg_def]
      calc ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = v).card
          = (((Finset.range (k + 1)).filter fun i ↦ dst (w i) = v).image w).card :=
            (Finset.card_image_of_injOn fun i₁ h1 i₂ h2 heq ↦ by
              rw [mem_coe, mem_filter, mem_range] at h1 h2
              exact hinj i₁ (by omega) i₂ (by omega) heq).symm
        _ ≤ _ := Finset.card_le_card fun e he ↦ by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp he
            rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, hi.2⟩
    by_contra hnot; push Not at hnot
    have hbal_k := walk_flow_balance src dst w k hchain
    have hdst_eq : dst (w k) = src e₀ := by
      by_contra hne; have hf := hbal_k (dst (w k))
      have huc : ((Finset.range (k + 1)).filter fun i ↦ src (w i) = dst (w k)).card =
          u k (dst (w k)) := (hu_card (dst (w k))).symm
      rw [hw0, huc] at hf; simp only [↓reduceIte, Ne.symm hne] at hf
      have := hin_le (dst (w k)); have := hbal (dst (w k))
      have : outdeg src (dst (w k)) ≤ u k (dst (w k)) := hnot; omega
    have hu_full_root : u k (src e₀) = outdeg src (src e₀) := by
      have : u k (src e₀) ≤ outdeg src (src e₀) := hu_le (src e₀)
      have h2 : outdeg src (dst (w k)) ≤ u k (dst (w k)) := hnot
      rw [hdst_eq] at h2; omega
    have hu_eq_in : ∀ v : V,
        u k v = ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = v).card := by
      intro v; have hf := hbal_k v
      have huc : ((Finset.range (k + 1)).filter fun i ↦ src (w i) = v).card = u k v :=
        (hu_card v).symm
      rw [hw0, hdst_eq, huc] at hf; omega
    have hall_reach : ∀ a : V, Relation.ReflTransGen
        (fun x y : V ↦ ∃ _ : x ≠ src e₀,
          dst (ord.ord x ⟨outdeg src x - 1, Nat.sub_lt (hpos x) Nat.one_pos⟩).1 = y)
        a (src e₀) → u k a = outdeg src a := fun a ha ↦ by
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact hu_full_root
      | @head a _ hab _ ihb =>
        rcases hab with ⟨_, rfl⟩
        let e_last := (ord.ord a ⟨outdeg src a - 1, Nat.sub_lt (hpos a) Nat.one_pos⟩).1
        let x := dst e_last
        have hsub : ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = x).image w ⊆
            Finset.univ.filter fun e : E ↦ dst e = x := fun e he ↦ by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp he
          rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, hi.2⟩
        have hcard_img : (((Finset.range (k + 1)).filter fun i ↦ dst (w i) = x).image w).card =
            (Finset.univ.filter fun e : E ↦ dst e = x).card := by
          rw [Finset.card_image_of_injOn (fun i₁ h1 i₂ h2 heq ↦ by
            rw [mem_coe, mem_filter, mem_range] at h1 h2
            exact hinj i₁ (by omega) i₂ (by omega) heq), ← hu_eq_in x, ihb, hbal x, indeg_def]
        have hmem : e_last ∈ ((Finset.range (k + 1)).filter fun i ↦ dst (w i) = x).image w := by
          rw [Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm), mem_filter]
          exact ⟨mem_univ _, rfl⟩
        obtain ⟨i, hi, hwi⟩ := mem_image.mp hmem; rw [mem_filter, mem_range] at hi
        have : outdeg src a - 1 < u k a :=
          (hused a ⟨outdeg src a - 1, Nat.sub_lt (hpos a) Nat.one_pos⟩).mpr ⟨i, by omega, hwi⟩
        have : u k a ≤ outdeg src a := hu_le a; omega
    have hall_full : ∀ v : V, u k v = outdeg src v := fun v ↦
      if hvr : v = src e₀ then hvr ▸ hu_full_root else hall_reach v (ord.acyclic ⟨v, hvr⟩)
    have hsum_u : ∑ v : V, u k v = k + 1 := by
      have : ∀ v : V, u k v = ((Finset.range (k + 1)).filter fun i ↦ src (w i) = v).card := hu_card
      simp_rw [this]; exact sum_range_filter_eq (fun i ↦ src (w i)) (k + 1)
    have : k + 1 = Fintype.card E := by
      rw [← hsum_u, ← sum_outdeg_eq_card src]; exact Finset.sum_congr rfl fun v _ ↦ hall_full v
    omega

private noncomputable def greedyWalkEquiv [Finite V] (src dst : E → V) (e₀ : E)
    (hbal : ∀ v : V, outdeg src v = indeg dst v) (hpos : ∀ v : V, 0 < outdeg src v)
    (ord : GoodExitOrders src dst e₀ hpos) : Fin (Fintype.card E) ≃ E := by
  have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  obtain ⟨_, _, _, _, hinj, _⟩ :=
    greedyWalk_invariants src dst e₀ hpos ord.ord ord.root_first (Fintype.card E - 1)
      fun i hi ↦ greedyWalk_valid_all src dst e₀ hbal hpos ord i (by omega)
  let f : Fin (Fintype.card E) → E := fun i ↦ greedyEdge src dst e₀ ord.ord i.1
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i₁ i₂ heq ↦ Fin.ext (hinj i₁.1 (by omega) i₂.1 (by omega) heq), by simp⟩)

private noncomputable def goodOrdersToEulerian [Fintype V] (src dst : E → V) (e₀ : E)
    (hbal : ∀ v : V, outdeg src v = indeg dst v) (hpos : ∀ v : V, 0 < outdeg src v)
    (ord : GoodExitOrders src dst e₀ hpos) : {σ : Equiv.Perm E // IsEulerianPerm src dst σ} := by
  classical
  have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  let W := greedyWalkEquiv src dst e₀ hbal hpos ord
  refine ⟨W.permCongr (finRotate (Fintype.card E)), ?_, ?_⟩
  · rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]
  · intro e; obtain ⟨i, rfl⟩ := W.surjective e
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    obtain ⟨hu_le, hu_card, hchain, _, hinj, _⟩ :=
      greedyWalk_invariants src dst e₀ hpos ord.ord ord.root_first (Fintype.card E - 1)
        fun j hj ↦ greedyWalk_valid_all src dst e₀ hbal hpos ord j (by omega)
    by_cases hi : i.1 + 1 < Fintype.card E
    · change src (greedyEdge src dst e₀ ord.ord (finRotate (Fintype.card E) i).1) =
        dst (greedyEdge src dst e₀ ord.ord i.1)
      rw [finRotate_val_of_lt i hi]; exact hchain i.1 (by omega)
    · rw [finRotate_eq_zero_of_last i (by omega)]
      change src e₀ = dst (greedyEdge src dst e₀ ord.ord i.1)
      rw [show i.1 = Fintype.card E - 1 by omega]
      let w := greedyEdge src dst e₀ ord.ord; let u := greedyCount src dst e₀ ord.ord
      have hsum_u : ∑ v : V, u (Fintype.card E - 1) v = Fintype.card E := by
        have huc : ∀ v, u (Fintype.card E - 1) v =
            ((Finset.range (Fintype.card E - 1 + 1)).filter fun j ↦ src (w j) = v).card := hu_card
        simp_rw [huc]; rw [sum_range_filter_eq]; omega
      have hu_full : ∀ v : V, u (Fintype.card E - 1) v = outdeg src v := by
        by_contra hnot; push Not at hnot; obtain ⟨v₀, hv₀⟩ := hnot
        have hsum_lt := Finset.sum_lt_sum (fun v _ ↦ hu_le v)
          ⟨v₀, mem_univ v₀, lt_of_le_of_ne (hu_le v₀) hv₀⟩
        rw [hsum_u, sum_outdeg_eq_card src] at hsum_lt; exact Nat.lt_irrefl _ hsum_lt
      have hin_full : ∀ v : V,
          ((Finset.range (Fintype.card E - 1 + 1)).filter fun j ↦ dst (w j) = v).card =
            indeg dst v := fun v ↦ by
        rw [← Finset.card_image_of_injOn (f := w) fun j₁ h1 j₂ h2 heq ↦ by
          rw [mem_coe, mem_filter, mem_range] at h1 h2
          exact hinj j₁ (by omega) j₂ (by omega) heq, indeg_def]
        congr 1; ext e; simp only [mem_image, mem_filter, mem_range, mem_univ, true_and]
        refine ⟨fun ⟨_, ⟨_, hj⟩, hje⟩ ↦ hje ▸ hj, fun he ↦ ?_⟩
        obtain ⟨j, hj⟩ := W.surjective e; have hwj : w j.1 = e := hj
        exact ⟨j.1, ⟨by omega, hwj.symm ▸ he⟩, hwj⟩
      have hf := walk_flow_balance src dst w (Fintype.card E - 1) hchain
        (dst (w (Fintype.card E - 1)))
      have huc_last : ((Finset.range (Fintype.card E - 1 + 1)).filter
          fun j ↦ src (w j) = dst (w (Fintype.card E - 1))).card =
          u (Fintype.card E - 1) (dst (w (Fintype.card E - 1))) := (hu_card _).symm
      rw [huc_last, hu_full, hin_full, ← hbal, show w 0 = e₀ from rfl] at hf
      simp only [↓reduceIte] at hf; change src e₀ = dst (w (Fintype.card E - 1))
      by_contra hne; simp only [hne, ↓reduceIte] at hf; omega

private noncomputable def eulerianToGoodOrders (src dst : E → V) (e₀ : E)
    (hpos : ∀ v : V, 0 < outdeg src v) (σ : {σ : Equiv.Perm E // IsEulerianPerm src dst σ}) :
    GoodExitOrders src dst e₀ hpos := by
  let P := singleCycleEquiv σ.1 σ.2.1 e₀; have hcard_S := card_filter_equiv_src src P
  let ord : ∀ v : V, Fin (outdeg src v) ≃ {e : E // src e = v} := fun v ↦
    let emb := (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P i) = v).orderIsoOfFin
      (hcard_S v)
    { toFun := fun j ↦ ⟨P (emb j).1, (mem_filter.mp (emb j).2).2⟩
      invFun := fun e ↦ emb.symm ⟨P.symm e.1, mem_filter.mpr ⟨mem_univ _, by simpa using e.2⟩⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  refine ⟨ord, ?_, ?_⟩
  · have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    let emb := (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P i) = src e₀).orderIsoOfFin
      (hcard_S (src e₀))
    have h0mem : (⟨0, hm⟩ : Fin (Fintype.card E)) ∈
        Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P i) = src e₀ :=
      mem_filter.mpr ⟨mem_univ _, by rw [singleCycleEquiv_zero]⟩
    have h1 := emb.monotone (show (⟨0, hpos (src e₀)⟩ : Fin (outdeg src (src e₀))) ≤
        emb.symm ⟨⟨0, hm⟩, h0mem⟩ from Nat.zero_le _)
    rw [emb.apply_symm_apply] at h1; change P (emb ⟨0, hpos (src e₀)⟩).1 = e₀
    rw [show (emb ⟨0, hpos (src e₀)⟩).1 = ⟨0, hm⟩ from Fin.ext (Nat.eq_zero_of_le_zero h1),
      singleCycleEquiv_zero]
  · let lastIdx : V → Fin (Fintype.card E) := fun v ↦
      ((Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P i) = v).orderIsoOfFin
        (hcard_S v) ⟨outdeg src v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩).1
    have hlast_max : ∀ v : V, ∀ i : Fin (Fintype.card E), src (P i) = v → i.1 ≤ (lastIdx v).1 := by
      intro v i hi
      let emb := (Finset.univ.filter fun j : Fin (Fintype.card E) ↦ src (P j) = v).orderIsoOfFin
        (hcard_S v)
      have hle : emb.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ ≤
          ⟨outdeg src v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩ := by
        change (emb.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).1 ≤ outdeg src v - 1
        have := (emb.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).2; omega
      have h1 := emb.monotone hle; rw [emb.apply_symm_apply] at h1; exact h1
    have hstep_inc : ∀ v : {v : V // v ≠ src e₀},
        let w := dst (ord v.1 ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1
        w ≠ src e₀ → (lastIdx v.1).1 < (lastIdx w).1 := by
      intro v w hw
      have hsrc_next : src (P (finRotate (Fintype.card E) (lastIdx v.1))) = w := by
        rw [singleCycleEquiv_finRotate, σ.2.2]; rfl
      have hne_zero : finRotate (Fintype.card E) (lastIdx v.1) ≠
          ⟨0, Fintype.card_pos_iff.mpr ⟨e₀⟩⟩ := fun h0 ↦
        hw (by rw [h0, singleCycleEquiv_zero] at hsrc_next; exact hsrc_next.symm)
      have hlt_m : (lastIdx v.1).1 + 1 < Fintype.card E := by
        by_contra hge; exact hne_zero (finRotate_eq_zero_of_last (lastIdx v.1) (by omega))
      have := finRotate_val_of_lt (lastIdx v.1) hlt_m
      have := hlast_max w (finRotate (Fintype.card E) (lastIdx v.1)) hsrc_next; omega
    have hreach_aux : ∀ d : ℕ, ∀ v : {v : V // v ≠ src e₀},
        Fintype.card E - (lastIdx v.1).1 ≤ d →
        Relation.ReflTransGen (fun x y : V ↦ ∃ _ : x ≠ src e₀,
          dst (ord x ⟨outdeg src x - 1, Nat.sub_lt (hpos x) Nat.one_pos⟩).1 = y) v.1 (src e₀) := by
      intro d; induction d with
      | zero => intro v hv; have := (lastIdx v.1).2; omega
      | succ d ih =>
        intro v hv
        let w := dst (ord v.1 ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1
        have h1 : Relation.ReflTransGen (fun x y : V ↦ ∃ _ : x ≠ src e₀,
          dst (ord x ⟨outdeg src x - 1, Nat.sub_lt (hpos x) Nat.one_pos⟩).1 = y) v.1 w :=
          Relation.ReflTransGen.single ⟨v.2, rfl⟩
        by_cases hwr : w = src e₀
        · rw [hwr] at h1; exact h1
        · have hinc : (lastIdx v.1).1 < (lastIdx w).1 := hstep_inc v hwr
          have : (lastIdx w).1 < Fintype.card E := (lastIdx w).2
          exact h1.trans (ih ⟨w, hwr⟩ (by change Fintype.card E - (lastIdx w).1 ≤ d; omega))
    intro v; exact hreach_aux (Fintype.card E) v (Nat.sub_le _ _)

private lemma strictMono_equiv_unique {n : ℕ} {α : Type*} [LinearOrder α]
    (f g : Fin n ≃ α) (hf : StrictMono f) (hg : StrictMono g) : f = g := by
  ext i; suffices h : ∀ k : ℕ, (hk : k < n) → f ⟨k, hk⟩ = g ⟨k, hk⟩ from h i.1 i.2
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨j, hj⟩ := g.surjective (f ⟨k, hk⟩)
      have hj_lt : j.1 < k := by
        by_contra hge
        have h1 := hg.monotone (show (⟨k, hk⟩ : Fin n) ≤ j from by change k ≤ j.1; omega)
        rw [hj] at h1; exact not_le_of_gt hlt h1
      have : j.1 = k := congrArg Fin.val (f.injective ((ih j.1 hj_lt j.2).trans hj)); omega
    · obtain ⟨j, hj⟩ := f.surjective (g ⟨k, hk⟩)
      have hj_lt : j.1 < k := by
        by_contra hge
        have h1 := hf.monotone (show (⟨k, hk⟩ : Fin n) ≤ j from by change k ≤ j.1; omega)
        rw [hj] at h1; exact not_le_of_gt hgt h1
      have : j.1 = k := congrArg Fin.val (g.injective ((ih j.1 hj_lt j.2).symm.trans hj)); omega

private noncomputable def eulerianEquivGoodOrders [Fintype V] (src dst : E → V) (e₀ : E)
    (hbal : ∀ v : V, outdeg src v = indeg dst v) (hpos : ∀ v : V, 0 < outdeg src v) :
    {σ : Equiv.Perm E // IsEulerianPerm src dst σ} ≃ GoodExitOrders src dst e₀ hpos where
  toFun := eulerianToGoodOrders src dst e₀ hpos
  invFun := goodOrdersToEulerian src dst e₀ hbal hpos
  left_inv σ := by
    apply Subtype.ext
    let ord := eulerianToGoodOrders src dst e₀ hpos σ; let P := singleCycleEquiv σ.1 σ.2.1 e₀
    have hval := greedyWalk_valid_all src dst e₀ hbal hpos ord
    have hmatch : ∀ k : ℕ, (hk : k < Fintype.card E) →
        greedyEdge src dst e₀ ord.ord k = P ⟨k, hk⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; cases k with
        | zero => exact (singleCycleEquiv_zero σ.1 σ.2.1 e₀).symm
        | succ k =>
          have hkk : k < Fintype.card E := by omega
          have hst_lt := hval k hk
          have hstep := congrArg Prod.fst (greedyState_succ_of_lt src dst e₀ ord.ord k hst_lt)
          have hwk := ih k (Nat.lt_succ_self k) hkk; let v := dst (P ⟨k, hkk⟩)
          have hrot : finRotate (Fintype.card E) ⟨k, hkk⟩ = ⟨k + 1, hk⟩ :=
            Fin.ext (finRotate_val_of_lt ⟨k, hkk⟩ hk)
          have hsrc_next : src (P ⟨k + 1, hk⟩) = v := by
            rw [← hrot, singleCycleEquiv_finRotate, σ.2.2]
          obtain ⟨_, hu_card, _, _, _, _⟩ :=
            greedyWalk_invariants src dst e₀ hpos ord.ord ord.root_first k
              fun i hi ↦ hval i (by omega)
          let S := Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P i) = v
          let emb := S.orderIsoOfFin (card_filter_equiv_src src P v)
          let j₀ : Fin (outdeg src v) :=
            emb.symm ⟨⟨k + 1, hk⟩, mem_filter.mpr ⟨mem_univ _, hsrc_next⟩⟩
          have hj₀_val : j₀.1 = (S.filter fun i ↦ i < ⟨k + 1, hk⟩).card := by
            have hset : (Finset.univ.filter fun l : Fin (outdeg src v) ↦ l < j₀).image Fin.val =
                Finset.range j₀.1 := by
              ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
              exact ⟨fun ⟨_, hl, h⟩ ↦ h ▸ hl, fun hx ↦ ⟨⟨x, lt_trans hx j₀.2⟩, hx, rfl⟩⟩
            rw [← Finset.card_range j₀.1, ← hset,
              Finset.card_image_of_injective _ Fin.val_injective]
            refine Finset.card_bij (fun l _ ↦ (emb l).1) ?_
              (fun _ _ _ _ h ↦ emb.injective (Subtype.ext h)) ?_
            · intro l hl; rw [mem_filter] at hl ⊢
              exact ⟨(emb l).2, Subtype.coe_lt_coe.mp (by simpa [j₀] using emb.strictMono hl.2)⟩
            · intro i hi; rw [mem_filter] at hi
              exact ⟨emb.symm ⟨i, hi.1⟩, mem_filter.mpr ⟨mem_univ _,
                emb.lt_iff_lt.mp (by simpa [j₀] using hi.2)⟩, by simp⟩
          have hu_eq : greedyCount src dst e₀ ord.ord k v = j₀.1 := by
            rw [hu_card v, hj₀_val]
            refine Finset.card_bij (fun i hi ↦ ⟨i, by rw [mem_filter, mem_range] at hi; omega⟩)
              ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
            · intro i hi; rw [mem_filter, mem_range] at hi; rw [mem_filter]
              exact ⟨mem_filter.mpr ⟨mem_univ _, by rw [← ih i hi.1 (by omega)]; exact hi.2⟩, hi.1⟩
            · intro i hi; rw [mem_filter] at hi
              refine ⟨i.1, mem_filter.mpr ⟨mem_range.mpr hi.2, ?_⟩, Fin.ext rfl⟩
              rw [ih i.1 hi.2 i.2]; exact (mem_filter.mp hi.1).2
          have hord_eval : ∀ (v' : V) (idx : Fin (outdeg src v')),
              v' = v → idx.1 = j₀.1 → (ord.ord v' idx).1 = P ⟨k + 1, hk⟩ := by
            intro v' idx hv' hidx; subst hv'; rw [show idx = j₀ from Fin.ext hidx]
            dsimp only [ord, eulerianToGoodOrders]
            exact congrArg P (congrArg Subtype.val
              (emb.apply_symm_apply ⟨⟨k + 1, hk⟩, mem_filter.mpr ⟨mem_univ _, hsrc_next⟩⟩))
          have hidx_eq : greedyCount src dst e₀ ord.ord k (dst (greedyEdge src dst e₀ ord.ord k)) =
              j₀.1 := by rw [congrArg dst hwk, hu_eq]
          rw [show greedyEdge src dst e₀ ord.ord (k + 1) = _ from hstep]
          exact hord_eval _ _ (congrArg dst hwk) hidx_eq
    have hWP : greedyWalkEquiv src dst e₀ hbal hpos ord = P := Equiv.ext fun i ↦ hmatch i.1 i.2
    change (greedyWalkEquiv src dst e₀ hbal hpos ord).permCongr (finRotate (Fintype.card E)) = σ.1
    rw [hWP]; ext e; obtain ⟨i, rfl⟩ := P.surjective e
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact singleCycleEquiv_finRotate σ.1 σ.2.1 e₀ i
  right_inv ord := by
    apply GoodExitOrders.ext; funext v
    let σ := goodOrdersToEulerian src dst e₀ hbal hpos ord
    let W := greedyWalkEquiv src dst e₀ hbal hpos ord
    have hm : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    have hPW : singleCycleEquiv σ.1 σ.2.1 e₀ = W := by
      ext i; rw [singleCycleEquiv_apply]; have hW0 : W ⟨0, hm⟩ = e₀ := rfl
      change (W.permCongr (finRotate (Fintype.card E)) ^ i.1) e₀ = W i
      rw [← hW0, permCongr_pow_apply, finRotate_pow_zero hm i.1 i.2]
    obtain ⟨_, _, _, hord_at, _, _⟩ :=
      greedyWalk_invariants src dst e₀ hpos ord.ord ord.root_first (Fintype.card E - 1)
        fun j hj ↦ greedyWalk_valid_all src dst e₀ hbal hpos ord j (by omega)
    let S := Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (W i) = v
    let emb : Fin (outdeg src v) ≃o S := S.orderIsoOfFin (card_filter_equiv_src src W v)
    let g : Fin (outdeg src v) ≃ S :=
      { toFun := fun j ↦ ⟨W.symm (ord.ord v j).1,
          mem_filter.mpr ⟨mem_univ _, by rw [W.apply_symm_apply]; exact (ord.ord v j).2⟩⟩
        invFun := fun i ↦ (ord.ord v).symm ⟨W i.1, (mem_filter.mp i.2).2⟩
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    have hg_mono : StrictMono g := fun j₁ j₂ hlt ↦ by
      have hid : ∀ j : Fin (outdeg src v),
          j.1 = ((Finset.range (W.symm (ord.ord v j).1).1).filter
            fun l ↦ src (greedyEdge src dst e₀ ord.ord l) = v).card := fun j ↦ by
        let i := W.symm (ord.ord v j).1
        have hWi : greedyEdge src dst e₀ ord.ord i.1 = (ord.ord v j).1 := W.apply_symm_apply _
        have hsrci : src (greedyEdge src dst e₀ ord.ord i.1) = v := by
          rw [hWi]; exact (ord.ord v j).2
        obtain ⟨hj_lt, hj_eq⟩ := hord_at i.1 (by omega) _ rfl
        have hcast_ord : ∀ (v' : V) (hv' : v' = v) (k : ℕ) (hk : k < outdeg src v'),
            (ord.ord v' ⟨k, hk⟩).1 = (ord.ord v ⟨k, hv' ▸ hk⟩).1 := by rintro _ rfl _ _; rfl
        have heq : (ord.ord v j).1 = (ord.ord v ⟨((Finset.range i.1).filter
            fun l ↦ src (greedyEdge src dst e₀ ord.ord l) = v).card, by
              simpa [hsrci] using hj_lt⟩).1 :=
          hWi.symm.trans (hj_eq.trans (by
            rw [hcast_ord _ hsrci]; congr 2; apply Fin.ext; dsimp only
            exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by rw [hsrci])))
        exact congrArg Fin.val ((ord.ord v).injective (Subtype.ext heq))
      change (W.symm (ord.ord v j₁).1).1 < (W.symm (ord.ord v j₂).1).1
      by_contra hnot
      have hle := Finset.card_le_card (Finset.filter_subset_filter
        (fun l ↦ src (greedyEdge src dst e₀ ord.ord l) = v) (Finset.range_mono (not_lt.mp hnot)))
      have : j₂.1 ≤ j₁.1 := by rw [hid j₁, hid j₂]; exact hle
      have : j₁.1 < j₂.1 := hlt; omega
    have hemb_eq := strictMono_equiv_unique emb.toEquiv g emb.strictMono hg_mono
    ext j
    have h1 : ∀ (P' : Fin (Fintype.card E) ≃ E), P' = W →
        ∀ (hc : (Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P' i) = v).card =
          outdeg src v),
        P' ((Finset.univ.filter fun i : Fin (Fintype.card E) ↦ src (P' i) = v).orderIsoOfFin
          hc j).1 = (ord.ord v j).1 := by
      intro P' hP' _; subst hP'
      have hgj : (emb j).1 = (g j).1 :=
        congrArg Subtype.val (congrFun (congrArg DFunLike.coe hemb_eq) j)
      change W (emb j).1 = (ord.ord v j).1; rw [hgj]; exact W.apply_symm_apply _
    dsimp only [eulerianToGoodOrders]
    exact h1 (singleCycleEquiv σ.1 σ.2.1 e₀) hPW (card_filter_equiv_src src _ v)

end Best

private lemma card_equiv_fixing {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) (a₀ : α) (b₀ : β) :
    Fintype.card {f : α ≃ β // f a₀ = b₀} = (Fintype.card α - 1).factorial := by
  let eqSub : {f : α ≃ β // f a₀ = b₀} ≃ ({a : α // a ≠ a₀} ≃ {b : β // b ≠ b₀}) :=
    { toFun := fun f ↦
        { toFun := fun a ↦ ⟨f.1 a.1, fun h ↦ a.2 (f.1.injective (h.trans f.2.symm))⟩
          invFun := fun b ↦ ⟨f.1.symm b.1, fun h ↦ b.2 <| by
            have := congrArg f.1 h; rwa [f.1.apply_symm_apply, f.2] at this⟩
          left_inv := fun a ↦ Subtype.ext (f.1.symm_apply_apply a.1)
          right_inv := fun b ↦ Subtype.ext (f.1.apply_symm_apply b.1) }
      invFun := fun g ↦
        ⟨{ toFun := fun a ↦ if ha : a = a₀ then b₀ else (g ⟨a, ha⟩).1
           invFun := fun b ↦ if hb : b = b₀ then a₀ else (g.symm ⟨b, hb⟩).1
           left_inv := fun a ↦ by
             by_cases ha : a = a₀
             · simp [ha]
             · simp [ha, (g ⟨a, ha⟩).2]
           right_inv := fun b ↦ by
             by_cases hb : b = b₀
             · simp [hb]
             · simp [hb, (g.symm ⟨b, hb⟩).2] }, by simp⟩
      left_inv := fun f ↦ Subtype.ext <| Equiv.ext fun a ↦ by
        by_cases ha : a = a₀ <;> simp [ha, f.2]
      right_inv := fun _ ↦ Equiv.ext fun a ↦ Subtype.ext (by simp [a.2]) }
  have hcA : Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {x : α // x = a₀} = 1 from Fintype.card_unique]
  have hcB : Fintype.card {b : β // b ≠ b₀} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {x : β // x = b₀} = 1 from Fintype.card_unique, hcard]
  let e0 : {a : α // a ≠ a₀} ≃ {b : β // b ≠ b₀} := Fintype.equivOfCardEq (hcA.trans hcB.symm)
  rw [Fintype.card_congr eqSub, Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl _)),
    Fintype.card_perm, hcB]

/-- **Permutation-level BEST theorem**: in a balanced finite directed multigraph
`(src, dst : E → V)` where every vertex has positive out-degree, the number of Eulerian cycle
permutations `σ` equals the number of rooted acyclic last-exit edge selections times
`∏ v, (outdeg v - 1)!`. -/
theorem card_eulerianPerm_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (e₀ : E) (hbal : ∀ v : V, outdeg src v = indeg dst v)
    (hpos : ∀ v : V, 0 < outdeg src v) :
    Nat.card {σ : Equiv.Perm E // IsEulerianPerm src dst σ} =
      Nat.card {t : {v : V // v ≠ src e₀} → E //
          (∀ v, src (t v) = v.1) ∧ IsAcyclicParent (src e₀) (fun v ↦ dst (t v))} *
        ∏ v : V, (outdeg src v - 1).factorial := by
  classical
  let Tree := {t : {v : V // v ≠ src e₀} → E //
      (∀ v, src (t v) = v.1) ∧ IsAcyclicParent (src e₀) (fun v ↦ dst (t v))}
  let fixIdx (v : V) : Fin (outdeg src v) :=
    if v = src e₀ then ⟨0, hpos v⟩ else ⟨outdeg src v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩
  let fixEdge (t : Tree) (v : V) : {e : E // src e = v} :=
    if hv : v = src e₀ then ⟨e₀, hv.symm⟩ else ⟨t.1 ⟨v, hv⟩, t.2.1 ⟨v, hv⟩⟩
  let splitEquiv : GoodExitOrders src dst e₀ hpos ≃
      Σ t : Tree, ∀ v : V,
        {f : Fin (outdeg src v) ≃ {e : E // src e = v} // f (fixIdx v) = fixEdge t v} :=
    { toFun := fun G ↦
        ⟨⟨fun v ↦ (G.ord v.1 ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1,
          fun v ↦ (G.ord v.1 _).2, G.acyclic⟩,
         fun v ↦ ⟨G.ord v, Subtype.ext <| by
           by_cases hv : v = src e₀
           · subst hv; simp only [fixIdx, fixEdge, ↓reduceIte, ↓reduceDIte]; exact G.root_first
           · simp [fixIdx, fixEdge, hv]⟩⟩
      invFun := fun ⟨t, f⟩ ↦
        { ord := fun v ↦ (f v).1
          root_first := by simpa [fixIdx, fixEdge] using congrArg Subtype.val (f (src e₀)).2
          acyclic := by
            have hfun : (fun v : {v : V // v ≠ src e₀} ↦ dst ((f v.1).1
                ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1) =
                fun v ↦ dst (t.1 v) := funext fun v ↦ by
              have h := congrArg Subtype.val (f v.1).2
              simp only [fixIdx, fixEdge, v.2, ↓reduceIte, ↓reduceDIte] at h; rw [h]
            rw [hfun]; exact t.2.2 }
      left_inv := fun _ ↦ GoodExitOrders.ext rfl
      right_inv := fun ⟨t, f⟩ ↦ by
        have hfun : (fun v : {v : V // v ≠ src e₀} ↦ ((f v.1).1
            ⟨outdeg src v.1 - 1, Nat.sub_lt (hpos v.1) Nat.one_pos⟩).1) = t.1 := funext fun v ↦ by
          simpa [fixIdx, fixEdge, v.2] using congrArg Subtype.val (f v.1).2
        have hheq : ∀ (t₁ t₂ : Tree), t₁ = t₂ →
            ∀ (g₁ : ∀ v : V, {g : Fin (outdeg src v) ≃ {e : E // src e = v} //
              g (fixIdx v) = fixEdge t₁ v})
            (g₂ : ∀ v : V, {g : Fin (outdeg src v) ≃ {e : E // src e = v} //
              g (fixIdx v) = fixEdge t₂ v}),
            (∀ v, (g₁ v).1 = (g₂ v).1) → HEq g₁ g₂ := by
          rintro t₁ _ rfl g₁ g₂ hval; exact heq_of_eq (funext fun v ↦ Subtype.ext (hval v))
        exact Sigma.ext (Subtype.ext hfun) (hheq _ t (Subtype.ext hfun) _ f fun _ ↦ rfl) }
  rw [Nat.card_congr (eulerianEquivGoodOrders src dst e₀ hbal hpos), Nat.card_congr splitEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ t : Tree,
      Fintype.card (∀ v : V,
        {f : Fin (outdeg src v) ≃ {e : E // src e = v} // f (fixIdx v) = fixEdge t v}) =
        ∏ v : V, (outdeg src v - 1).factorial := fun t ↦ by
    rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hcard : Fintype.card (Fin (outdeg src v)) = Fintype.card {e : E // src e = v} := by
      rw [Fintype.card_fin, Fintype.card_subtype, outdeg_def]
    simpa [Fintype.card_fin] using card_equiv_fixing hcard (fixIdx v) (fixEdge t v)
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl

/-- **Single-cycle permutation count**: on any nonempty finite type `E`, there are `(card E - 1)!`
single-cycle permutations (`orbitCount σ = 1`). -/
theorem card_singleCycle_perm {E : Type*} [Fintype E] [Nonempty E] :
    Nat.card {σ : Equiv.Perm E // TauCeti.orbitCount σ = 1} = (Fintype.card E - 1).factorial := by
  classical
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let src : E → Unit := fun _ ↦ (); let dst : E → Unit := fun _ ↦ ()
  have hpos : ∀ v : Unit, 0 < outdeg src v := fun _ ↦ by
    rw [outdeg_def]; simp [src, Fintype.card_pos_iff.mpr ⟨e₀⟩]
  have heq : Nat.card {σ : Equiv.Perm E // TauCeti.orbitCount σ = 1} =
      Nat.card {σ : Equiv.Perm E // IsEulerianPerm src dst σ} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [isEulerianPerm_iff, src, dst])
  rw [heq, card_eulerianPerm_eq src dst e₀ (fun _ ↦ rfl) hpos]
  have huniq : Unique {t : {v : Unit // v ≠ src e₀} → E //
      (∀ v, src (t v) = v.1) ∧ IsAcyclicParent (src e₀) (fun v ↦ dst (t v))} :=
    { default := ⟨fun v ↦ absurd (Subsingleton.elim v.1 (src e₀)) v.2,
        fun v ↦ absurd (Subsingleton.elim v.1 (src e₀)) v.2,
        fun v ↦ absurd (Subsingleton.elim v.1 (src e₀)) v.2⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun v ↦
        absurd (Subsingleton.elim v.1 (src e₀)) v.2 }
  rw [Nat.card_unique, one_mul, Fintype.prod_unique]; simp [outdeg_def, src]

/-- Every single-cycle permutation on a nonempty finite type `E` is conjugate to
`finRotate (Fintype.card E)` via an explicit bijection `e : Fin (Fintype.card E) ≃ E`. -/
theorem exists_equiv_finRotate_of_orbitCount_eq_one {E : Type*} [Fintype E] [Nonempty E]
    (σ : Equiv.Perm E) (hσ : TauCeti.orbitCount σ = 1) :
    ∃ e : Fin (Fintype.card E) ≃ E, ∀ i, e (finRotate (Fintype.card E) i) = σ (e i) :=
  let ⟨e₀⟩ := ‹Nonempty E›
  ⟨singleCycleEquiv σ hσ e₀, singleCycleEquiv_finRotate σ hσ e₀⟩

end PaperLib.CellGraph
