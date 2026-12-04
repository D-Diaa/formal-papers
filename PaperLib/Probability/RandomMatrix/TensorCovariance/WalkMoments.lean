module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras

import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.NoncrossingPartition.Interlace
import TauCeti.Combinatorics.TreeWalk.Leading
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Single-Slot Bipartite Cycle Moments and Kreweras Tree Walks

This module develops the combinatorial and probabilistic moment machinery for rank-one tensor
sample covariance matrices:

1. **Single-slot bipartite cycle product**: `PaperLib.ProbabilityTheory.bipartiteCycleProd`
   evaluates the cyclic inner-product trace factor along a sample-index tuple `α : Fin p → Fin m`,
   expands into closed bipartite walks over `j : Fin p → Fin n`, and factors the trace of the
   `p`-th power of a weighted sum of `k`-fold rank-one tensor outer products into a product of `k`
   single-slot cycle functionals.
2. **Kreweras noncrossing tree-walk characterization**:
   `PaperLib.ProbabilityTheory.bipartitePartitionWalk` encodes a pair of partitions `(P, Q)` of
   `Fin p` as an alternating cyclic word of length `2 * p`. Words without singleton unordered edges
   have at most `p + 1` parts in total, and equality `#P.parts + #Q.parts = p + 1` holds if and
   only if `P` is noncrossing and `Q = P.kreweras`, in which case every unordered edge is traversed
   once at an even step and once at an odd step.
3. **Single-slot expectation and intersecting-pair variance bounds**: for independent identically
   distributed centered unit-variance complex entries with finite moments of all orders, single-slot
   cycle expectations concentrate at `n ^ (p + 1 - #π.parts)` when the kernel partition `π` is
   noncrossing and are `O_p(n ^ (p - #π.parts))` otherwise, while joint expectations of
   intersecting pairs `(α, β)` satisfy `O_p(n ^ (2 * p + 1 - u))` where `u` is the size of the
   union of visited sample indices.

## Main declarations

* `PaperLib.ProbabilityTheory.bipartiteCycleProd`: cyclic inner-product functional along
  `α : Fin p → Fin m`.
* `PaperLib.ProbabilityTheory.bipartiteCycleProd_eq_sum_prod`: closed-walk expansion over
  `Fin p → Fin n`.
* `PaperLib.ProbabilityTheory.trace_sum_smul_vecMulVec_pow_eq_sum_bipartiteCycleProd`: `k`-fold
  tensor rank-one trace power factorization.
* `PaperLib.ProbabilityTheory.bipartitePartitionWalk`: alternating cyclic word of two partitions
  of `Fin p`.
* `PaperLib.ProbabilityTheory.card_parts_add_card_parts_le_of_no_singleton_edge`: part-count bound
  `#P.parts + #Q.parts ≤ p + 1` under absence of singleton edges.
* `PaperLib.ProbabilityTheory.no_singleton_edge_and_card_parts_eq_iff_kreweras`: equivalence with
  `P.IsNoncrossing ∧ Q = P.kreweras`.
* `PaperLib.ProbabilityTheory.exists_even_odd_edge_fiber_of_isNoncrossing_kreweras`: exact
  double-traversal even-odd fiber decomposition in the leading case.
* `PaperLib.ProbabilityTheory.exists_bipartiteCycleProd_moment_bound`: leading and subleading
  single-slot expectation bounds.
* `PaperLib.ProbabilityTheory.exists_bipartiteCycleProd_mul_star_moment_bound`: intersecting-pair
  joint moment bound for variance estimates.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-- Kernel equivalence of a map into a type with decidable equality is decidable. -/
scoped instance instDecidableRelKer {α β : Type*} [DecidableEq β] (f : α → β) :
    DecidableRel (Setoid.ker f).r :=
  fun x y ↦ decEq (f x) (f y)

/-! ### Single-slot bipartite cycle functional -/

/-- Single-slot bipartite cycle product along a sample-index tuple `α : Fin p → Fin m`,
evaluating `∏ r : Fin p, ∑ j : Fin n, star (y (α r) j) * y (α (finRotate p r)) j`. -/
def bipartiteCycleProd {p m n : ℕ} (y : Fin m → Fin n → ℂ) (α : Fin p → Fin m) : ℂ :=
  ∏ r : Fin p, ∑ j : Fin n, star (y (α r) j) * y (α (finRotate p r)) j

/-- Unfolding identity for `bipartiteCycleProd`. -/
theorem bipartiteCycleProd_def {p m n : ℕ} (y : Fin m → Fin n → ℂ) (α : Fin p → Fin m) :
    bipartiteCycleProd y α =
      ∏ r : Fin p, ∑ j : Fin n, star (y (α r) j) * y (α (finRotate p r)) j := by
  rw [bipartiteCycleProd]

@[simp, grind =]
theorem bipartiteCycleProd_zero {m n : ℕ} (y : Fin m → Fin n → ℂ) (α : Fin 0 → Fin m) :
    bipartiteCycleProd y α = 1 := by simp [bipartiteCycleProd_def]

/-- Cyclic rotation invariance of `bipartiteCycleProd` along `finRotate p`. -/
theorem bipartiteCycleProd_comp_finRotate {p m n : ℕ} (y : Fin m → Fin n → ℂ)
    (α : Fin p → Fin m) :
    bipartiteCycleProd y (α ∘ finRotate p) = bipartiteCycleProd y α := by
  rw [bipartiteCycleProd_def, bipartiteCycleProd_def]
  exact Equiv.prod_comp (finRotate p)
    (fun r ↦ ∑ j : Fin n, star (y (α r) j) * y (α (finRotate p r)) j)

private theorem bipartiteCycleProd_comp_finRotate_pow {p m n : ℕ} (y : Fin m → Fin n → ℂ)
    (α : Fin p → Fin m) (d : ℕ) :
    bipartiteCycleProd y (α ∘ ⇑((finRotate p) ^ d)) = bipartiteCycleProd y α := by
  induction d generalizing α with
  | zero => rfl
  | succ d ih =>
    have hcomp : α ∘ ⇑((finRotate p) ^ (d + 1)) = (α ∘ ⇑(finRotate p)) ∘ ⇑((finRotate p) ^ d) := by
      funext r; simp [pow_succ']
    rw [hcomp, ih, bipartiteCycleProd_comp_finRotate]

/-- Expansion of `bipartiteCycleProd` as a sum over coordinate tuples `j : Fin p → Fin n`. -/
theorem bipartiteCycleProd_eq_sum_prod {p m n : ℕ} (y : Fin m → Fin n → ℂ)
    (α : Fin p → Fin m) :
    bipartiteCycleProd y α =
      ∑ j : Fin p → Fin n, ∏ r : Fin p, star (y (α r) (j r)) * y (α (finRotate p r)) (j r) := by
  rw [bipartiteCycleProd_def, Fintype.prod_sum]

/-- Trace of the `p`-th power of a weighted sum of `k`-fold rank-one tensor outer products
factored into single-slot bipartite cycle products. -/
theorem trace_sum_smul_vecMulVec_pow_eq_sum_bipartiteCycleProd {p m k n : ℕ} (hp : 1 ≤ p)
    (y : Fin m → Fin k → Fin n → ℂ) (τ : Fin m → ℂ) :
    ((∑ a : Fin m,
        τ a • Matrix.vecMulVec (fun idx : Fin k → Fin n ↦ ∏ l : Fin k, y a l (idx l))
          (star fun idx : Fin k → Fin n ↦ ∏ l : Fin k, y a l (idx l))) ^ p).trace =
      ∑ α : Fin p → Fin m,
        (∏ r : Fin p, τ (α r)) * ∏ l : Fin k, bipartiteCycleProd (fun a j ↦ y a l j) α := by
  let Y : Fin m → (Fin k → Fin n) → ℂ := fun a idx ↦ ∏ l : Fin k, y a l (idx l)
  let M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
    ∑ a : Fin m, τ a • Matrix.vecMulVec (Y a) (star (Y a))
  change (M ^ p).trace = _
  rw [Matrix.trace_pow_eq_sum_prod M (by omega)]
  have hentry (u v : Fin k → Fin n) : M u v = ∑ a : Fin m, τ a * (Y a u * star (Y a v)) := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
  simp_rw [hentry, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have htau (w : Fin p → Fin k → Fin n) :
      (∏ r : Fin p, τ (α r) * (Y (α r) (w r) * star (Y (α r) (w (finRotate p r))))) =
        (∏ r : Fin p, τ (α r)) *
          ∏ r : Fin p, star (Y (α r) (w (finRotate p r))) *
            Y (α (finRotate p r)) (w (finRotate p r)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1; rw [← Equiv.prod_comp (finRotate p) (fun r ↦ Y (α r) (w r)), mul_comm]
  simp_rw [htau, ← Finset.mul_sum]; congr 1
  let eW : (Fin p → Fin k → Fin n) ≃ (Fin p → Fin k → Fin n) :=
    Equiv.arrowCongr (finRotate p) (Equiv.refl _)
  have hreidx :
      (∑ w : Fin p → Fin k → Fin n,
          ∏ r : Fin p, star (Y (α r) (w (finRotate p r))) *
            Y (α (finRotate p r)) (w (finRotate p r))) =
        ∑ u : Fin p → Fin k → Fin n,
          ∏ r : Fin p, star (Y (α r) (u r)) * Y (α (finRotate p r)) (u r) := by
    refine (Equiv.sum_comp eW _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [eW, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]
  rw [hreidx, ← Fintype.prod_sum (fun r idx ↦ star (Y (α r) idx) * Y (α (finRotate p r)) idx)]
  have hslot (r : Fin p) :
      (∑ idx : Fin k → Fin n, star (Y (α r) idx) * Y (α (finRotate p r)) idx) =
        ∏ l : Fin k, ∑ j : Fin n, star (y (α r) l j) * y (α (finRotate p r)) l j := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by simp only [Y, star_prod, Finset.prod_mul_distrib]
  simp_rw [hslot, bipartiteCycleProd_def]
  exact Finset.prod_comm

/-! ### Kreweras noncrossing tree-walk characterization -/

private theorem val_finRotate : ∀ {L : ℕ} (t : Fin L),
    (finRotate L t).val = if t.val + 1 = L then 0 else t.val + 1
  | 0, t => t.elim0
  | m + 1, t => by
    by_cases ht : t = Fin.last m
    · subst ht; simp
    · rw [coe_finRotate_of_ne_last ht]
      have hlt : t.val < m := lt_of_le_of_ne (Fin.le_last t) (Fin.val_ne_of_ne ht)
      have hne : t.val ≠ m := by omega
      simp [hne]

private theorem val_finRotate_symm {L : ℕ} (t : Fin L) :
    ((finRotate L).symm t).val = if t.val = 0 then L - 1 else t.val - 1 := by
  have h := val_finRotate ((finRotate L).symm t)
  rw [Equiv.apply_symm_apply] at h
  have := ((finRotate L).symm t).isLt; have := t.isLt
  split_ifs at h ⊢ <;> omega

private theorem even_or_odd_fin_two_mul {p : ℕ} (i : Fin (2 * p)) :
    (∃ r : Fin p, i = ⟨2 * r.val, by omega⟩) ∨ (∃ r : Fin p, i = ⟨2 * r.val + 1, by omega⟩) := by
  by_cases hev : i.val % 2 = 0
  · exact Or.inl ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · exact Or.inr ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩

/-- Alternating cyclic word of length `2 * p` associated with two partitions `P` and `Q` of
`Fin p`, sending even steps `2 * r` to `Sum.inl (P.part r)` and odd steps `2 * r + 1` to
`Sum.inr (Q.part r)`. -/
def bipartitePartitionWalk {p : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (i : Fin (2 * p)) : Finset (Fin p) ⊕ Finset (Fin p) :=
  if i.val % 2 = 0 then Sum.inl (P.part ⟨i.val / 2, by omega⟩)
  else Sum.inr (Q.part ⟨i.val / 2, by omega⟩)

/-- Unfolding identity for `bipartitePartitionWalk`. -/
theorem bipartitePartitionWalk_def {p : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (i : Fin (2 * p)) :
    bipartitePartitionWalk P Q i =
      if i.val % 2 = 0 then Sum.inl (P.part ⟨i.val / 2, by omega⟩)
      else Sum.inr (Q.part ⟨i.val / 2, by omega⟩) := by
  rw [bipartitePartitionWalk]

@[simp, grind =]
theorem bipartitePartitionWalk_even {p : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (r : Fin p) :
    bipartitePartitionWalk P Q ⟨2 * r.val, by omega⟩ = Sum.inl (P.part r) := by
  have hmod : 2 * r.val % 2 = 0 := by omega
  simp [bipartitePartitionWalk_def, hmod]

@[simp, grind =]
theorem bipartitePartitionWalk_odd {p : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (r : Fin p) :
    bipartitePartitionWalk P Q ⟨2 * r.val + 1, by omega⟩ = Sum.inr (Q.part r) := by
  have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
  simp [bipartitePartitionWalk_def, hdiv]

@[simp, grind =]
theorem card_image_bipartitePartitionWalk {p : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin p))) :
    #(Finset.univ.image (bipartitePartitionWalk P Q)) = #P.parts + #Q.parts := by
  have himg : Finset.univ.image (bipartitePartitionWalk P Q) = P.parts.disjSum Q.parts := by
    ext x; cases x with
    | inl B =>
      simp only [mem_image, mem_univ, true_and, inl_mem_disjSum]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hB ↦ ?_⟩
      · rcases even_or_odd_fin_two_mul i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · simp only [bipartitePartitionWalk_even, Sum.inl.injEq] at hi
          exact hi ▸ P.part_mem.2 (mem_univ _)
        · simp only [bipartitePartitionWalk_odd] at hi; exact nomatch hi
      · obtain ⟨r, hr⟩ := P.nonempty_of_mem_parts hB
        exact ⟨⟨2 * r.val, by omega⟩, by simp [P.part_eq_of_mem hB hr]⟩
    | inr B =>
      simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hB ↦ ?_⟩
      · rcases even_or_odd_fin_two_mul i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · simp only [bipartitePartitionWalk_even] at hi; exact nomatch hi
        · simp only [bipartitePartitionWalk_odd, Sum.inr.injEq] at hi
          exact hi ▸ Q.part_mem.2 (mem_univ _)
      · obtain ⟨r, hr⟩ := Q.nonempty_of_mem_parts hB
        exact ⟨⟨2 * r.val + 1, by omega⟩, by simp [Q.part_eq_of_mem hB hr]⟩
  rw [himg, card_disjSum]

/-- If the alternating cyclic word of `P` and `Q` has no singleton unordered edge, then `P` and
`Q` have at most `p + 1` parts in total. -/
theorem card_parts_add_card_parts_le_of_no_singleton_edge {p : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (h : ∀ i, ∃ i' ≠ i,
      s(bipartitePartitionWalk P Q i',
        bipartitePartitionWalk P Q (finRotate (2 * p) i')) =
      s(bipartitePartitionWalk P Q i,
        bipartitePartitionWalk P Q (finRotate (2 * p) i))) :
    #P.parts + #Q.parts ≤ p + 1 := by
  have hle := TauCeti.card_image_le_div_two_add_one_of_no_singleton_edge
    (bipartitePartitionWalk P Q) h
  rw [card_image_bipartitePartitionWalk] at hle; omega

private def walkEdgeParts {p : ℕ} (P Q : Finpartition (Finset.univ : Finset (Fin p)))
    (i : Fin (2 * p)) : Finset (Fin p) × Finset (Fin p) :=
  if i.val % 2 = 0 then (P.part ⟨i.val / 2, by omega⟩, Q.part ⟨i.val / 2, by omega⟩)
  else (P.part (finRotate p ⟨i.val / 2, by omega⟩), Q.part ⟨i.val / 2, by omega⟩)

private theorem finRotate_two_mul_even {p : ℕ} (r : Fin p) :
    finRotate (2 * p) ⟨2 * r.val, by omega⟩ = ⟨2 * r.val + 1, by omega⟩ := by
  apply Fin.ext; rw [val_finRotate]; dsimp only; have := r.isLt; split_ifs <;> omega

private theorem finRotate_two_mul_odd {p : ℕ} (r : Fin p) :
    finRotate (2 * p) ⟨2 * r.val + 1, by omega⟩ = ⟨2 * (finRotate p r).val, by omega⟩ := by
  apply Fin.ext; dsimp only; rw [val_finRotate, val_finRotate]
  dsimp only; have := r.isLt; split_ifs <;> omega

private theorem sym2_bipartitePartitionWalk_eq {p : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin p))) (i : Fin (2 * p)) :
    s(bipartitePartitionWalk P Q i, bipartitePartitionWalk P Q (finRotate (2 * p) i)) =
      s(Sum.inl (walkEdgeParts P Q i).1, Sum.inr (walkEdgeParts P Q i).2) := by
  rcases even_or_odd_fin_two_mul i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [finRotate_two_mul_even, bipartitePartitionWalk_even, bipartitePartitionWalk_odd]
    have hev : 2 * r.val % 2 = 0 := by omega
    simp [walkEdgeParts, hev]
  · rw [finRotate_two_mul_odd, bipartitePartitionWalk_odd, bipartitePartitionWalk_even,
      Sym2.eq_swap]
    have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
    simp [walkEdgeParts, hdiv]

private theorem sym2_bipartitePartitionWalk_eq_iff {p : ℕ}
    (P Q : Finpartition (Finset.univ : Finset (Fin p))) (i j : Fin (2 * p)) :
    s(bipartitePartitionWalk P Q i, bipartitePartitionWalk P Q (finRotate (2 * p) i)) =
        s(bipartitePartitionWalk P Q j, bipartitePartitionWalk P Q (finRotate (2 * p) j)) ↔
      walkEdgeParts P Q i = walkEdgeParts P Q j := by
  rw [sym2_bipartitePartitionWalk_eq, sym2_bipartitePartitionWalk_eq, Sym2.eq_iff, Prod.ext_iff]
  simp

/-! #### Noncrossingness of closed tree walks -/

private def treePar (c : ℕ → ℕ) (v : ℕ) : ℕ := c (v - 1)

private theorem treePar_le {p : ℕ} {c : ℕ → ℕ} (hc : TauCeti.TreeWalk.IsTreeWalk p c)
    {v : ℕ} (hv : v ≤ 2 * p) : treePar c v ≤ v :=
  (hc.le_self (v - 1) (by omega)).trans (Nat.sub_le _ _)

private theorem iterate_treePar_le {p : ℕ} {c : ℕ → ℕ} (hc : TauCeti.TreeWalk.IsTreeWalk p c)
    (n : ℕ) {v : ℕ} (hv : v ≤ 2 * p) : (treePar c)^[n] v ≤ v := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih ((treePar_le hc hv).trans hv)).trans (treePar_le hc hv)

private theorem treeWalk_not_ancestor_after_down {p : ℕ} {c : ℕ → ℕ}
    (hc : TauCeti.TreeWalk.IsTreeWalk p c) {u t : ℕ} (hu1 : 1 ≤ u)
    (ht : t < 2 * p) (hct : c t = u) (hdown : ¬ c (t + 1) = t + 1) :
    ∀ m, t + 1 ≤ m → m ≤ 2 * p → ∀ n, (treePar c)^[n] (c m) ≠ u := by
  have hut : u ≤ t := hct ▸ hc.le_self t ht.le
  have hpar_lt : treePar c u < u := lt_of_le_of_lt (hc.le_self (u - 1) (by omega)) (by omega)
  intro m hm1 hm2
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro n hcontr
    obtain ⟨-, hstep, -⟩ := hc.step_down ht hdown
    have hstep' : c (t + 1) = treePar c u := by rw [hstep, hct, treePar]
    rw [hstep'] at hcontr
    have hle := iterate_treePar_le hc n (v := treePar c u) (by omega)
    omega
  | succ k hk ih =>
    intro n hcontr
    have hklt : k < 2 * p := by omega
    by_cases hup : c (k + 1) = k + 1
    · rw [hup] at hcontr
      cases n with
      | zero => simp only [Function.iterate_zero, id_eq] at hcontr; omega
      | succ n =>
        rw [Function.iterate_succ_apply] at hcontr
        exact ih (by omega) n (by simpa [treePar] using hcontr)
    · obtain ⟨-, hstep, -⟩ := hc.step_down hklt hup
      exact ih (by omega) (n + 1) (by
        rw [Function.iterate_succ_apply]; simpa [treePar, hstep] using hcontr)

private theorem treeWalk_le_between_of_eq {p : ℕ} {c : ℕ → ℕ}
    (hc : TauCeti.TreeWalk.IsTreeWalk p c) {a b d : ℕ}
    (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ 2 * p) (had : c a = c d) :
    c a ≤ c b := by
  rcases Nat.eq_zero_or_pos (c a) with hu0 | hu_pos
  · omega
  · have hanc : ∀ m, a ≤ m → m ≤ d → ∃ n, (treePar c)^[n] (c m) = c a := by
      intro m ham hmd
      induction m, ham using Nat.le_induction with
      | base => exact ⟨0, rfl⟩
      | succ k hk ih =>
        obtain ⟨n, hn⟩ := ih (by omega)
        have hklt : k < 2 * p := by omega
        by_cases hup : c (k + 1) = k + 1
        · exact ⟨n + 1, by rw [hup, Function.iterate_succ_apply]; simpa [treePar] using hn⟩
        · cases n with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at hn
            exact absurd had.symm
              (treeWalk_not_ancestor_after_down hc hu_pos hklt hn hup d (by omega) hd 0)
          | succ n =>
            obtain ⟨-, hstep, -⟩ := hc.step_down hklt hup
            exact ⟨n, by rw [Function.iterate_succ_apply] at hn; simpa [treePar, hstep] using hn⟩
    obtain ⟨n, hn⟩ := hanc b hab hbd
    rw [← hn]
    exact iterate_treePar_le hc n ((hc.le_self b (by omega)).trans (by omega))

private theorem treeWalk_noncrossing {p : ℕ} {c : ℕ → ℕ}
    (hc : TauCeti.TreeWalk.IsTreeWalk p c) {a b d e : ℕ}
    (hab : a < b) (hbd : b < d) (hde : d < e) (he : e ≤ 2 * p)
    (had : c a = c d) (hbe : c b = c e) :
    c a = c b :=
  le_antisymm
    (treeWalk_le_between_of_eq hc hab.le hbd.le (hde.le.trans he) had)
    (had ▸ treeWalk_le_between_of_eq hc hbd.le hde.le he hbe)

/-! #### Cyclic successor in a noncrossing partition and Kreweras pairing -/

private noncomputable def cyclicSucc {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (r : Fin p) : Fin p :=
  if hgt : ({x ∈ P.part r | r < x}).Nonempty then ({x ∈ P.part r | r < x}).min' hgt
  else (P.part r).min' ⟨r, P.mem_part_self.2 (mem_univ r)⟩

private noncomputable def krewerasPartner {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (r : Fin p) : Fin p :=
  (finRotate p).symm (cyclicSucc P r)

private theorem cyclicSucc_mem_part {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (r : Fin p) :
    cyclicSucc P r ∈ P.part r := by
  unfold cyclicSucc; split_ifs with hgt
  · exact (mem_filter.1 (({x ∈ P.part r | r < x}).min'_mem hgt)).1
  · exact (P.part r).min'_mem _

private theorem krewerasPartner_spec {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} (hP : P.IsNoncrossing) (r : Fin p) :
    finRotate p (krewerasPartner P r) ∈ P.part r ∧
      krewerasPartner P r ∈ P.kreweras.part r := by
  have hrot : finRotate p (krewerasPartner P r) = cyclicSucc P r := Equiv.apply_symm_apply _ _
  refine ⟨hrot.symm ▸ cyclicSucc_mem_part P r, ?_⟩
  let s := krewerasPartner P r
  have hrB : r ∈ P.part r := P.mem_part_self.2 (mem_univ r)
  refine Finpartition.mem_part_kreweras_iff.2 ⟨mem_univ r, mem_univ s, fun a b hb ha ↦ ?_⟩
  have hPba : P.part b = P.part a := P.part_eq_of_mem (P.part_mem.2 (mem_univ a)) hb
  by_cases hgt : ({x ∈ P.part r | r < x}).Nonempty
  · let r' := ({x ∈ P.part r | r < x}).min' hgt
    have hc : cyclicSucc P r = r' := by simp [cyclicSucc, hgt, r']
    have hs_val : s.val = if r'.val = 0 then p - 1 else r'.val - 1 := by
      simpa [s, krewerasPartner, hc] using val_finRotate_symm r'
    obtain ⟨hr'B, hrr'⟩ := mem_filter.1 (({x ∈ P.part r | r < x}).min'_mem hgt)
    have hr'_min : ∀ z ∈ P.part r, r < z → r' ≤ z :=
      fun z hz hrz ↦ ({x ∈ P.part r | r < x}).min'_le z (mem_filter.2 ⟨hz, hrz⟩)
    have hr'_pos : r'.val ≠ 0 := by have : r.val < r'.val := hrr'; omega
    simp only [hr'_pos, ↓reduceIte] at hs_val
    have hrs : r ≤ s := Fin.le_def.2 (by have : r.val < r'.val := hrr'; omega)
    rw [Set.uIoc_of_le hrs, Set.mem_Ioc] at ha ⊢
    have har' : a < r' := Fin.lt_def.2 (by have : a.val ≤ s.val := ha.2; omega)
    have haB : a ∉ P.part r := fun h ↦ (hr'_min a h ha.1).not_gt har'
    have hPaB : P.part a ≠ P.part r := fun h ↦ haB (h ▸ P.mem_part_self.2 (mem_univ a))
    have hbB : b ∉ P.part r := fun h ↦ hPaB (hPba.symm.trans
      (P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) h))
    have hPar' : P.part r = P.part r' :=
      (P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) hr'B).symm
    refine ⟨lt_of_not_ge fun hbr ↦ ?_, Fin.le_def.2 ?_⟩
    · have hbr' : b < r := lt_of_le_of_ne hbr fun h ↦ hbB (h ▸ hrB)
      exact hPaB (hPba.symm.trans (hP.part_eq_part (mem_univ b) (mem_univ r)
        hPba hPar' hbr' ha.1 har'))
    · have hbr' : b < r' := lt_of_not_ge fun hr'b ↦ by
        have hr'b' : r' < b := lt_of_le_of_ne hr'b fun h ↦ hbB (h ▸ hr'B)
        exact hPaB (hP.part_eq_part (mem_univ r) (mem_univ a)
          hPar' hPba.symm ha.1 har' hr'b').symm
      have : b.val < r'.val := hbr'; omega
  · have hrmax : ∀ z ∈ P.part r, z ≤ r :=
      fun z hz ↦ not_lt.1 fun hrz ↦ hgt ⟨z, mem_filter.2 ⟨hz, hrz⟩⟩
    let r' := (P.part r).min' ⟨r, hrB⟩
    have hc : cyclicSucc P r = r' := by simp [cyclicSucc, hgt, r']
    have hs_val : s.val = if r'.val = 0 then p - 1 else r'.val - 1 := by
      simpa [s, krewerasPartner, hc] using val_finRotate_symm r'
    have hr'B : r' ∈ P.part r := (P.part r).min'_mem _
    have hr'min : ∀ z ∈ P.part r, r' ≤ z := fun z hz ↦ (P.part r).min'_le z hz
    have hPar' : P.part r' = P.part r := P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) hr'B
    by_cases hr'0 : r'.val = 0
    · simp only [hr'0, ↓reduceIte] at hs_val
      have hrs : r ≤ s := Fin.le_def.2 (by have := r.isLt; omega)
      rw [Set.uIoc_of_le hrs, Set.mem_Ioc] at ha ⊢
      have haB : a ∉ P.part r := fun h ↦ ha.1.not_ge (hrmax a h)
      have hPaB : P.part a ≠ P.part r := fun h ↦ haB (h ▸ P.mem_part_self.2 (mem_univ a))
      have hbB : b ∉ P.part r := fun h ↦ hPaB (hPba.symm.trans
        (P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) h))
      refine ⟨lt_of_not_ge fun hbr ↦ ?_, Fin.le_def.2 (by have := b.isLt; omega)⟩
      have hbr' : b < r := lt_of_le_of_ne hbr fun h ↦ hbB (h ▸ hrB)
      have hr'b : r' < b := lt_of_le_of_ne (Fin.le_def.2 (by omega)) fun h ↦ hbB (h ▸ hr'B)
      exact hPaB (hPba.symm.trans ((hP.part_eq_part (mem_univ r') (mem_univ b)
        hPar' hPba hr'b hbr' ha.1).symm.trans hPar'))
    · simp only [hr'0, ↓reduceIte] at hs_val
      have hsr : s < r := Fin.lt_def.2 (by have : r'.val ≤ r.val := hr'min r hrB; omega)
      rw [Set.uIoc_comm, Set.uIoc_of_le hsr.le, Set.mem_Ioc] at ha ⊢
      have hr'a : r' ≤ a := Fin.le_def.2 (by have : s.val < a.val := ha.1; omega)
      by_cases haB : a ∈ P.part r
      · have hPar_a : P.part a = P.part r := P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) haB
        have hbB : b ∈ P.part r := hPar_a ▸ hb
        exact ⟨Fin.lt_def.2 (by have : r'.val ≤ b.val := hr'min b hbB; omega), hrmax b hbB⟩
      · have hPaB : P.part a ≠ P.part r := fun h ↦ haB (h ▸ P.mem_part_self.2 (mem_univ a))
        have hbB : b ∉ P.part r := fun h ↦ hPaB (hPba.symm.trans
          (P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) h))
        have hr'a' : r' < a := lt_of_le_of_ne hr'a fun h ↦ haB (h ▸ hr'B)
        have har' : a < r := lt_of_le_of_ne ha.2 fun h ↦ haB (h ▸ hrB)
        refine ⟨lt_of_not_ge fun hbs ↦ ?_, le_of_not_gt fun hrb ↦ ?_⟩
        · have hbr' : b < r' := Fin.lt_def.2 (by
            have : b.val ≤ s.val := hbs
            have : b.val ≠ r'.val := Fin.val_ne_of_ne (fun h ↦ hbB (h ▸ hr'B))
            omega)
          exact hPaB (hPba.symm.trans ((hP.part_eq_part (mem_univ b) (mem_univ r')
            hPba hPar' hbr' hr'a' har').trans hPar'))
        · exact hPaB ((hP.part_eq_part (mem_univ r') (mem_univ a)
            hPar' hPba.symm hr'a' har' hrb).symm.trans hPar')

private theorem krewerasPartner_bijective {p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) :
    Function.Bijective (krewerasPartner P) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun r₁ r₂ heq ↦ ?_, rfl⟩
  have hrot : cyclicSucc P r₁ = cyclicSucc P r₂ := (finRotate p).symm.injective heq
  have hB : P.part r₁ = P.part r₂ :=
    (P.part_eq_of_mem (P.part_mem.2 (mem_univ r₁)) (cyclicSucc_mem_part P r₁)).symm.trans
      (P.part_eq_of_mem (P.part_mem.2 (mem_univ r₂)) (hrot ▸ cyclicSucc_mem_part P r₂))
  have hr₁B : r₁ ∈ P.part r₂ := hB ▸ P.mem_part_self.2 (mem_univ r₁)
  have hr₂B : r₂ ∈ P.part r₂ := P.mem_part_self.2 (mem_univ r₂)
  unfold cyclicSucc at hrot; simp_rw [hB] at hrot
  split_ifs at hrot with hgt₁ hgt₂ hgt₂
  · rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hle := ({x ∈ P.part r₂ | r₁ < x}).min'_le r₂ (mem_filter.2 ⟨hr₂B, hlt⟩)
      have hlt' := (mem_filter.1 (({x ∈ P.part r₂ | r₂ < x}).min'_mem hgt₂)).2
      rw [← hrot] at hlt'; exact absurd (hle.trans_lt hlt') (lt_irrefl _)
    · rfl
    · have hle := ({x ∈ P.part r₂ | r₂ < x}).min'_le r₁ (mem_filter.2 ⟨hr₁B, hgt⟩)
      have hlt' := (mem_filter.1 (({x ∈ P.part r₂ | r₁ < x}).min'_mem hgt₁)).2
      rw [hrot] at hlt'; exact absurd (hle.trans_lt hlt') (lt_irrefl _)
  · have hlt' := (mem_filter.1 (({x ∈ P.part r₂ | r₁ < x}).min'_mem hgt₁)).2
    rw [hrot] at hlt'; exact absurd ((P.part r₂).min'_le r₁ hr₁B) hlt'.not_ge
  · have hlt' := (mem_filter.1 (({x ∈ P.part r₂ | r₂ < x}).min'_mem hgt₂)).2
    rw [← hrot] at hlt'; exact absurd ((P.part r₂).min'_le r₂ hr₂B) hlt'.not_ge
  · have hmax₁ : ∀ z ∈ P.part r₂, z ≤ r₁ :=
      fun z hz ↦ not_lt.1 fun h ↦ hgt₁ ⟨z, mem_filter.2 ⟨hz, h⟩⟩
    have hmax₂ : ∀ z ∈ P.part r₂, z ≤ r₂ :=
      fun z hz ↦ not_lt.1 fun h ↦ hgt₂ ⟨z, mem_filter.2 ⟨hz, h⟩⟩
    exact le_antisymm (hmax₂ r₁ hr₁B) (hmax₁ r₂ hr₂B)

private theorem walkEdgeParts_krewerasPartner {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} (hP : P.IsNoncrossing) (r : Fin p) :
    walkEdgeParts P P.kreweras ⟨2 * (krewerasPartner P r).val + 1, by omega⟩ =
      walkEdgeParts P P.kreweras ⟨2 * r.val, by omega⟩ := by
  obtain ⟨hrot, hsK⟩ := krewerasPartner_spec hP r
  have hodd : (2 * (krewerasPartner P r).val + 1) % 2 ≠ 0 := by omega
  have hdiv₁ : (⟨(2 * (krewerasPartner P r).val + 1) / 2, by omega⟩ : Fin p) =
      krewerasPartner P r := Fin.ext (by dsimp only; omega)
  have hev₀ : 2 * r.val % 2 = 0 := by omega
  have hdiv₀ : (⟨2 * r.val / 2, by omega⟩ : Fin p) = r := Fin.ext (by dsimp only; omega)
  simp only [walkEdgeParts, hodd, ↓reduceIte, hdiv₁, hev₀, hdiv₀]
  exact Prod.ext
    (P.part_eq_of_mem (P.part_mem.2 (mem_univ r)) hrot)
    (P.kreweras.part_eq_of_mem (P.kreweras.part_mem.2 (mem_univ r)) hsK)

/-- For `1 ≤ p`, the alternating cyclic word of `P` and `Q` has no singleton unordered edge and
attains `#P.parts + #Q.parts = p + 1` if and only if `P` is noncrossing and `Q = P.kreweras`. -/
theorem no_singleton_edge_and_card_parts_eq_iff_kreweras {p : ℕ} (hp : 1 ≤ p)
    (P Q : Finpartition (Finset.univ : Finset (Fin p))) :
    ((∀ i, ∃ i' ≠ i,
        s(bipartitePartitionWalk P Q i',
          bipartitePartitionWalk P Q (finRotate (2 * p) i')) =
        s(bipartitePartitionWalk P Q i,
          bipartitePartitionWalk P Q (finRotate (2 * p) i))) ∧
      #P.parts + #Q.parts = p + 1) ↔
    P.IsNoncrossing ∧ Q = P.kreweras := by
  constructor
  · rintro ⟨hno, hcard⟩
    have : NeZero p := ⟨by omega⟩
    let w := bipartitePartitionWalk P Q
    have hv : #(Finset.univ.image w) = p + 1 := by
      simpa [w, card_image_bipartitePartitionWalk] using hcard
    let v := TauCeti.TreeWalk.cyclicPath w
    have hc : TauCeti.TreeWalk.IsTreeWalk p (TauCeti.TreeWalk.canonicalWalk v) :=
      TauCeti.TreeWalk.isTreeWalk_canonicalWalk_cyclic w hno hv
    have hv_apply (i : Fin (2 * p)) : v i.castSucc = w i :=
      TauCeti.TreeWalk.cyclicPath_castSucc w i
    have hcw_eq (i j : Fin (2 * p)) :
        TauCeti.TreeWalk.canonicalWalk v i.val = TauCeti.TreeWalk.canonicalWalk v j.val ↔
          w i = w j := by
      simpa [hv_apply] using TauCeti.TreeWalk.canonicalWalk_eq_iff v i.castSucc j.castSucc
    have hint : (P.interlace Q).IsNoncrossing := by
      refine Finpartition.isNoncrossing_iff_part.2 ?_
      intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ h₁₂ h₂₃ h₃₄
      let idxOfLex : Fin p ×ₗ Bool → Fin (2 * p) :=
        fun x ↦ ⟨2 * (ofLex x).1.val + (ofLex x).2.toNat, by
          have := (ofLex x).1.isLt; cases (ofLex x).2 <;> simp ; omega⟩
      have hmono : StrictMono idxOfLex := by
        intro a b hab
        obtain ⟨⟨ra, ba⟩, rfl⟩ := toLex.surjective a
        obtain ⟨⟨rb, bb⟩, rfl⟩ := toLex.surjective b
        rw [Prod.Lex.toLex_lt_toLex] at hab; rw [Fin.lt_def]
        rcases hab with hab | ⟨rfl, hab⟩
        · have : ra.val < rb.val := hab
          cases ba <;> cases bb <;> simp [idxOfLex] <;> omega
        · dsimp only at hab
          cases ba <;> cases bb <;> first | exact absurd hab (by decide) | simp [idxOfLex]
      have hpart_w (x y : Fin p ×ₗ Bool) :
          y ∈ (P.interlace Q).part x ↔ w (idxOfLex x) = w (idxOfLex y) := by
        obtain ⟨⟨rx, bx⟩, rfl⟩ := toLex.surjective x
        obtain ⟨⟨ry, by_⟩, rfl⟩ := toLex.surjective y
        cases bx <;> cases by_
        · simpa [idxOfLex, w, Finpartition.part_interlace_false] using
            ⟨fun h ↦ (P.part_eq_of_mem (P.part_mem.2 (mem_univ rx)) h).symm,
              fun h ↦ h ▸ P.mem_part_self.2 (mem_univ ry)⟩
        · simp [idxOfLex, w, Finpartition.part_interlace_false]
        · simp [idxOfLex, w, Finpartition.part_interlace_true]
        · simpa [idxOfLex, w, Finpartition.part_interlace_true] using
            ⟨fun h ↦ (Q.part_eq_of_mem (Q.part_mem.2 (mem_univ rx)) h).symm,
              fun h ↦ h ▸ Q.mem_part_self.2 (mem_univ ry)⟩
      have hw₁₃ : w (idxOfLex x₁) = w (idxOfLex x₃) := (hpart_w x₁ x₃).1 hx₃
      have hw₂₄ : w (idxOfLex x₂) = w (idxOfLex x₄) := (hpart_w x₂ x₄).1 hx₄
      have hcw₁₂ := treeWalk_noncrossing hc
        (Fin.lt_def.1 (hmono h₁₂)) (Fin.lt_def.1 (hmono h₂₃)) (Fin.lt_def.1 (hmono h₃₄))
        (idxOfLex x₄).isLt.le ((hcw_eq _ _).2 hw₁₃) ((hcw_eq _ _).2 hw₂₄)
      have hw₁₂ : w (idxOfLex x₁) = w (idxOfLex x₂) := (hcw_eq _ _).1 hcw₁₂
      exact ((P.interlace Q).mem_part_iff_part_eq_part hx₂ hx₁).1 ((hpart_w x₁ x₂).2 hw₁₂) |>.symm
    obtain ⟨hP, -, hQle⟩ := Finpartition.isNoncrossing_interlace_iff.1 hint
    have hKcard := hP.card_parts_add_card_parts_kreweras ⟨⟨0, hp⟩, mem_univ _⟩
    rw [card_univ, Fintype.card_fin] at hKcard
    exact ⟨hP, Finpartition.eq_of_le_of_card_parts_le hQle (by omega)⟩
  · rintro ⟨hP, rfl⟩
    have hKcard := hP.card_parts_add_card_parts_kreweras ⟨⟨0, hp⟩, mem_univ _⟩
    rw [card_univ, Fintype.card_fin] at hKcard
    refine ⟨fun i ↦ ?_, hKcard⟩
    rcases even_or_odd_fin_two_mul i with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨⟨2 * (krewerasPartner P r).val + 1, by omega⟩, ?_, ?_⟩
      · intro h; rw [Fin.ext_iff] at h; dsimp only at h; omega
      · rw [sym2_bipartitePartitionWalk_eq_iff]; exact walkEdgeParts_krewerasPartner hP r
    · obtain ⟨r₀, rfl⟩ := (krewerasPartner_bijective P).2 r
      refine ⟨⟨2 * r₀.val, by omega⟩, ?_, ?_⟩
      · intro h; rw [Fin.ext_iff] at h; dsimp only at h; omega
      · rw [sym2_bipartitePartitionWalk_eq_iff]; exact (walkEdgeParts_krewerasPartner hP r₀).symm

/-- When `P` is noncrossing and `Q = P.kreweras` (`1 ≤ p`), every unordered edge of
`bipartitePartitionWalk P Q` has multiplicity `2`, traversed once at an even index `2 * r` and
once at an odd index `2 * r' + 1`. -/
theorem exists_even_odd_edge_fiber_of_isNoncrossing_kreweras {p : ℕ} (hp : 1 ≤ p)
    {P Q : Finpartition (Finset.univ : Finset (Fin p))}
    (hP : P.IsNoncrossing) (hQ : Q = P.kreweras) (i : Fin (2 * p)) :
    #{j : Fin (2 * p) |
        s(bipartitePartitionWalk P Q j,
          bipartitePartitionWalk P Q (finRotate (2 * p) j)) =
        s(bipartitePartitionWalk P Q i,
          bipartitePartitionWalk P Q (finRotate (2 * p) i))} = 2 ∧
      ∃ r r' : Fin p,
        ({j ∈ Finset.univ |
          s(bipartitePartitionWalk P Q j,
            bipartitePartitionWalk P Q (finRotate (2 * p) j)) =
          s(bipartitePartitionWalk P Q i,
            bipartitePartitionWalk P Q (finRotate (2 * p) i))} : Finset (Fin (2 * p))) =
          {⟨2 * r.val, by omega⟩, ⟨2 * r'.val + 1, by omega⟩} := by
  subst hQ
  obtain ⟨hno, hcard⟩ :=
    (no_singleton_edge_and_card_parts_eq_iff_kreweras hp P P.kreweras).2 ⟨hP, rfl⟩
  have hv : #(Finset.univ.image (bipartitePartitionWalk P P.kreweras)) = p + 1 := by
    simpa [card_image_bipartitePartitionWalk] using hcard
  have htwo := (TauCeti.ne_and_card_edge_fiber_eq_two_of_no_singleton_edge_of_card_image_eq
    (bipartitePartitionWalk P P.kreweras) hno hv).2 i
  let F : Finset (Fin (2 * p)) := {j ∈ Finset.univ |
    s(bipartitePartitionWalk P P.kreweras j,
      bipartitePartitionWalk P P.kreweras (finRotate (2 * p) j)) =
    s(bipartitePartitionWalk P P.kreweras i,
      bipartitePartitionWalk P P.kreweras (finRotate (2 * p) i))}
  have hex_even : ∃ r : Fin p, (⟨2 * r.val, by omega⟩ : Fin (2 * p)) ∈ F := by
    rcases even_or_odd_fin_two_mul i with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
    · exact ⟨idx, by simp [F]⟩
    · obtain ⟨r₀, rfl⟩ := (krewerasPartner_bijective P).2 idx
      refine ⟨r₀, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [sym2_bipartitePartitionWalk_eq_iff]; exact (walkEdgeParts_krewerasPartner hP r₀).symm
  obtain ⟨r, hrF⟩ := hex_even
  let r' := krewerasPartner P r
  have hr'F : (⟨2 * r'.val + 1, by omega⟩ : Fin (2 * p)) ∈ F := by
    rw [mem_filter] at hrF ⊢
    exact ⟨mem_univ _, ((sym2_bipartitePartitionWalk_eq_iff _ _ _ _).2
      (walkEdgeParts_krewerasPartner hP r)).trans hrF.2⟩
  have hne_pair : (⟨2 * r.val, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * r'.val + 1, by omega⟩ := by
    intro h; rw [Fin.ext_iff] at h; dsimp only at h; omega
  have hsub : ({⟨2 * r.val, by omega⟩, ⟨2 * r'.val + 1, by omega⟩} : Finset (Fin (2 * p))) ⊆ F := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · exact hrF
    · exact (mem_singleton.1 hx) ▸ hr'F
  refine ⟨htwo, r, r', (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [card_pair hne_pair]; exact htwo.le

/-! ### Kernel partition counting and falling factorial bounds -/

private theorem card_parts_ofSetSetoid_ker_univ {k n : ℕ} (f : Fin k → Fin n) :
    #(Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ).parts = #(Finset.univ.image f) := by
  symm
  refine Finset.card_bij (fun y _ ↦ (Finset.univ : Finset (Fin k)).filter (fun x ↦ f x = y))
      ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    rw [Finpartition.ofSetSetoid_parts]
    exact mem_image.2 ⟨x, mem_univ x, by ext z; simp [Setoid.ker_def, eq_comm]⟩
  · intro y₁ hy₁ y₂ _ heq
    obtain ⟨x₁, -, rfl⟩ := mem_image.1 hy₁
    have hx₁ : x₁ ∈ (Finset.univ : Finset (Fin k)).filter (fun x ↦ f x = f x₁) := by simp
    rw [heq] at hx₁; simpa using hx₁
  · intro B hB
    rw [Finpartition.ofSetSetoid_parts] at hB
    obtain ⟨x, -, rfl⟩ := mem_image.1 hB
    exact ⟨f x, mem_image_of_mem f (mem_univ x), by ext z; simp [Setoid.ker_def, eq_comm]⟩

private theorem card_functions_with_ker_eq_descFactorial {k n : ℕ}
    (σ : Finpartition (Finset.univ : Finset (Fin k))) :
    #(Finset.univ.filter fun f : Fin k → Fin n ↦
        Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ = σ) =
      n.descFactorial #σ.parts := by
  let e : {f : Fin k → Fin n // Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ = σ} ≃
      (σ.parts ↪ Fin n) :=
    { toFun := fun f ↦
        { toFun := fun B ↦ f.1 (B.1.min' (σ.nonempty_of_mem_parts B.2))
          inj' := fun B₁ B₂ heq ↦ by
            let x₁ := B₁.1.min' (σ.nonempty_of_mem_parts B₁.2)
            let x₂ := B₂.1.min' (σ.nonempty_of_mem_parts B₂.2)
            have hx₂ : x₂ ∈ (Finpartition.ofSetSetoid (Setoid.ker f.1) Finset.univ).part x₁ :=
              (Finpartition.mem_part_ofSetSetoid_iff_rel Finset.univ).2
                ⟨mem_univ _, mem_univ _, heq⟩
            rw [f.2, σ.part_eq_of_mem B₁.2 (B₁.1.min'_mem _)] at hx₂
            exact Subtype.ext (σ.eq_of_mem_parts B₁.2 B₂.2 hx₂ (B₂.1.min'_mem _)) }
      invFun := fun g ↦
        ⟨fun x ↦ g ⟨σ.part x, σ.part_mem.2 (mem_univ x)⟩,
          Finpartition.ext_of_part fun x _ ↦ by
            ext y; rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
            simp only [mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
            exact ⟨fun h ↦ σ.mem_part_of_part_eq_part (mem_univ x) h,
              fun h ↦ (σ.part_eq_of_mem (σ.part_mem.2 (mem_univ x)) h).symm⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun x ↦ by
        dsimp only
        let B : σ.parts := ⟨σ.part x, σ.part_mem.2 (mem_univ x)⟩
        have hm : B.1.min' (σ.nonempty_of_mem_parts B.2) ∈
            (Finpartition.ofSetSetoid (Setoid.ker f.1) Finset.univ).part x := by
          rw [f.2]; exact B.1.min'_mem _
        exact ((Finpartition.mem_part_ofSetSetoid_iff_rel Finset.univ).1 hm).2.2.symm
      right_inv := fun g ↦ DFunLike.ext _ _ fun B ↦ by
        change g ⟨σ.part (B.1.min' (σ.nonempty_of_mem_parts B.2)),
          σ.part_mem.2 (mem_univ _)⟩ = g B
        congr 1
        exact Subtype.ext (σ.part_eq_of_mem B.2 (B.1.min'_mem _)) }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, Fintype.card_subtype] at hcard
  exact hcard

private theorem card_functions_image_le_bound {k n d : ℕ} (hn : 1 ≤ n) :
    #(Finset.univ.filter fun f : Fin k → Fin n ↦ #(Finset.univ.image f) ≤ d) ≤
      Fintype.card (Finpartition (Finset.univ : Finset (Fin k))) * n ^ d := by
  let kerMap : (Fin k → Fin n) → Finpartition (Finset.univ : Finset (Fin k)) :=
    fun f ↦ Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ
  let Pset := Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin k)) ↦ #σ.parts ≤ d
  have hfib : (Finset.univ.filter fun f : Fin k → Fin n ↦ #(Finset.univ.image f) ≤ d) =
      Pset.biUnion (fun σ ↦ Finset.univ.filter fun f : Fin k → Fin n ↦ kerMap f = σ) := by
    ext f; simp [Pset, kerMap, card_parts_ofSetSetoid_ker_univ]
  rw [hfib]
  calc
    #(Pset.biUnion fun σ ↦ Finset.univ.filter fun f : Fin k → Fin n ↦ kerMap f = σ)
      ≤ ∑ σ ∈ Pset, #(Finset.univ.filter fun f : Fin k → Fin n ↦ kerMap f = σ) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ Pset, n ^ d := Finset.sum_le_sum fun σ hσ ↦ by
        rw [card_functions_with_ker_eq_descFactorial]
        exact (Nat.descFactorial_le_pow n #σ.parts).trans
          (Nat.pow_le_pow_right hn (mem_filter.1 hσ).2)
    _ = #Pset * n ^ d := by simp [Finset.sum_const]
    _ ≤ Fintype.card (Finpartition (Finset.univ : Finset (Fin k))) * n ^ d :=
        Nat.mul_le_mul_right _ (card_filter_le _ _)

private theorem pow_le_descFactorial_add_sq_mul_pow (n : ℕ) :
    ∀ t : ℕ, 1 ≤ t → n ^ t ≤ n.descFactorial t + t ^ 2 * n ^ (t - 1)
  | 0, ht => absurd ht (by omega)
  | 1, _ => by simp
  | t + 2, _ => by
    have ih := pow_le_descFactorial_add_sq_mul_pow n (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    by_cases hnt : n ≤ t + 1
    · calc
        n ^ (t + 2) = n * n ^ (t + 1) := pow_succ' n (t + 1)
        _ ≤ (t + 1) * n ^ (t + 1) := Nat.mul_le_mul_right _ hnt
        _ ≤ (t + 2) ^ 2 * n ^ (t + 1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ n.descFactorial (t + 2) + (t + 2) ^ 2 * n ^ (t + 1) := Nat.le_add_left _ _
    · have hn_split : n = (n - (t + 1)) + (t + 1) := by omega
      have hdesc_le : n.descFactorial (t + 1) ≤ n ^ (t + 1) := Nat.descFactorial_le_pow n (t + 1)
      calc
        n ^ (t + 2) = n * n ^ (t + 1) := pow_succ' n (t + 1)
        _ ≤ n * (n.descFactorial (t + 1) + (t + 1) ^ 2 * n ^ t) := Nat.mul_le_mul_left n ih
        _ = ((n - (t + 1)) + (t + 1)) * n.descFactorial (t + 1) + (t + 1) ^ 2 * n ^ (t + 1) := by
            rw [mul_add, ← mul_assoc, mul_comm n ((t + 1) ^ 2), mul_assoc, ← pow_succ' n t]
            nth_rw 1 [hn_split]
        _ = n.descFactorial (t + 2) + (t + 1) * n.descFactorial (t + 1) +
              (t + 1) ^ 2 * n ^ (t + 1) := by rw [Nat.descFactorial_succ n (t + 1), add_mul]
        _ ≤ n.descFactorial (t + 2) + (t + 1) * n ^ (t + 1) + (t + 1) ^ 2 * n ^ (t + 1) := by
            have := Nat.mul_le_mul_left (t + 1) hdesc_le; omega
        _ ≤ n.descFactorial (t + 2) + (t + 2) ^ 2 * n ^ (t + 1) := by
            have hpoly : (t + 1) + (t + 1) ^ 2 ≤ (t + 2) ^ 2 := by nlinarith
            rw [add_assoc, ← add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hpoly) _

/-! ### Independent-array monomial expectation engine -/

private def orientConj (b : Bool) (z : ℂ) : ℂ := bif b then star z else z

private theorem continuous_orientConj (b : Bool) : Continuous (orientConj b) := by
  cases b
  · exact continuous_id
  · exact continuous_star

private theorem norm_orientConj (b : Bool) (z : ℂ) : ‖orientConj b z‖ = ‖z‖ := by
  cases b <;> simp [orientConj]

private theorem integrable_array_monomial {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ξ₁ : Ω → ℂ}
    (hξ_lp : ∀ q : ℕ, 1 ≤ q → MemLp ξ₁ (q : ℝ≥0∞) P)
    {m n : ℕ} {Y : Fin m → Fin n → Ω → ℂ}
    (hY_id : ∀ a j, IdentDistrib (Y a j) ξ₁ P P)
    (hι : 1 ≤ Fintype.card ι) (idxOf : ι → Fin m × Fin n) (conjOf : ι → Bool) :
    Integrable (fun ω ↦ ∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) P := by
  let K := Fintype.card ι
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hfac (t : ι) :
      MemLp (fun ω ↦ orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) (K : ℝ≥0∞) P := by
    have hYlp : MemLp (Y (idxOf t).1 (idxOf t).2) (K : ℝ≥0∞) P :=
      (hY_id (idxOf t).1 (idxOf t).2).symm.memLp_snd (hξ_lp K hι)
    cases h : conjOf t
    · dsimp only [orientConj, h, Bool.cond_false]; exact hYlp
    · dsimp only [orientConj, h, Bool.cond_true]; exact hYlp.star
  have hprod := MemLp.fun_prod (s := Finset.univ) (p := fun _ ↦ (K : ℝ≥0∞)) fun t _ ↦ hfac t
  rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top K), inv_one,
    memLp_one_iff_integrable] at hprod

private theorem norm_integral_array_monomial_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ξ₁ : Ω → ℂ}
    (hξ_lp : ∀ q : ℕ, 1 ≤ q → MemLp ξ₁ (q : ℝ≥0∞) P)
    {m n : ℕ} {Y : Fin m → Fin n → Ω → ℂ}
    (hY_id : ∀ a j, IdentDistrib (Y a j) ξ₁ P P)
    (hι : 1 ≤ Fintype.card ι) (idxOf : ι → Fin m × Fin n) (conjOf : ι → Bool) :
    ‖∫ ω, (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) ∂P‖ ≤
      ∫ ω, ‖ξ₁ ω‖ ^ Fintype.card ι ∂P := by
  let K := Fintype.card ι
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hι
  have hK_ne : K ≠ 0 := by omega
  have hptwise (ω : Ω) :
      ‖∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)‖ ≤
        ∑ t : ι, (K : ℝ)⁻¹ * ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K := by
    rw [norm_prod]; simp_rw [norm_orientConj]
    have hw0 : ∀ t ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (K : ℝ)⁻¹ :=
      fun _ _ ↦ inv_nonneg.2 hK_pos.le
    have hw1 : ∑ _t ∈ (Finset.univ : Finset ι), (K : ℝ)⁻¹ = 1 := by simp [K, hK_pos.ne']
    have hz0 : ∀ t ∈ (Finset.univ : Finset ι), 0 ≤ ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K :=
      fun t _ ↦ pow_nonneg (norm_nonneg _) K
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ ↦ (K : ℝ)⁻¹) (fun t ↦ ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K) hw0 hw1 hz0
    have hlhs :
        (∏ t : ι, (‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K) ^ (K : ℝ)⁻¹) =
          ∏ t : ι, ‖Y (idxOf t).1 (idxOf t).2 ω‖ :=
      Finset.prod_congr rfl fun _ _ ↦ Real.pow_rpow_inv_natCast (norm_nonneg _) hK_ne
    rwa [hlhs] at hamgm
  have hint_mon := integrable_array_monomial hξ_lp hY_id hι idxOf conjOf
  have hint_pow (t : ι) : Integrable (fun ω ↦ ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K) P :=
    ((hY_id (idxOf t).1 (idxOf t).2).symm.memLp_snd (hξ_lp K hι)).integrable_norm_pow hK_ne
  have hid_pow (t : ι) :
      ∫ ω, ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K ∂P = ∫ ω, ‖ξ₁ ω‖ ^ K ∂P :=
    ((hY_id (idxOf t).1 (idxOf t).2).comp (continuous_norm.pow K).measurable).integral_eq
  calc
    ‖∫ ω, (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) ∂P‖
      ≤ ∫ ω, ‖∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (∑ t : ι, (K : ℝ)⁻¹ * ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K) ∂P :=
        integral_mono hint_mon.norm
          (integrable_finsetSum _ fun t _ ↦ (hint_pow t).const_mul _) hptwise
    _ = ∑ t : ι, (K : ℝ)⁻¹ * ∫ ω, ‖Y (idxOf t).1 (idxOf t).2 ω‖ ^ K ∂P := by
        rw [integral_finsetSum _ fun t _ ↦ (hint_pow t).const_mul _]
        exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
    _ = ∫ ω, ‖ξ₁ ω‖ ^ K ∂P := by
        simp_rw [hid_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (K : ℝ) * ((K : ℝ)⁻¹ * ∫ ω, ‖ξ₁ ω‖ ^ K ∂P) = _
        rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]

private theorem integral_array_monomial_eq_prod_fibers {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ξ₁ : Ω → ℂ}
    {m n : ℕ} {Y : Fin m → Fin n → Ω → ℂ}
    (hY_indep : iIndepFun (fun idx : Fin m × Fin n ↦ Y idx.1 idx.2) P)
    (hY_id : ∀ a j, IdentDistrib (Y a j) ξ₁ P P)
    (idxOf : ι → Fin m × Fin n) (conjOf : ι → Bool) :
    ∫ ω, (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) ∂P =
      ∏ e : Fin m × Fin n,
        ∫ ω, (∏ t ∈ Finset.univ with idxOf t = e, orientConj (conjOf t) (Y e.1 e.2 ω)) ∂P := by
  classical
  let f : (Fin m × Fin n) → ℂ → ℂ :=
    fun e z ↦ ∏ t ∈ Finset.univ with idxOf t = e, orientConj (conjOf t) z
  have hfib (ω : Ω) :
      (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) =
        ∏ e : Fin m × Fin n, f e (Y e.1 e.2 ω) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ)
      (fun t _ ↦ mem_univ (idxOf t))]
    exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_congr rfl fun t ht ↦ by
      rw [(mem_filter.1 ht).2]
  have hcont (s : Finset ι) : Continuous (fun z : ℂ ↦ ∏ t ∈ s, orientConj (conjOf t) z) := by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih => simp_rw [Finset.prod_cons]; exact (continuous_orientConj (conjOf a)).mul ih
  simp_rw [hfib]
  exact hY_indep.integral_fun_prod_comp (fun e ↦ (hY_id e.1 e.2).aemeasurable_fst) fun e ↦
    (hcont _).aestronglyMeasurable

private theorem integral_array_monomial_eq_zero_of_singleton {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ξ₁ : Ω → ℂ}
    (hξ_mean : ∫ ω, ξ₁ ω ∂P = 0)
    {m n : ℕ} {Y : Fin m → Fin n → Ω → ℂ}
    (hY_indep : iIndepFun (fun idx : Fin m × Fin n ↦ Y idx.1 idx.2) P)
    (hY_id : ∀ a j, IdentDistrib (Y a j) ξ₁ P P)
    (idxOf : ι → Fin m × Fin n) (conjOf : ι → Bool)
    {t₀ : ι} (ht₀ : ∀ t, idxOf t = idxOf t₀ → t = t₀) :
    ∫ ω, (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) ∂P = 0 := by
  classical
  rw [integral_array_monomial_eq_prod_fibers hY_indep hY_id idxOf conjOf]
  refine Finset.prod_eq_zero (mem_univ (idxOf t₀)) ?_
  have hsing : ({t ∈ Finset.univ | idxOf t = idxOf t₀} : Finset ι) = {t₀} := by
    ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ ht₀ t h, fun h ↦ h ▸ rfl⟩
  simp_rw [hsing, Finset.prod_singleton]
  have hmeanY : ∫ ω, Y (idxOf t₀).1 (idxOf t₀).2 ω ∂P = 0 :=
    (hY_id (idxOf t₀).1 (idxOf t₀).2).integral_eq.trans hξ_mean
  cases h : conjOf t₀
  · simpa [orientConj] using hmeanY
  · simp [orientConj, integral_conj, hmeanY]

private theorem integral_array_monomial_eq_one_of_conj_pairs {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ₁ : Ω → ℂ}
    (hξ_var : ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂P = 1)
    {m n : ℕ} {Y : Fin m → Fin n → Ω → ℂ}
    (hY_indep : iIndepFun (fun idx : Fin m × Fin n ↦ Y idx.1 idx.2) P)
    (hY_id : ∀ a j, IdentDistrib (Y a j) ξ₁ P P)
    (idxOf : ι → Fin m × Fin n) (conjOf : ι → Bool)
    (hpair : ∀ e : Fin m × Fin n,
      ({t ∈ Finset.univ | idxOf t = e} : Finset ι) = ∅ ∨
        ∃ t₁ t₂ : ι, conjOf t₁ = true ∧ conjOf t₂ = false ∧
          ({t ∈ Finset.univ | idxOf t = e} : Finset ι) = {t₁, t₂}) :
    ∫ ω, (∏ t : ι, orientConj (conjOf t) (Y (idxOf t).1 (idxOf t).2 ω)) ∂P = 1 := by
  rw [integral_array_monomial_eq_prod_fibers hY_indep hY_id idxOf conjOf]
  have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_mul', Complex.ofReal_pow]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  rcases hpair e with hemp | ⟨t₁, t₂, hc₁, hc₂, hset⟩
  · simp [hemp]
  · have hne : t₁ ≠ t₂ := fun h ↦ by rw [h, hc₂] at hc₁; exact Bool.false_ne_true hc₁
    simp_rw [hset, Finset.prod_pair hne, orientConj, hc₁, hc₂, Bool.cond_true, Bool.cond_false, hsq]
    rw [integral_complex_ofReal]
    have hvarY : ∫ ω, ‖Y e.1 e.2 ω‖ ^ 2 ∂P = 1 :=
      ((hY_id e.1 e.2).comp (continuous_norm.pow 2).measurable).integral_eq.trans hξ_var
    rw [hvarY, Complex.ofReal_one]

/-! ### Single-slot expectation and intersecting-pair moment bounds -/

private def singleSlotIdx {p m n : ℕ} (α : Fin p → Fin m) (j : Fin p → Fin n)
    (t : Fin (2 * p)) : Fin m × Fin n :=
  if t.val % 2 = 0 then (α ⟨t.val / 2, by omega⟩, j ⟨t.val / 2, by omega⟩)
  else (α (finRotate p ⟨t.val / 2, by omega⟩), j ⟨t.val / 2, by omega⟩)

private def singleSlotConj {p : ℕ} (t : Fin (2 * p)) : Bool := decide (t.val % 2 = 0)

private theorem prod_singleSlot_eq_monomial {p m n : ℕ} (y : Fin m → Fin n → ℂ)
    (α : Fin p → Fin m) (j : Fin p → Fin n) :
    (∏ r : Fin p, star (y (α r) (j r)) * y (α (finRotate p r)) (j r)) =
      ∏ t : Fin (2 * p), orientConj (singleSlotConj t)
        (y (singleSlotIdx α j t).1 (singleSlotIdx α j t).2) := by
  let e : Fin p × Bool ≃ Fin (2 * p) :=
    { toFun := fun rb ↦ ⟨2 * rb.1.val + rb.2.toNat, by
        have := rb.1.isLt; cases rb.2 <;> simp ; omega⟩
      invFun := fun t ↦ (⟨t.val / 2, by omega⟩, decide (t.val % 2 = 1))
      left_inv := fun ⟨r, b⟩ ↦ by cases b <;> refine Prod.ext (Fin.ext ?_) ?_ <;> simp ; omega
      right_inv := fun t ↦ Fin.ext (by
        dsimp only; by_cases h : t.val % 2 = 1 <;> simp [h] <;> omega) }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  have he_false : (e (r, false)).val % 2 = 0 := by dsimp [e]; omega
  have hd_false : (⟨(e (r, false)).val / 2, by omega⟩ : Fin p) = r := Fin.ext (by dsimp [e]; omega)
  have he_true : (e (r, true)).val % 2 ≠ 0 := by dsimp [e]; omega
  have hd_true : (⟨(e (r, true)).val / 2, by omega⟩ : Fin p) = r := Fin.ext (by dsimp [e]; omega)
  simp [singleSlotConj, singleSlotIdx, orientConj, he_false, hd_false, he_true, hd_true]

private theorem singleSlotIdx_eq_iff_walkEdge {p m n : ℕ} (α : Fin p → Fin m) (j : Fin p → Fin n)
    (t₁ t₂ : Fin (2 * p)) :
    let π := Finpartition.ofSetSetoid (Setoid.ker α) Finset.univ
    let σ := Finpartition.ofSetSetoid (Setoid.ker j) Finset.univ
    singleSlotIdx α j t₁ = singleSlotIdx α j t₂ ↔
      s(bipartitePartitionWalk π σ t₁,
        bipartitePartitionWalk π σ (finRotate (2 * p) t₁)) =
      s(bipartitePartitionWalk π σ t₂,
        bipartitePartitionWalk π σ (finRotate (2 * p) t₂)) := by
  intro π σ
  have hpart_ker {q : ℕ} (f : Fin p → Fin q) (x y : Fin p) :
      f x = f y ↔ (Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ).part x =
        (Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ).part y := by
    let P := Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ
    rw [← P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ y),
      Finpartition.mem_part_ofSetSetoid_iff_rel]
    simp [Setoid.ker_def, eq_comm]
  rw [sym2_bipartitePartitionWalk_eq_iff]
  unfold singleSlotIdx walkEdgeParts
  split_ifs <;> simp only [Prod.mk.injEq] <;> rw [hpart_ker α, hpart_ker j]

/-- Single-slot expectation and remainder bounds for centered unit-variance independent identically
distributed complex entries with finite moments of all orders: `bipartiteCycleProd` is integrable,
concentrates around `n ^ (p + 1 - #π.parts)` within `O_p(n ^ (p - #π.parts))` when the kernel
partition `π` of `α` is noncrossing, and is `O_p(n ^ (p - #π.parts))` when `π` is crossing. -/
theorem exists_bipartiteCycleProd_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ₁ : Ω → ℂ)
    (hξ_lp : ∀ q : ℕ, 1 ≤ q → MemLp ξ₁ (q : ℝ≥0∞) P)
    (hξ_mean : ∫ ω, ξ₁ ω ∂P = 0)
    (hξ_var : ∫ ω, ‖ξ₁ ω‖ ^ 2 ∂P = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ), 1 ≤ n →
      ∀ (Y : Fin m → Fin n → Ω → ℂ),
        iIndepFun (fun idx : Fin m × Fin n ↦ Y idx.1 idx.2) P →
        (∀ a j, IdentDistrib (Y a j) ξ₁ P P) →
        ∀ (α : Fin p → Fin m),
          let π := Finpartition.ofSetSetoid (Setoid.ker α) Finset.univ
          let s := #π.parts
          Integrable (fun ω ↦ bipartiteCycleProd (fun a j ↦ Y a j ω) α) P ∧
            (π.IsNoncrossing →
              ‖(∫ ω, bipartiteCycleProd (fun a j ↦ Y a j ω) α ∂P) -
                (n : ℂ) ^ (p + 1 - s)‖ ≤ C * (n : ℝ) ^ (p - s)) ∧
            (¬ π.IsNoncrossing →
              ‖∫ ω, bipartiteCycleProd (fun a j ↦ Y a j ω) α ∂P‖ ≤
                C * (n : ℝ) ^ (p - s)) := by
  let Npart : ℕ := Fintype.card (Finpartition (Finset.univ : Finset (Fin p)))
  let μ2p : ℝ := ∫ ω, ‖ξ₁ ω‖ ^ (2 * p) ∂P
  have hμ2p_nonneg : 0 ≤ μ2p := integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) _
  refine ⟨(Npart : ℝ) * μ2p + (p ^ 2 : ℝ), by positivity, ?_⟩
  intro m n hn Y hY_indep hY_id α π s
  have hne_p : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, mem_univ _⟩
  have hs_pos : 1 ≤ s := Finset.card_pos.2 (π.parts_nonempty hne_p.ne_empty)
  have hs_le_p : s ≤ p := by
    change #π.parts ≤ p; rw [card_parts_ofSetSetoid_ker_univ]; exact card_image_le.trans (by simp)
  have hcard2p : 1 ≤ Fintype.card (Fin (2 * p)) := by simp; omega
  let mon (j : Fin p → Fin n) (ω : Ω) : ℂ :=
    ∏ t : Fin (2 * p), orientConj (singleSlotConj t)
      (Y (singleSlotIdx α j t).1 (singleSlotIdx α j t).2 ω)
  have hbcp (ω : Ω) :
      bipartiteCycleProd (fun a j ↦ Y a j ω) α = ∑ j : Fin p → Fin n, mon j ω := by
    rw [bipartiteCycleProd_eq_sum_prod]
    exact Finset.sum_congr rfl fun j _ ↦ prod_singleSlot_eq_monomial (fun a b ↦ Y a b ω) α j
  have hint_mon (j : Fin p → Fin n) : Integrable (mon j) P :=
    integrable_array_monomial hξ_lp hY_id hcard2p (singleSlotIdx α j) singleSlotConj
  have hint_bcp : Integrable (fun ω ↦ bipartiteCycleProd (fun a j ↦ Y a j ω) α) P := by
    simp_rw [hbcp]; exact integrable_finsetSum _ fun j _ ↦ hint_mon j
  have hint_eq :
      ∫ ω, bipartiteCycleProd (fun a j ↦ Y a j ω) α ∂P =
        ∑ j : Fin p → Fin n, ∫ ω, mon j ω ∂P := by
    simp_rw [hbcp]; exact integral_finsetSum _ fun j _ ↦ hint_mon j
  let kerJ (j : Fin p → Fin n) : Finpartition (Finset.univ : Finset (Fin p)) :=
    Finpartition.ofSetSetoid (Setoid.ker j) Finset.univ
  have hvanish_or_le (j : Fin p → Fin n) (hjk : ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras)) :
      ∫ ω, mon j ω ∂P = 0 ∨ #(Finset.univ.image j) ≤ p - s := by
    by_cases hno : ∀ t : Fin (2 * p), ∃ t' ≠ t, singleSlotIdx α j t' = singleSlotIdx α j t
    · right
      have hno_walk : ∀ i : Fin (2 * p), ∃ i' ≠ i,
          s(bipartitePartitionWalk π (kerJ j) i',
            bipartitePartitionWalk π (kerJ j) (finRotate (2 * p) i')) =
          s(bipartitePartitionWalk π (kerJ j) i,
            bipartitePartitionWalk π (kerJ j) (finRotate (2 * p) i)) := fun i ↦ by
        obtain ⟨i', hne, heq⟩ := hno i
        exact ⟨i', hne, (singleSlotIdx_eq_iff_walkEdge α j i' i).1 heq⟩
      have hle_sum := card_parts_add_card_parts_le_of_no_singleton_edge π (kerJ j) hno_walk
      have hne_sum : s + #(kerJ j).parts ≠ p + 1 := fun heq_sum ↦
        hjk ((no_singleton_edge_and_card_parts_eq_iff_kreweras hp π (kerJ j)).1 ⟨hno_walk, heq_sum⟩)
      rw [← card_parts_ofSetSetoid_ker_univ j]
      change #(kerJ j).parts ≤ p - s; omega
    · left; push Not at hno; obtain ⟨t₀, ht₀⟩ := hno
      exact integral_array_monomial_eq_zero_of_singleton hξ_mean hY_indep hY_id
        (singleSlotIdx α j) singleSlotConj fun t ht ↦ by_contra fun hne ↦ ht₀ t hne ht
  let Ssub : Finset (Fin p → Fin n) := Finset.univ.filter fun j ↦
    ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras) ∧ #(Finset.univ.image j) ≤ p - s
  have hsub_bound :
      ‖∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
          ∫ ω, mon j ω ∂P‖ ≤ (Npart : ℝ) * μ2p * (n : ℝ) ^ (p - s) := by
    have hsplit :
        (∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
            ∫ ω, mon j ω ∂P) = ∑ j ∈ Ssub, ∫ ω, mon j ω ∂P := by
      dsimp only [Ssub]; rw [← Finset.filter_filter]
      exact (Finset.sum_filter_of_ne fun j hj hne0 ↦
        (hvanish_or_le j (mem_filter.1 hj).2).resolve_left hne0).symm
    rw [hsplit]
    have hcard_sub : #Ssub ≤ Npart * n ^ (p - s) :=
      (card_le_card (fun j hj ↦ mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2.2⟩)).trans
        (card_functions_image_le_bound hn)
    calc
      ‖∑ j ∈ Ssub, ∫ ω, mon j ω ∂P‖
        ≤ ∑ j ∈ Ssub, ‖∫ ω, mon j ω ∂P‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Ssub, μ2p := Finset.sum_le_sum fun j _ ↦ by
          simpa only [Fintype.card_fin] using norm_integral_array_monomial_le hξ_lp hY_id hcard2p
            (singleSlotIdx α j) singleSlotConj
      _ = (#Ssub : ℝ) * μ2p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Npart * n ^ (p - s) : ℕ) : ℝ) * μ2p := by gcongr
      _ = (Npart : ℝ) * μ2p * (n : ℝ) ^ (p - s) := by push_cast; ring
  refine ⟨hint_bcp, fun hNC ↦ ?_, fun hnNC ↦ ?_⟩
  · have hlead_one (j : Fin p → Fin n) (hj : kerJ j = π.kreweras) : ∫ ω, mon j ω ∂P = 1 := by
      refine integral_array_monomial_eq_one_of_conj_pairs hξ_var hY_indep hY_id
        (singleSlotIdx α j) singleSlotConj fun e ↦ ?_
      by_cases hemp : ({t ∈ Finset.univ | singleSlotIdx α j t = e} : Finset (Fin (2 * p))) = ∅
      · exact Or.inl hemp
      · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
        have ht₀e : singleSlotIdx α j t₀ = e := (mem_filter.1 ht₀).2
        obtain ⟨-, r, r', hfib⟩ :=
          exists_even_odd_edge_fiber_of_isNoncrossing_kreweras hp hNC hj t₀
        refine Or.inr ⟨⟨2 * r.val, by omega⟩, ⟨2 * r'.val + 1, by omega⟩, ?_, ?_, ?_⟩
        · simp [singleSlotConj]
        · simp only [singleSlotConj, decide_eq_false_iff_not]; omega
        · refine Eq.trans ?_ hfib
          ext t; simp only [mem_filter, mem_univ, true_and, ← ht₀e]
          exact singleSlotIdx_eq_iff_walkEdge α j t t₀
    have hsum_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p → Fin n))
      (fun j ↦ π.IsNoncrossing ∧ kerJ j = π.kreweras) (fun j ↦ ∫ ω, mon j ω ∂P)
    have hlead_sum :
        (∑ j : Fin p → Fin n with π.IsNoncrossing ∧ kerJ j = π.kreweras, ∫ ω, mon j ω ∂P) =
          (n.descFactorial (p + 1 - s) : ℂ) := by
      have hfilt : (Finset.univ.filter fun j : Fin p → Fin n ↦
            π.IsNoncrossing ∧ kerJ j = π.kreweras) =
          Finset.univ.filter (fun j : Fin p → Fin n ↦ kerJ j = π.kreweras) := by ext j; simp [hNC]
      rw [hfilt, Finset.sum_congr rfl fun j hj ↦ hlead_one j (mem_filter.1 hj).2]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hKcard := hNC.card_parts_add_card_parts_kreweras hne_p
      rw [card_univ, Fintype.card_fin] at hKcard
      rw [card_functions_with_ker_eq_descFactorial π.kreweras,
        show #π.kreweras.parts = p + 1 - s by omega]
    rw [hint_eq, ← hsum_split, hlead_sum]
    let t := p + 1 - s
    have hdesc_le : n.descFactorial t ≤ n ^ t := Nat.descFactorial_le_pow n t
    have hdesc_diff : n ^ t - n.descFactorial t ≤ p ^ 2 * n ^ (p - s) := by
      have h1 := pow_le_descFactorial_add_sq_mul_pow n t (by omega)
      rw [show t - 1 = p - s by omega] at h1
      have h2 : t ^ 2 * n ^ (p - s) ≤ p ^ 2 * n ^ (p - s) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      omega
    have hnorm_lead :
        ‖(n.descFactorial t : ℂ) - (n : ℂ) ^ t‖ ≤ (p ^ 2 : ℝ) * (n : ℝ) ^ (p - s) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hdesc_le))]
      have hnat : (n : ℝ) ^ t - (n.descFactorial t : ℝ) =
          ((n ^ t - n.descFactorial t : ℕ) : ℝ) := by rw [Nat.cast_sub hdesc_le, Nat.cast_pow]
      rw [hnat]; exact_mod_cast hdesc_diff
    calc
      ‖((n.descFactorial t : ℂ) +
          ∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
            ∫ ω, mon j ω ∂P) - (n : ℂ) ^ t‖
        = ‖((n.descFactorial t : ℂ) - (n : ℂ) ^ t) +
            ∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
              ∫ ω, mon j ω ∂P‖ := by congr 1; ring
      _ ≤ ‖(n.descFactorial t : ℂ) - (n : ℂ) ^ t‖ +
            ‖∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
              ∫ ω, mon j ω ∂P‖ := norm_add_le _ _
      _ ≤ (p ^ 2 : ℝ) * (n : ℝ) ^ (p - s) + (Npart : ℝ) * μ2p * (n : ℝ) ^ (p - s) :=
          add_le_add hnorm_lead hsub_bound
      _ = ((Npart : ℝ) * μ2p + (p ^ 2 : ℝ)) * (n : ℝ) ^ (p - s) := by ring
  · have hall : (Finset.univ.filter fun j : Fin p → Fin n ↦
        ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras)) = Finset.univ := by ext j; simp [hnNC]
    rw [hint_eq, ← hall]
    have hp2_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ 2 := sq_nonneg _
    calc
      ‖∑ j : Fin p → Fin n with ¬ (π.IsNoncrossing ∧ kerJ j = π.kreweras),
          ∫ ω, mon j ω ∂P‖
        ≤ (Npart : ℝ) * μ2p * (n : ℝ) ^ (p - s) := hsub_bound
      _ ≤ ((Npart : ℝ) * μ2p + (p ^ 2 : ℝ)) * (n : ℝ) ^ (p - s) := by gcongr; linarith

/-! #### Concatenated closed walk of length `4 * p` for intersecting sample-index tuples -/

private def pairWalkVertex {p m n : ℕ} (α β : Fin p → Fin m) (j : Fin (2 * p) → Fin n)
    (t : Fin (4 * p)) : Fin m ⊕ Fin n :=
  if hlt : t.val < 2 * p then
    if t.val % 2 = 0 then Sum.inl (α ⟨t.val / 2, by omega⟩)
    else Sum.inr (j ⟨t.val / 2, by omega⟩)
  else
    if t.val % 2 = 0 then Sum.inl (β ⟨(t.val - 2 * p) / 2, by have := t.isLt; omega⟩)
    else Sum.inr (j ⟨p + (t.val - 2 * p) / 2, by have := t.isLt; omega⟩)

private def pairSlotIdx {p m n : ℕ} (α β : Fin p → Fin m) (j : Fin (2 * p) → Fin n)
    (t : Fin (4 * p)) : Fin m × Fin n :=
  if hlt : t.val < 2 * p then
    let r : Fin p := ⟨t.val / 2, by omega⟩
    if t.val % 2 = 0 then (α r, j ⟨r.val, by omega⟩)
    else (α (finRotate p r), j ⟨r.val, by omega⟩)
  else
    let r : Fin p := ⟨(t.val - 2 * p) / 2, by have := t.isLt; omega⟩
    if t.val % 2 = 0 then (β r, j ⟨p + r.val, by omega⟩)
    else (β (finRotate p r), j ⟨p + r.val, by omega⟩)

private def pairSlotConj {p : ℕ} (t : Fin (4 * p)) : Bool :=
  if t.val < 2 * p then decide (t.val % 2 = 0) else decide (t.val % 2 = 1)

private theorem sym2_pairWalkVertex_eq {p m n : ℕ} (hp : 1 ≤ p)
    {α β : Fin p → Fin m} (h0 : α ⟨0, hp⟩ = β ⟨0, hp⟩) (j : Fin (2 * p) → Fin n)
    (t : Fin (4 * p)) :
    s(pairWalkVertex α β j t, pairWalkVertex α β j (finRotate (4 * p) t)) =
      s(Sum.inl (pairSlotIdx α β j t).1, Sum.inr (pairSlotIdx α β j t).2) := by
  let t' := finRotate (4 * p) t
  have ht'_val : t'.val = if t.val + 1 = 4 * p then 0 else t.val + 1 := val_finRotate t
  have ht_lt := t.isLt
  change s(pairWalkVertex α β j t, pairWalkVertex α β j t') = _
  by_cases hlt : t.val < 2 * p
  · by_cases hev : t.val % 2 = 0
    · have ht'_eq : t'.val = t.val + 1 := by rw [ht'_val]; split_ifs <;> omega
      have hlt' : t'.val < 2 * p := by omega
      have hodd' : ¬ t'.val % 2 = 0 := by omega
      have hdiv : (⟨t'.val / 2, by omega⟩ : Fin (2 * p)) = ⟨t.val / 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [pairWalkVertex, pairSlotIdx, hlt, hev, hlt', hodd', ↓reduceDIte, ↓reduceIte, hdiv]
    · let r : Fin p := ⟨t.val / 2, by omega⟩
      have hr_rot := val_finRotate r
      rw [Sym2.eq_swap]
      by_cases hlast : r.val + 1 = p
      · have ht'_eq : t'.val = 2 * p := by
          rw [ht'_val]; dsimp only [r] at hlast; split_ifs <;> omega
        have hnlt' : ¬ t'.val < 2 * p := by omega
        have hev' : t'.val % 2 = 0 := by omega
        have hdiv' : (⟨(t'.val - 2 * p) / 2, by have := t'.isLt; omega⟩ : Fin p) = ⟨0, hp⟩ :=
          Fin.ext (by dsimp only; omega)
        have hrot_r : finRotate p r = ⟨0, hp⟩ :=
          Fin.ext (by rw [hr_rot]; simp only [hlast, ↓reduceIte])
        simp only [pairWalkVertex, pairSlotIdx, hnlt', hev', hlt, hev, ↓reduceDIte, ↓reduceIte,
          hdiv']
        change s(Sum.inl (β ⟨0, hp⟩), _) = s(Sum.inl (α (finRotate p r)), _)
        rw [hrot_r, h0]
      · have ht'_eq : t'.val = t.val + 1 := by
          rw [ht'_val]; dsimp only [r] at hlast; split_ifs <;> omega
        have hlt' : t'.val < 2 * p := by dsimp only [r] at hlast; omega
        have hev' : t'.val % 2 = 0 := by omega
        have hrot_r : finRotate p r = ⟨t'.val / 2, by omega⟩ :=
          Fin.ext (by rw [hr_rot]; simp only [hlast, ↓reduceIte]; dsimp only [r]; omega)
        simp only [pairWalkVertex, pairSlotIdx, hlt', hev', hlt, hev, ↓reduceDIte, ↓reduceIte]
        change s(Sum.inl (α ⟨t'.val / 2, _⟩), _) = s(Sum.inl (α (finRotate p r)), _)
        rw [hrot_r]
  · by_cases hev : t.val % 2 = 0
    · have ht'_eq : t'.val = t.val + 1 := by rw [ht'_val]; split_ifs <;> omega
      have hnlt' : ¬ t'.val < 2 * p := by omega
      have hodd' : ¬ t'.val % 2 = 0 := by omega
      have hdiv : (⟨p + (t'.val - 2 * p) / 2, by have := t'.isLt; omega⟩ : Fin (2 * p)) =
          ⟨p + (t.val - 2 * p) / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [pairWalkVertex, pairSlotIdx, hlt, hev, hnlt', hodd', ↓reduceDIte, ↓reduceIte, hdiv]
    · let r : Fin p := ⟨(t.val - 2 * p) / 2, by omega⟩
      have hr_rot := val_finRotate r
      rw [Sym2.eq_swap]
      by_cases hlast : r.val + 1 = p
      · have ht'_eq : t'.val = 0 := by rw [ht'_val]; dsimp only [r] at hlast; split_ifs <;> omega
        have hlt' : t'.val < 2 * p := by omega
        have hev' : t'.val % 2 = 0 := by omega
        have hdiv' : (⟨t'.val / 2, by omega⟩ : Fin p) = ⟨0, hp⟩ := Fin.ext (by dsimp only; omega)
        have hrot_r : finRotate p r = ⟨0, hp⟩ :=
          Fin.ext (by rw [hr_rot]; simp only [hlast, ↓reduceIte])
        simp only [pairWalkVertex, pairSlotIdx, hlt', hev', hlt, hev, ↓reduceDIte, ↓reduceIte,
          hdiv']
        change s(Sum.inl (α ⟨0, hp⟩), _) = s(Sum.inl (β (finRotate p r)), _)
        rw [hrot_r, h0]
      · have ht'_eq : t'.val = t.val + 1 := by
          rw [ht'_val]; dsimp only [r] at hlast; split_ifs <;> omega
        have hnlt' : ¬ t'.val < 2 * p := by omega
        have hev' : t'.val % 2 = 0 := by omega
        have hrot_r : finRotate p r = ⟨(t'.val - 2 * p) / 2, by have := t'.isLt; omega⟩ :=
          Fin.ext (by rw [hr_rot]; simp only [hlast, ↓reduceIte]; dsimp only [r]; omega)
        simp only [pairWalkVertex, pairSlotIdx, hnlt', hev', hlt, hev, ↓reduceDIte, ↓reduceIte]
        change s(Sum.inl (β ⟨(t'.val - 2 * p) / 2, _⟩), _) = s(Sum.inl (β (finRotate p r)), _)
        rw [hrot_r]

private theorem card_image_pairWalkVertex {p m n : ℕ} (α β : Fin p → Fin m)
    (j : Fin (2 * p) → Fin n) :
    #(Finset.univ.image (pairWalkVertex α β j)) =
      #(Finset.univ.image α ∪ Finset.univ.image β) + #(Finset.univ.image j) := by
  have himg : Finset.univ.image (pairWalkVertex α β j) =
      (Finset.univ.image α ∪ Finset.univ.image β).disjSum (Finset.univ.image j) := by
    ext x; cases x with
    | inl a =>
      simp only [mem_image, mem_univ, true_and, inl_mem_disjSum, mem_union]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
      · by_cases hlt : t.val < 2 * p <;> by_cases hev : t.val % 2 = 0 <;>
          simp only [pairWalkVertex, hlt, hev, ↓reduceDIte, ↓reduceIte, Sum.inl.injEq,
            reduceCtorEq] at ht
        · exact Or.inl ⟨_, ht⟩
        · exact Or.inr ⟨_, ht⟩
      · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
        · have hlt : 2 * r.val < 2 * p := by omega
          have hev : 2 * r.val % 2 = 0 := by omega
          exact ⟨⟨2 * r.val, by omega⟩, by simp [pairWalkVertex, hlt, hev]⟩
        · have hnlt : ¬ 2 * p + 2 * r.val < 2 * p := by omega
          have hev : (2 * p + 2 * r.val) % 2 = 0 := by omega
          exact ⟨⟨2 * p + 2 * r.val, by omega⟩, by simp [pairWalkVertex, hnlt, hev]⟩
    | inr b =>
      simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨s, hs_eq⟩ ↦ ?_⟩
      · by_cases hlt : t.val < 2 * p <;> by_cases hev : t.val % 2 = 0 <;>
          simp only [pairWalkVertex, hlt, hev, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq,
            reduceCtorEq] at ht
        · exact ⟨_, ht⟩
        · exact ⟨_, ht⟩
      · subst hs_eq
        by_cases hs : s.val < p
        · have hlt : 2 * s.val + 1 < 2 * p := by omega
          have hdiv : (⟨(2 * s.val + 1) / 2, by omega⟩ : Fin (2 * p)) = s :=
            Fin.ext (by dsimp only; omega)
          exact ⟨⟨2 * s.val + 1, by omega⟩, by simp [pairWalkVertex, hlt, hdiv]⟩
        · have hnlt : ¬ 2 * p + 2 * (s.val - p) + 1 < 2 * p := by omega
          have hodd : ¬ (2 * p + 2 * (s.val - p) + 1) % 2 = 0 := by omega
          have hdiv : (⟨p + (2 * p + 2 * (s.val - p) + 1 - 2 * p) / 2, by omega⟩ :
              Fin (2 * p)) = s := Fin.ext (by dsimp only; omega)
          exact ⟨⟨2 * p + 2 * (s.val - p) + 1, by omega⟩,
            by simp only [pairWalkVertex, hnlt, hodd, ↓reduceDIte, ↓reduceIte, hdiv]⟩
  rw [himg, card_disjSum]

private theorem bipartiteCycleProd_mul_star_eq_sum_monomial {p m n : ℕ}
    (y : Fin m → Fin n → ℂ) (α β : Fin p → Fin m) :
    bipartiteCycleProd y α * star (bipartiteCycleProd y β) =
      ∑ j : Fin (2 * p) → Fin n,
        ∏ t : Fin (4 * p), orientConj (pairSlotConj t)
          (y (pairSlotIdx α β j t).1 (pairSlotIdx α β j t).2) := by
  rw [bipartiteCycleProd_eq_sum_prod, bipartiteCycleProd_eq_sum_prod, star_sum,
    Fintype.sum_mul_sum]
  let eJ : ((Fin p → Fin n) × (Fin p → Fin n)) ≃ (Fin (2 * p) → Fin n) :=
    { toFun := fun jj s ↦ if h : s.val < p then jj.1 ⟨s.val, h⟩ else jj.2 ⟨s.val - p, by omega⟩
      invFun := fun j ↦ (fun r ↦ j ⟨r.val, by omega⟩, fun r ↦ j ⟨p + r.val, by omega⟩)
      left_inv := fun ⟨j₁, j₂⟩ ↦ Prod.ext (funext fun r ↦ by simp [r.isLt])
        (funext fun r ↦ by
          have hnlt : ¬ p + r.val < p := by omega
          simp only [hnlt, ↓reduceDIte]; congr 1; ext; dsimp only; omega)
      right_inv := fun j ↦ funext fun s ↦ by
        dsimp only; split_ifs with h
        · congr 1
        · congr 1; ext; dsimp only; omega }
  rw [← Equiv.sum_comp eJ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  let eT : (Bool × Fin p × Bool) ≃ Fin (4 * p) :=
    { toFun := fun x ↦ ⟨(if x.1 then 2 * p else 0) + 2 * x.2.1.val + x.2.2.toNat, by
        have := x.2.1.isLt; cases x.1 <;> cases x.2.2 <;> simp <;> omega⟩
      invFun := fun t ↦
        if h : t.val < 2 * p then (false, ⟨t.val / 2, by omega⟩, decide (t.val % 2 = 1))
        else (true, ⟨(t.val - 2 * p) / 2, by have := t.isLt; omega⟩, decide (t.val % 2 = 1))
      left_inv := fun ⟨b₁, r, b₂⟩ ↦ by
        have := r.isLt
        cases b₁ <;> cases b₂ <;>
          simp only [Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_add, add_zero,
            ↓reduceIte] <;>
          split_ifs <;> try omega
        all_goals refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega))
          (by simp only [decide_eq_false_iff_not, decide_eq_true_eq]; omega))
      right_inv := fun t ↦ Fin.ext (by
        have := t.isLt; dsimp only
        by_cases hlt : t.val < 2 * p <;> by_cases hodd : t.val % 2 = 1 <;>
          simp [hlt, hodd] <;> omega) }
  conv_rhs => rw [← Equiv.prod_comp eT, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  congr 1
  · conv_rhs => rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    conv_rhs => rw [Fintype.prod_bool, mul_comm]
    have hlt_f : (eT (false, r, false)).val < 2 * p := by dsimp [eT]; omega
    have hev_f : (eT (false, r, false)).val % 2 = 0 := by dsimp [eT]; omega
    have hdiv_f : (eT (false, r, false)).val / 2 = r.val := by dsimp [eT]; omega
    have hlt_t : (eT (false, r, true)).val < 2 * p := by dsimp [eT]; omega
    have hodd_t : (eT (false, r, true)).val % 2 ≠ 0 := by dsimp [eT]; omega
    have hdiv_t : (eT (false, r, true)).val / 2 = r.val := by dsimp [eT]; omega
    simp [pairSlotConj, pairSlotIdx, orientConj, eJ, r.isLt, hlt_f, hev_f, hdiv_f,
      hlt_t, hodd_t, hdiv_t]
  · rw [star_prod]
    conv_rhs => rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [star_mul', star_star]
    conv_rhs => rw [Fintype.prod_bool, mul_comm]
    have hnlt_f : ¬ (eT (true, r, false)).val < 2 * p := by dsimp [eT]; omega
    have hev_f : (eT (true, r, false)).val % 2 = 0 := by dsimp [eT]; omega
    have hdiv_f : ((eT (true, r, false)).val - 2 * p) / 2 = r.val := by dsimp [eT]; omega
    have hnlt_t : ¬ (eT (true, r, true)).val < 2 * p := by dsimp [eT]; omega
    have hodd_t1 : (eT (true, r, true)).val % 2 = 1 := by dsimp [eT]; omega
    have hdiv_t : ((eT (true, r, true)).val - 2 * p) / 2 = r.val := by dsimp [eT]; omega
    have hnlt_p : ¬ p + r.val < p := by omega
    simp [pairSlotConj, pairSlotIdx, orientConj, eJ, hnlt_f, hev_f, hdiv_f,
      hnlt_t, hodd_t1, hdiv_t, hnlt_p]

/-- Intersecting-pair joint moment bound for centered independent identically distributed complex
entries with finite moments of all orders: whenever `α β : Fin p → Fin m` share at least one
sample index and cover `u` distinct sample indices in total, the product
`bipartiteCycleProd Y α * star (bipartiteCycleProd Y β)` is integrable and its expectation has
norm bounded by `C₂ * n ^ (2 * p + 1 - u)`. -/
theorem exists_bipartiteCycleProd_mul_star_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ₁ : Ω → ℂ)
    (hξ_lp : ∀ q : ℕ, 1 ≤ q → MemLp ξ₁ (q : ℝ≥0∞) P)
    (hξ_mean : ∫ ω, ξ₁ ω ∂P = 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (m n : ℕ), 1 ≤ n →
      ∀ (Y : Fin m → Fin n → Ω → ℂ),
        iIndepFun (fun idx : Fin m × Fin n ↦ Y idx.1 idx.2) P →
        (∀ a j, IdentDistrib (Y a j) ξ₁ P P) →
        ∀ (α β : Fin p → Fin m),
          (Finset.univ.image α ∩ Finset.univ.image β).Nonempty →
          let u := #(Finset.univ.image α ∪ Finset.univ.image β)
          Integrable (fun ω ↦
              bipartiteCycleProd (fun a j ↦ Y a j ω) α *
                star (bipartiteCycleProd (fun a j ↦ Y a j ω) β)) P ∧
            ‖∫ ω, bipartiteCycleProd (fun a j ↦ Y a j ω) α *
                star (bipartiteCycleProd (fun a j ↦ Y a j ω) β) ∂P‖ ≤
              C₂ * (n : ℝ) ^ (2 * p + 1 - u) := by
  let Npart2 : ℕ := Fintype.card (Finpartition (Finset.univ : Finset (Fin (2 * p))))
  let μ4p : ℝ := ∫ ω, ‖ξ₁ ω‖ ^ (4 * p) ∂P
  have hμ4p_nonneg : 0 ≤ μ4p := integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) _
  refine ⟨(Npart2 : ℝ) * μ4p, by positivity, ?_⟩
  intro m n hn Y hY_indep hY_id α β hinter u
  obtain ⟨a₀, ha₀⟩ := hinter
  obtain ⟨r₁, -, hr₁⟩ := mem_image.1 (mem_inter.1 ha₀).1
  obtain ⟨r₂, -, hr₂⟩ := mem_image.1 (mem_inter.1 ha₀).2
  have hpow_zero (d : ℕ) (hd : d < p) : (((finRotate p) ^ d) ⟨0, hp⟩) = ⟨d, hd⟩ := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      apply Fin.ext; dsimp only; rw [val_finRotate]; dsimp only; split_ifs <;> omega
  let α' : Fin p → Fin m := α ∘ ⇑((finRotate p) ^ r₁.val)
  let β' : Fin p → Fin m := β ∘ ⇑((finRotate p) ^ r₂.val)
  have h0_eq : α' ⟨0, hp⟩ = β' ⟨0, hp⟩ := by
    simp only [α', β', Function.comp_apply, hpow_zero r₁.val r₁.isLt, hpow_zero r₂.val r₂.isLt,
      Fin.eta, hr₁, hr₂]
  have himg_perm (γ : Fin p → Fin m) (e : Equiv.Perm (Fin p)) :
      Finset.univ.image (γ ∘ ⇑e) = Finset.univ.image γ := by
    ext x; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨e.symm r, by simpa using hr⟩⟩
  have hu' : #(Finset.univ.image α' ∪ Finset.univ.image β') = u := by simp [u, α', β', himg_perm]
  have hrot_eq (ω : Ω) :
      bipartiteCycleProd (fun a j ↦ Y a j ω) α *
          star (bipartiteCycleProd (fun a j ↦ Y a j ω) β) =
        bipartiteCycleProd (fun a j ↦ Y a j ω) α' *
          star (bipartiteCycleProd (fun a j ↦ Y a j ω) β') := by
    simp [α', β', bipartiteCycleProd_comp_finRotate_pow]
  have hcard4p : 1 ≤ Fintype.card (Fin (4 * p)) := by simp; omega
  let mon (j : Fin (2 * p) → Fin n) (ω : Ω) : ℂ :=
    ∏ t : Fin (4 * p), orientConj (pairSlotConj t)
      (Y (pairSlotIdx α' β' j t).1 (pairSlotIdx α' β' j t).2 ω)
  have hexpand (ω : Ω) :
      bipartiteCycleProd (fun a j ↦ Y a j ω) α *
          star (bipartiteCycleProd (fun a j ↦ Y a j ω) β) =
        ∑ j : Fin (2 * p) → Fin n, mon j ω := by
    rw [hrot_eq, bipartiteCycleProd_mul_star_eq_sum_monomial]
  have hint_mon (j : Fin (2 * p) → Fin n) : Integrable (mon j) P :=
    integrable_array_monomial hξ_lp hY_id hcard4p (pairSlotIdx α' β' j) pairSlotConj
  have hint_prod :
      Integrable (fun ω ↦
        bipartiteCycleProd (fun a j ↦ Y a j ω) α *
          star (bipartiteCycleProd (fun a j ↦ Y a j ω) β)) P := by
    simp_rw [hexpand]; exact integrable_finsetSum _ fun j _ ↦ hint_mon j
  refine ⟨hint_prod, ?_⟩
  have hint_eq :
      ∫ ω, bipartiteCycleProd (fun a j ↦ Y a j ω) α *
          star (bipartiteCycleProd (fun a j ↦ Y a j ω) β) ∂P =
        ∑ j : Fin (2 * p) → Fin n, ∫ ω, mon j ω ∂P := by
    simp_rw [hexpand]; exact integral_finsetSum _ fun j _ ↦ hint_mon j
  have hvanish_or_le (j : Fin (2 * p) → Fin n) :
      ∫ ω, mon j ω ∂P = 0 ∨ #(Finset.univ.image j) ≤ 2 * p + 1 - u := by
    by_cases hno : ∀ t : Fin (4 * p), ∃ t' ≠ t, pairSlotIdx α' β' j t' = pairSlotIdx α' β' j t
    · right
      have hno_walk : ∀ t : Fin (4 * p), ∃ t' ≠ t,
          s(pairWalkVertex α' β' j t', pairWalkVertex α' β' j (finRotate (4 * p) t')) =
          s(pairWalkVertex α' β' j t, pairWalkVertex α' β' j (finRotate (4 * p) t)) := fun t ↦ by
        obtain ⟨t', hne, heq⟩ := hno t
        refine ⟨t', hne, ?_⟩
        rw [sym2_pairWalkVertex_eq hp h0_eq j t', sym2_pairWalkVertex_eq hp h0_eq j t, heq]
      have hle := TauCeti.card_image_le_div_two_add_one_of_no_singleton_edge
        (pairWalkVertex α' β' j) hno_walk
      rw [card_image_pairWalkVertex, hu'] at hle; omega
    · left; push Not at hno; obtain ⟨t₀, ht₀⟩ := hno
      exact integral_array_monomial_eq_zero_of_singleton hξ_mean hY_indep hY_id
        (pairSlotIdx α' β' j) pairSlotConj fun t ht ↦ by_contra fun hne ↦ ht₀ t hne ht
  let S : Finset (Fin (2 * p) → Fin n) := Finset.univ.filter fun j ↦
    #(Finset.univ.image j) ≤ 2 * p + 1 - u
  have hfilt :
      (∑ j : Fin (2 * p) → Fin n, ∫ ω, mon j ω ∂P) = ∑ j ∈ S, ∫ ω, mon j ω ∂P :=
    (Finset.sum_filter_of_ne fun j _ hne0 ↦ (hvanish_or_le j).resolve_left hne0).symm
  rw [hint_eq, hfilt]
  have hcard_S : #S ≤ Npart2 * n ^ (2 * p + 1 - u) := card_functions_image_le_bound hn
  calc
    ‖∑ j ∈ S, ∫ ω, mon j ω ∂P‖
      ≤ ∑ j ∈ S, ‖∫ ω, mon j ω ∂P‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, μ4p := Finset.sum_le_sum fun j _ ↦ by
        simpa only [Fintype.card_fin] using norm_integral_array_monomial_le hξ_lp hY_id hcard4p
          (pairSlotIdx α' β' j) pairSlotConj
    _ = (#S : ℝ) * μ4p := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Npart2 * n ^ (2 * p + 1 - u) : ℕ) : ℝ) * μ4p := by gcongr
    _ = (Npart2 : ℝ) * μ4p * (n : ℝ) ^ (2 * p + 1 - u) := by push_cast; ring

end PaperLib.ProbabilityTheory
