/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PFun

/-!
# Partial Endofunction Iteration, Orbit Order, and Divergence Time

This module develops $n$-fold iteration `PFun.iterate` for partial endofunctions `f : α →. α`,
together with the extended-natural orbit order `PFun.order`, the extended-natural divergence time
`PFun.divergence`, compatibility with lifted total maps, iterate divergence bounds, orbit
injectivity below finite divergence, and concrete benchmark examples, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PFun.iterate`: $n$-fold iteration of a partial endofunction `f : α →. α`.
* `PFun.order`: least positive $k$ with $a \in f^{[k]}(a)$ in `ℕ∞` (or `⊤` if none exists).
* `PFun.divergence`: least positive $k$ at which $a$ leaves the domain of $f^{[k]}$ in `ℕ∞`
  (or `⊤` if all iterates are defined at $a$).

## Main results

* `PFun.iterate_zero`, `PFun.iterate_zero_apply`, `PFun.iterate_succ`, `PFun.iterate_succ'`,
  `PFun.iterate_one`, `PFun.iterate_add`, `PFun.iterate_add_apply`, `PFun.iterate_mul`,
  `PFun.iterate_coe`, `PFun.mem_iterate_succ_iff`, `PFun.mem_iterate_succ_iff'`,
  `PFun.mem_dom_iterate_of_le`, `PFun.iterate_eq_self_of_mem`, `PFun.mem_iterate_of_mem`,
  `PFun.iterate_add_apply_eq_of_mem`, `PFun.mem_iterate_mul_of_mem`: iteration calculus, domain
  monotonicity, and fixed/periodic stabilization for partial endofunctions.
* `PFun.order_def`, `PFun.one_le_order`, `PFun.order_pos`, `PFun.order_eq_top_iff`,
  `PFun.order_lt_top_iff`, `PFun.order_le_of_mem_iterate`, `PFun.order_eq_natCast_iff`,
  `PFun.mem_iterate_order`, `PFun.mem_iterate_of_order_eq`, `PFun.order_eq_one_iff`,
  `PFun.order_dvd_of_mem_iterate`, `PFun.mem_dom_iterate_of_order_lt_top`,
  `PFun.iterate_ne_of_lt_order`, `PFun.ne_of_mem_iterate_of_lt_order`,
  `PFun.iterate_zero_ne_of_lt_order`: characterizations, divisibility, domain totality, and
  distinctness along finite periodic orbits.
* `PFun.divergence_def`, `PFun.one_le_divergence`, `PFun.divergence_pos`,
  `PFun.divergence_eq_top_iff`, `PFun.divergence_lt_top_iff`, `PFun.divergence_le_of_notMem_dom`,
  `PFun.divergence_eq_natCast_iff`, `PFun.mem_dom_iterate_of_lt_divergence`,
  `PFun.notMem_dom_iterate_of_divergence_eq`, `PFun.notMem_dom_iterate_divergence`,
  `PFun.iterate_ne_of_lt_divergence`, `PFun.ne_of_mem_iterate_of_lt_divergence`,
  `PFun.order_eq_top_of_divergence_lt_top`, `PFun.divergence_eq_top_of_order_lt_top`,
  `PFun.divergence_coe`, `PFun.divergence_iterate_lt_top`,
  `PFun.injective_iterate_get_lt_divergence`: divergence characterizations, mutual exclusion with
  finite orbit order, lifted-total-map divergence, iterate divergence, and trajectory injectivity.
* `PFun.order_fin_three_cycle`, `PFun.divergence_nat_pred`, `PFun.order_coe_succ_eq_top`:
  concrete periodic, finitely divergent, and aperiodic total examples.

## References

* M. M. Carneiro, "Formalizing Computability Theory via Partial Recursive Functions", *10th
  International Conference on Interactive Theorem Proving (ITP 2019)*, LIPIcs **141**, Schloss
  Dagstuhl, 2019, pp. 12:1–12:17, doi:10.4230/lipics.itp.2019.12, arXiv:1810.08380.
* H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN 978-0-12-238440-0,
  Zbl 0383.03034.
* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*, Studies in Logic and the Foundations of Mathematics **125**, Elsevier, 1989,
  ISBN 9780444872951, Zbl 0661.03029.

## Tags

partial function, iteration, orbit order, divergence time
-/

public section

namespace PFun

section Iterate

variable {α : Type*}

/-- The `n`-fold iterate of a partial endofunction `f : α →. α`. -/
@[expose] def iterate (f : α →. α) : ℕ → α →. α
  | 0 => PFun.id α
  | n + 1 => f.comp (f.iterate n)

/-- Zero iterations of a partial endofunction yield the partial identity `PFun.id α`. -/
@[simp, grind =]
theorem iterate_zero (f : α →. α) : f.iterate 0 = PFun.id α :=
  rfl

/-- Applying the zero-th iterate of `f` to `a` yields `Part.some a`. -/
@[simp]
theorem iterate_zero_apply (f : α →. α) (a : α) : f.iterate 0 a = Part.some a :=
  rfl

/-- Successor iterate by post-composing with `f`. -/
@[simp, grind =]
theorem iterate_succ (f : α →. α) (n : ℕ) : f.iterate (n + 1) = f.comp (f.iterate n) :=
  rfl

/-- Successor iterate by pre-composing with `f`. -/
theorem iterate_succ' (f : α →. α) (n : ℕ) : f.iterate (n + 1) = (f.iterate n).comp f := by
  induction n with
  | zero => simp [iterate_succ, iterate_zero]
  | succ n ih =>
    conv_lhs => rw [iterate_succ, ih]
    rw [← comp_assoc]
    rfl

/-- The first iterate of `f` equals `f`. -/
theorem iterate_one (f : α →. α) : f.iterate 1 = f :=
  PFun.comp_id f

/-- Addition of iteration counts corresponds to partial-function composition. -/
theorem iterate_add (f : α →. α) (m n : ℕ) :
    f.iterate (m + n) = (f.iterate m).comp (f.iterate n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterate_succ, iterate_succ, ih, comp_assoc]

/-- Pointwise evaluation of `f.iterate (m + n)` binds `f.iterate n a` into `f.iterate m`. -/
theorem iterate_add_apply (f : α →. α) (m n : ℕ) (a : α) :
    f.iterate (m + n) a = (f.iterate n a).bind (f.iterate m) := by
  rw [iterate_add, comp_apply]

/-- Multiplication of iteration counts corresponds to nested iteration. -/
theorem iterate_mul (f : α →. α) (m n : ℕ) : f.iterate (m * n) = (f.iterate m).iterate n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, add_comm, iterate_add, ih, iterate_succ]

/-- Iterating a total function lifted to `α →. α` agrees with lifting `f^[n]`. -/
@[simp]
theorem iterate_coe (f : α → α) (n : ℕ) :
    (f : α →. α).iterate n = ((f^[n] : α → α) : α →. α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ, ih, Function.iterate_succ', PFun.coe_comp]

/-- Membership characterization for `f.iterate (n + 1) a`. -/
theorem mem_iterate_succ_iff {f : α →. α} {n : ℕ} {a b : α} :
    b ∈ f.iterate (n + 1) a ↔ ∃ c ∈ f.iterate n a, b ∈ f c := by
  rw [iterate_succ, comp_apply]
  exact Part.mem_bind_iff

/-- Pre-composition membership characterization for `f.iterate (n + 1) a`. -/
theorem mem_iterate_succ_iff' {f : α →. α} {n : ℕ} {a b : α} :
    b ∈ f.iterate (n + 1) a ↔ ∃ c ∈ f a, b ∈ f.iterate n c := by
  rw [iterate_succ', comp_apply]
  exact Part.mem_bind_iff

/-- If `a` lies in the domain of `f.iterate n`, then it lies in the domain of `f.iterate m`
for every `m ≤ n`. -/
theorem mem_dom_iterate_of_le {f : α →. α} {a : α} {m n : ℕ} (hmn : m ≤ n)
    (hn : a ∈ (f.iterate n).Dom) : a ∈ (f.iterate m).Dom := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [iterate_add, dom_comp] at hn
  exact preimage_subset_dom _ _ hn

/-- If `a ∈ f a`, then every iterate `f.iterate n a` equals `Part.some a`. -/
theorem iterate_eq_self_of_mem {f : α →. α} {a : α} (ha : a ∈ f a) (n : ℕ) :
    f.iterate n a = Part.some a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ, comp_apply, ih]
    exact (Part.bind_some a f).trans (Part.eq_some_iff.mpr ha)

/-- If `a ∈ f a`, then `a ∈ f.iterate n a` for every `n : ℕ`. -/
theorem mem_iterate_of_mem {f : α →. α} {a : α} (ha : a ∈ f a) (n : ℕ) : a ∈ f.iterate n a := by
  rw [iterate_eq_self_of_mem ha n]
  exact Part.mem_some a

/-- If `a ∈ f.iterate k a`, then shifting the iteration count by `k` leaves `f.iterate n a`
unchanged. -/
theorem iterate_add_apply_eq_of_mem {f : α →. α} {a : α} {k : ℕ} (ha : a ∈ f.iterate k a)
    (n : ℕ) : f.iterate (n + k) a = f.iterate n a := by
  rw [iterate_add_apply]
  exact Part.bind_of_mem ha (f.iterate n)

/-- If `a ∈ f.iterate k a`, then `a ∈ f.iterate (k * n) a` for every `n : ℕ`. -/
theorem mem_iterate_mul_of_mem {f : α →. α} {a : α} {k : ℕ} (ha : a ∈ f.iterate k a) (n : ℕ) :
    a ∈ f.iterate (k * n) a := by
  rw [iterate_mul]
  exact mem_iterate_of_mem ha n

end Iterate

private lemma natCast_mem_of_sInf_eq {S : Set ℕ∞} {k : ℕ} (hk : sInf S = k) :
    (k : ℕ∞) ∈ S := by
  rw [← hk]
  refine csInf_mem ?_
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, sInf_empty] at hk
  exact ENat.top_ne_natCast k hk

section Order

variable {α : Type*}

/-- The orbit order of `a : α` under `f : α →. α`: the least positive natural number `k` such that
`a ∈ f.iterate k a`, or `⊤` if no such `k` exists. -/
@[expose] noncomputable def order (f : α →. α) (a : α) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, 0 < k ∧ (k : ℕ∞) = n ∧ a ∈ f.iterate k a}

/-- Unfolded definition of `PFun.order`. -/
theorem order_def (f : α →. α) (a : α) :
    f.order a = sInf {n : ℕ∞ | ∃ k : ℕ, 0 < k ∧ (k : ℕ∞) = n ∧ a ∈ f.iterate k a} :=
  rfl

/-- Every orbit order is at least `1`. -/
theorem one_le_order (f : α →. α) (a : α) : 1 ≤ f.order a := by
  rw [order_def]
  refine le_sInf fun n ⟨k, hk, hkn, _⟩ ↦ ?_
  rw [← hkn]
  exact ENat.natCast_le_natCast.mpr hk

/-- Every orbit order is strictly positive. -/
theorem order_pos (f : α →. α) (a : α) : 0 < f.order a :=
  lt_of_lt_of_le zero_lt_one (one_le_order f a)

/-- `f.order a = ⊤` if and only if `a ∉ f.iterate k a` for all positive `k`. -/
theorem order_eq_top_iff {f : α →. α} {a : α} :
    f.order a = ⊤ ↔ ∀ k : ℕ, 0 < k → a ∉ f.iterate k a := by
  rw [order_def, sInf_eq_top]
  constructor
  · intro h k hk ha
    exact ENat.natCast_ne_top k (h k ⟨k, hk, rfl, ha⟩)
  · rintro h n ⟨k, hk, rfl, ha⟩
    exact (h k hk ha).elim

/-- `f.order a < ⊤` if and only if `a ∈ f.iterate k a` for some positive `k`. -/
theorem order_lt_top_iff {f : α →. α} {a : α} :
    f.order a < ⊤ ↔ ∃ k : ℕ, 0 < k ∧ a ∈ f.iterate k a := by
  rw [lt_top_iff_ne_top, ne_eq, order_eq_top_iff]
  push Not
  rfl

/-- If `a ∈ f.iterate k a` for `0 < k`, then `f.order a ≤ k`. -/
theorem order_le_of_mem_iterate {f : α →. α} {a : α} {k : ℕ} (hk : 0 < k)
    (ha : a ∈ f.iterate k a) : f.order a ≤ k :=
  sInf_le ⟨k, hk, rfl, ha⟩

/-- Characterization of `f.order a = k` for a natural number `k`. -/
theorem order_eq_natCast_iff {f : α →. α} {a : α} {k : ℕ} :
    f.order a = k ↔ 0 < k ∧ a ∈ f.iterate k a ∧ ∀ j : ℕ, 0 < j → j < k → a ∉ f.iterate j a := by
  constructor
  · intro hk
    have hk_pos : 0 < k := by
      have hpos := order_pos f a
      rw [hk] at hpos
      exact ENat.natCast_lt_natCast.mp hpos
    obtain ⟨m, _, hmk, hm⟩ := natCast_mem_of_sInf_eq hk
    have hmk' : m = k := ENat.natCast_inj.mp hmk
    subst hmk'
    refine ⟨hk_pos, hm, fun j hj hjk ha_mem ↦ ?_⟩
    have hle : f.order a ≤ j := order_le_of_mem_iterate hj ha_mem
    rw [hk, ENat.natCast_le_natCast] at hle
    omega
  · rintro ⟨hk_pos, ha_mem, hmin⟩
    refine le_antisymm (order_le_of_mem_iterate hk_pos ha_mem) ?_
    rw [order_def]
    refine le_sInf fun n ⟨j, hj_pos, hjn, hj_mem⟩ ↦ ?_
    rw [← hjn, ENat.natCast_le_natCast]
    by_contra hlt
    exact hmin j hj_pos (lt_of_not_ge hlt) hj_mem

/-- If `f.order a < ⊤`, then `a ∈ f.iterate (f.order a).toNat a`. -/
theorem mem_iterate_order {f : α →. α} {a : α} (ha : f.order a < ⊤) :
    a ∈ f.iterate (f.order a).toNat a := by
  have hcast : ((f.order a).toNat : ℕ∞) = f.order a := ENat.natCast_toNat ha.ne_top
  exact (order_eq_natCast_iff.mp hcast.symm).2.1

/-- If `f.order a = k`, then `a ∈ f.iterate k a`. -/
theorem mem_iterate_of_order_eq {f : α →. α} {a : α} {k : ℕ} (ha : f.order a = k) :
    a ∈ f.iterate k a :=
  (order_eq_natCast_iff.mp ha).2.1

/-- `f.order a = 1` if and only if `a ∈ f a`. -/
@[simp]
theorem order_eq_one_iff {f : α →. α} {a : α} : f.order a = 1 ↔ a ∈ f a := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, order_eq_natCast_iff, iterate_one]
  refine ⟨fun h ↦ h.2.1, fun ha ↦ ⟨Nat.one_pos, ha, fun j hj0 hj1 ↦ by omega⟩⟩

/-- If `f.order a = k` (for `k : ℕ`) and `a ∈ f.iterate m a`, then `k ∣ m`. -/
theorem order_dvd_of_mem_iterate {f : α →. α} {a : α} {k m : ℕ} (hk : f.order a = k)
    (hm : a ∈ f.iterate m a) : k ∣ m := by
  obtain ⟨hk_pos, hak, hmin⟩ := order_eq_natCast_iff.mp hk
  have hrem_mem : a ∈ f.iterate (m % k) a := by
    have hmul : a ∈ f.iterate (k * (m / k)) a := mem_iterate_mul_of_mem hak (m / k)
    have hdiv : m % k + k * (m / k) = m := by
      rw [add_comm, Nat.div_add_mod]
    rwa [← hdiv, iterate_add_apply_eq_of_mem hmul] at hm
  by_contra hdvd
  have hrem_pos : 0 < m % k := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  exact hmin (m % k) hrem_pos (Nat.mod_lt m hk_pos) hrem_mem

/-- If `f.order a < ⊤`, then `a ∈ (f.iterate m).Dom` for every `m : ℕ`. -/
theorem mem_dom_iterate_of_order_lt_top {f : α →. α} {a : α} (ha : f.order a < ⊤) (m : ℕ) :
    a ∈ (f.iterate m).Dom := by
  have hcast : ((f.order a).toNat : ℕ∞) = f.order a := ENat.natCast_toNat ha.ne_top
  obtain ⟨hd_pos, had, _⟩ := order_eq_natCast_iff.mp hcast.symm
  have hm_le : m ≤ (f.order a).toNat * (m + 1) := by
    calc
      m ≤ m + 1 := Nat.le_succ m
      _ = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ (f.order a).toNat * (m + 1) := Nat.mul_le_mul_right _ hd_pos
  have hdom : a ∈ (f.iterate ((f.order a).toNat * (m + 1))).Dom :=
    (mem_dom _ _).mpr ⟨a, mem_iterate_mul_of_mem had (m + 1)⟩
  exact mem_dom_iterate_of_le hm_le hdom

/-- When `f.order a < ⊤`, the partial iterates `f.iterate i a` and `f.iterate j a` are distinct
for all `i < j` strictly below `f.order a`. -/
theorem iterate_ne_of_lt_order {f : α →. α} {a : α} (ha : f.order a < ⊤) {i j : ℕ}
    (hij : i < j) (hj : (j : ℕ∞) < f.order a) : f.iterate i a ≠ f.iterate j a := by
  intro heq
  have hcast : ((f.order a).toNat : ℕ∞) = f.order a := ENat.natCast_toNat ha.ne_top
  obtain ⟨_, had, hmin⟩ := order_eq_natCast_iff.mp hcast.symm
  have hj_lt : j < (f.order a).toNat := by
    rw [← hcast, ENat.natCast_lt_natCast] at hj
    exact hj
  have hmem : a ∈ f.iterate ((f.order a).toNat - j + i) a := by
    rw [iterate_add_apply, heq, ← iterate_add_apply, Nat.sub_add_cancel hj_lt.le]
    exact had
  exact hmin ((f.order a).toNat - j + i) (by omega) (by omega) hmem

/-- Value-level distinctness along a finite periodic orbit below `f.order a`. -/
theorem ne_of_mem_iterate_of_lt_order {f : α →. α} {a : α} (ha : f.order a < ⊤) {i j : ℕ}
    (hij : i < j) (hj : (j : ℕ∞) < f.order a) {x y : α}
    (hx : x ∈ f.iterate i a) (hy : y ∈ f.iterate j a) : x ≠ y := by
  rintro rfl
  exact iterate_ne_of_lt_order ha hij hj (Part.mem_right_unique hx hy)

/-- Starting from `0`, `f.iterate 0 a` is distinct from `f.iterate j a` for every positive `j`
strictly below `f.order a`, even when `f.order a = ⊤`. -/
theorem iterate_zero_ne_of_lt_order {f : α →. α} {a : α} {j : ℕ} (hj : 0 < j)
    (hord : (j : ℕ∞) < f.order a) : f.iterate 0 a ≠ f.iterate j a := by
  intro heq
  have hmem : a ∈ f.iterate j a := by
    rw [← heq]
    exact Part.mem_some a
  exact not_lt_of_ge (order_le_of_mem_iterate hj hmem) hord

end Order

section Divergence

variable {α : Type*}

/-- The divergence time of `a : α` under `f : α →. α`: the least positive natural number `k` such
that `a ∉ (f.iterate k).Dom`, or `⊤` if every iterate is defined at `a`. -/
@[expose] noncomputable def divergence (f : α →. α) (a : α) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, 0 < k ∧ (k : ℕ∞) = n ∧ a ∉ (f.iterate k).Dom}

/-- Unfolded definition of `PFun.divergence`. -/
theorem divergence_def (f : α →. α) (a : α) :
    f.divergence a = sInf {n : ℕ∞ | ∃ k : ℕ, 0 < k ∧ (k : ℕ∞) = n ∧ a ∉ (f.iterate k).Dom} :=
  rfl

/-- Every divergence time is at least `1`. -/
theorem one_le_divergence (f : α →. α) (a : α) : 1 ≤ f.divergence a := by
  rw [divergence_def]
  refine le_sInf fun n ⟨k, hk, hkn, _⟩ ↦ ?_
  rw [← hkn]
  exact ENat.natCast_le_natCast.mpr hk

/-- Every divergence time is strictly positive. -/
theorem divergence_pos (f : α →. α) (a : α) : 0 < f.divergence a :=
  lt_of_lt_of_le zero_lt_one (one_le_divergence f a)

/-- `f.divergence a = ⊤` if and only if `a ∈ (f.iterate k).Dom` for all `k : ℕ`. -/
theorem divergence_eq_top_iff {f : α →. α} {a : α} :
    f.divergence a = ⊤ ↔ ∀ k : ℕ, a ∈ (f.iterate k).Dom := by
  rw [divergence_def, sInf_eq_top]
  constructor
  · intro h k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Part.some_dom a
    · by_contra hnot
      exact ENat.natCast_ne_top k (h k ⟨k, hk, rfl, hnot⟩)
  · rintro h n ⟨k, _, rfl, hnot⟩
    exact (hnot (h k)).elim

/-- `f.divergence a < ⊤` if and only if `a ∉ (f.iterate k).Dom` for some positive `k`. -/
theorem divergence_lt_top_iff {f : α →. α} {a : α} :
    f.divergence a < ⊤ ↔ ∃ k : ℕ, 0 < k ∧ a ∉ (f.iterate k).Dom := by
  rw [lt_top_iff_ne_top, ne_eq, divergence_eq_top_iff]
  push Not
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Nat.pos_of_ne_zero fun h0 ↦ ?_, hk⟩
    subst h0
    exact hk (Part.some_dom a)
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- If `a ∉ (f.iterate k).Dom` for `0 < k`, then `f.divergence a ≤ k`. -/
theorem divergence_le_of_notMem_dom {f : α →. α} {a : α} {k : ℕ} (hk : 0 < k)
    (ha : a ∉ (f.iterate k).Dom) : f.divergence a ≤ k :=
  sInf_le ⟨k, hk, rfl, ha⟩

/-- Characterization of `f.divergence a = k` for a natural number `k`. -/
theorem divergence_eq_natCast_iff {f : α →. α} {a : α} {k : ℕ} :
    f.divergence a = k ↔
      0 < k ∧ a ∉ (f.iterate k).Dom ∧ ∀ j : ℕ, j < k → a ∈ (f.iterate j).Dom := by
  constructor
  · intro hk
    have hk_pos : 0 < k := by
      have hpos := divergence_pos f a
      rw [hk] at hpos
      exact ENat.natCast_lt_natCast.mp hpos
    obtain ⟨m, _, hmk, hm⟩ := natCast_mem_of_sInf_eq hk
    have hmk' : m = k := ENat.natCast_inj.mp hmk
    subst hmk'
    refine ⟨hk_pos, hm, fun j hjk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Part.some_dom a
    · by_contra hnot
      have hle : f.divergence a ≤ j := divergence_le_of_notMem_dom hj_pos hnot
      rw [hk, ENat.natCast_le_natCast] at hle
      omega
  · rintro ⟨hk_pos, ha_not, hmin⟩
    refine le_antisymm (divergence_le_of_notMem_dom hk_pos ha_not) ?_
    rw [divergence_def]
    refine le_sInf fun n ⟨j, _, hjn, hj_not⟩ ↦ ?_
    rw [← hjn, ENat.natCast_le_natCast]
    by_contra hlt
    exact hj_not (hmin j (lt_of_not_ge hlt))

/-- Every `n` strictly smaller than `f.divergence a` lies in the domain of `f.iterate n`. -/
theorem mem_dom_iterate_of_lt_divergence {f : α →. α} {a : α} {n : ℕ}
    (hn : (n : ℕ∞) < f.divergence a) : a ∈ (f.iterate n).Dom := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Part.some_dom a
  · by_contra hnot
    exact not_lt_of_ge (divergence_le_of_notMem_dom hn_pos hnot) hn

/-- If `f.divergence a = k`, then `a ∉ (f.iterate k).Dom`. -/
theorem notMem_dom_iterate_of_divergence_eq {f : α →. α} {a : α} {k : ℕ}
    (hk : f.divergence a = k) : a ∉ (f.iterate k).Dom :=
  (divergence_eq_natCast_iff.mp hk).2.1

/-- If `f.divergence a < ⊤`, then `a ∉ (f.iterate (f.divergence a).toNat).Dom`. -/
theorem notMem_dom_iterate_divergence {f : α →. α} {a : α} (ha : f.divergence a < ⊤) :
    a ∉ (f.iterate (f.divergence a).toNat).Dom := by
  have hcast : ((f.divergence a).toNat : ℕ∞) = f.divergence a := ENat.natCast_toNat ha.ne_top
  exact notMem_dom_iterate_of_divergence_eq hcast.symm

/-- When `f.divergence a < ⊤`, the partial iterates `f.iterate i a` and `f.iterate j a` are
distinct for all `i < j` strictly below `f.divergence a`. -/
theorem iterate_ne_of_lt_divergence {f : α →. α} {a : α} (ha : f.divergence a < ⊤) {i j : ℕ}
    (hij : i < j) (hj : (j : ℕ∞) < f.divergence a) : f.iterate i a ≠ f.iterate j a := by
  intro heq
  have hcast : ((f.divergence a).toNat : ℕ∞) = f.divergence a := ENat.natCast_toNat ha.ne_top
  have hj_lt : j < (f.divergence a).toNat := by
    rw [← hcast, ENat.natCast_lt_natCast] at hj
    exact hj
  have hlt : (((f.divergence a).toNat - j + i : ℕ) : ℕ∞) < f.divergence a :=
    lt_of_lt_of_eq (ENat.natCast_lt_natCast.mpr (by omega)) hcast
  have hdom : a ∈ (f.iterate ((f.divergence a).toNat - j + i)).Dom :=
    mem_dom_iterate_of_lt_divergence hlt
  have heq_dom : f.iterate ((f.divergence a).toNat - j + i) a =
      f.iterate (f.divergence a).toNat a := by
    rw [iterate_add_apply, heq, ← iterate_add_apply, Nat.sub_add_cancel hj_lt.le]
  rw [Dom, Set.mem_ofPred_eq, heq_dom] at hdom
  exact notMem_dom_iterate_divergence ha hdom

/-- Value-level distinctness along a finite diverging trajectory below `f.divergence a`. -/
theorem ne_of_mem_iterate_of_lt_divergence {f : α →. α} {a : α} (ha : f.divergence a < ⊤)
    {i j : ℕ} (hij : i < j) (hj : (j : ℕ∞) < f.divergence a) {x y : α}
    (hx : x ∈ f.iterate i a) (hy : y ∈ f.iterate j a) : x ≠ y := by
  rintro rfl
  exact iterate_ne_of_lt_divergence ha hij hj (Part.mem_right_unique hx hy)

/-- If `f.divergence a < ⊤`, then `f.order a = ⊤`. -/
theorem order_eq_top_of_divergence_lt_top {f : α →. α} {a : α} (ha : f.divergence a < ⊤) :
    f.order a = ⊤ := by
  rw [order_eq_top_iff]
  intro k hk ha_mem
  have hd_le : (f.divergence a).toNat ≤ k * (f.divergence a).toNat :=
    Nat.le_mul_of_pos_left _ hk
  have hdom : a ∈ (f.iterate (k * (f.divergence a).toNat)).Dom :=
    (mem_dom _ _).mpr ⟨a, mem_iterate_mul_of_mem ha_mem _⟩
  exact notMem_dom_iterate_divergence ha (mem_dom_iterate_of_le hd_le hdom)

/-- Contrapositive: if `f.order a < ⊤`, then `f.divergence a = ⊤`. -/
theorem divergence_eq_top_of_order_lt_top {f : α →. α} {a : α} (ha : f.order a < ⊤) :
    f.divergence a = ⊤ := by
  rw [divergence_eq_top_iff]
  exact mem_dom_iterate_of_order_lt_top ha

/-- Total functions lifted to `α →. α` have infinite divergence time everywhere. -/
@[simp]
theorem divergence_coe (f : α → α) (a : α) : (f : α →. α).divergence a = ⊤ := by
  rw [divergence_eq_top_iff]
  intro k
  rw [iterate_coe, dom_coe]
  trivial

/-- If `f.divergence a < ⊤` and `0 < n`, then `(f.iterate n).divergence a < ⊤`. -/
theorem divergence_iterate_lt_top {f : α →. α} {a : α} {n : ℕ} (hn : 0 < n)
    (hdiv : f.divergence a < ⊤) : (f.iterate n).divergence a < ⊤ := by
  have hcast : ((f.divergence a).toNat : ℕ∞) = f.divergence a := ENat.natCast_toNat hdiv.ne_top
  have hd_pos : 0 < (f.divergence a).toNat :=
    ENat.natCast_lt_natCast.mp (hcast ▸ divergence_pos f a)
  have hd_le : (f.divergence a).toNat ≤ n * (f.divergence a).toNat :=
    Nat.le_mul_of_pos_left _ hn
  have hnot : a ∉ ((f.iterate n).iterate (f.divergence a).toNat).Dom := by
    rw [← iterate_mul]
    intro hdom
    exact notMem_dom_iterate_divergence hdiv (mem_dom_iterate_of_le hd_le hdom)
  exact lt_of_le_of_lt (divergence_le_of_notMem_dom hd_pos hnot) (ENat.natCast_lt_top _)

/-- When `f.divergence a < ⊤`, evaluating the defined iterates `(f.iterate n a).get _` along
`{n : ℕ // (n : ℕ∞) < f.divergence a}` yields an injective map into `α`. -/
theorem injective_iterate_get_lt_divergence {f : α →. α} {a : α}
    (ha : f.divergence a < ⊤) :
    Function.Injective (fun n : {n : ℕ // (n : ℕ∞) < f.divergence a} ↦
      (f.iterate n.1 a).get (mem_dom_iterate_of_lt_divergence n.2)) := by
  rintro ⟨i, hi⟩ ⟨k, hk⟩ heq
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact absurd heq
      (ne_of_mem_iterate_of_lt_divergence ha hik hk (Part.get_mem _) (Part.get_mem _))
  · rfl
  · exact absurd heq.symm
      (ne_of_mem_iterate_of_lt_divergence ha hki hi (Part.get_mem _) (Part.get_mem _))

end Divergence

section Examples

/-- Every element of `Fin 3` has orbit order `3` under the partial 3-cycle
`i ↦ Part.some (i + 1)`. -/
theorem order_fin_three_cycle (i : Fin 3) :
    PFun.order (fun j : Fin 3 ↦ Part.some (j + 1)) i = 3 := by
  let g : Fin 3 → Fin 3 := fun j ↦ j + 1
  change (g : Fin 3 →. Fin 3).order i = ((3 : ℕ) : ℕ∞)
  rw [order_eq_natCast_iff]
  refine ⟨by decide, ?_, fun k hk0 hk3 ↦ ?_⟩
  · rw [iterate_coe, coe_val, Part.mem_some_iff]
    revert i
    decide
  · rw [iterate_coe, coe_val, Part.mem_some_iff]
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> (revert i; decide)

/-- Under the truncated partial predecessor on `ℕ` sending `0` to `Part.none` and `k + 1` to
`Part.some k`, each `n : ℕ` has divergence time `n + 1`. -/
theorem divergence_nat_pred (n : ℕ) :
    PFun.divergence (fun k : ℕ ↦ if k = 0 then Part.none else Part.some (k - 1)) n =
      (n + 1 : ℕ) := by
  let f : ℕ →. ℕ := fun k ↦ if k = 0 then Part.none else Part.some (k - 1)
  have hle : ∀ j m : ℕ, j ≤ m → f.iterate j m = Part.some (m - j) := by
    intro j
    induction j with
    | zero => intro m _; rfl
    | succ j ih =>
      intro m hjm
      rw [iterate_succ, comp_apply, ih m (Nat.le_of_succ_le hjm)]
      have hne : m - j ≠ 0 := by omega
      have hf : f (m - j) = Part.some (m - (j + 1)) := by simp [f, hne, Nat.sub_sub]
      exact (Part.bind_some (m - j) f).trans hf
  change f.divergence n = (n + 1 : ℕ)
  rw [divergence_eq_natCast_iff]
  refine ⟨Nat.succ_pos n, ?_, fun j hj ↦ ?_⟩
  · have hval : f.iterate (n + 1) n = Part.none := by
      rw [iterate_succ, comp_apply, hle n n le_rfl, Nat.sub_self]
      exact (Part.bind_some 0 f).trans (by simp [f])
    rw [mem_dom, hval]
    simp
  · rw [mem_dom, hle j n (Nat.lt_succ_iff.mp hj)]
    exact ⟨n - j, Part.mem_some _⟩

/-- Under the lifted successor map `Nat.succ : ℕ → ℕ`, every `n : ℕ` has both infinite orbit
order and infinite divergence time. -/
theorem order_coe_succ_eq_top (n : ℕ) :
    ((Nat.succ : ℕ → ℕ) : ℕ →. ℕ).order n = ⊤ ∧
      ((Nat.succ : ℕ → ℕ) : ℕ →. ℕ).divergence n = ⊤ := by
  refine ⟨order_eq_top_iff.mpr fun k hk hmem ↦ ?_, divergence_coe Nat.succ n⟩
  rw [iterate_coe, coe_val, Part.mem_some_iff] at hmem
  have hiter : ∀ m : ℕ, Nat.succ^[m] n = n + m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih]; omega
  rw [hiter k] at hmem
  omega

end Examples

end PFun
