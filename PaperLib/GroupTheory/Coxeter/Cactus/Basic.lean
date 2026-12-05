module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Sign

/-!
# Finite-Degree Cactus Groups and Pure Cactus Groups

Formalization of the finite-degree cactus group $J_n$ (`PaperLib.CactusGroup n`) and pure cactus
group $PJ_n$ (`PaperLib.PureCactusGroup n`) for every natural number $n$, together with discrete
intervals on $\mathrm{Fin}\;n$, Genevois's $3$-cube corner completion, the $1$-indexed presentation
(`PaperLib.CactusOneIndexedGroup n`), and low-degree witnesses ($n \le 1$, $n = 2$, $n \ge 3$).

## Main definitions

- `PaperLib.CactusInterval`, `PaperLib.CactusInterval.mkOfLt`,
  `PaperLib.CactusInterval.adjacent`, `PaperLib.CactusInterval.sigmaEquiv`,
  `PaperLib.CactusInterval.mem`, `PaperLib.CactusInterval.toFinset`,
  `PaperLib.CactusInterval.IsSubinterval`, `PaperLib.CactusInterval.IsStrictSubinterval`,
  `PaperLib.CactusInterval.instPartialOrder`, `PaperLib.CactusInterval.IsDisjoint`,
  `PaperLib.CactusInterval.reflect`, `PaperLib.CactusInterval.reversalPerm`,
  `PaperLib.CactusInterval.conjInterval`, `PaperLib.CactusInterval.IsCompatible`,
  `PaperLib.CactusInterval.partner`, `PaperLib.CactusInterval.SquareRel`: discrete intervals
  $[p, q] \subseteq \mathrm{Fin}\;n$, inclusion order, strand reflections, and braided partner
  action.
- `PaperLib.CactusRel`, `PaperLib.cactusRelSet`, `PaperLib.CactusGroup`,
  `PaperLib.CactusGroup.gen`, `PaperLib.CactusGroup.lift`, `PaperLib.CactusGroup.squareCorner`,
  `PaperLib.CactusGroup.permHom`: presented cactus group $J_n$.
- `PaperLib.PureCactusGroup`, `PaperLib.PureCactusGroup.quotientEquivPerm`: pure cactus group
  $PJ_n = \ker(\mathrm{permHom})$.
- `PaperLib.CactusOneIndexedInterval`,
  `PaperLib.CactusOneIndexedInterval.toCactusIntervalEquiv`, `PaperLib.CactusOneIndexedRel`,
  `PaperLib.cactusOneIndexedRelSet`, `PaperLib.CactusOneIndexedGroup`,
  `PaperLib.cactusOneIndexedMulEquiv`: $1$-indexed presentation ($1 \le p < q \le n$) isomorphic to
  `PaperLib.CactusGroup n`.

## Main results

- `PaperLib.CactusInterval.card_eq_mul_div`, `PaperLib.CactusInterval.card_eq_choose_two`,
  `PaperLib.CactusInterval.reversalPerm_injective`, `PaperLib.CactusInterval.reversalPerm_conj`,
  `PaperLib.CactusInterval.partner_partner_eq`, `PaperLib.CactusInterval.exists_cube_corner`:
  interval combinatorics, reversal injectivity, Yang--Baxter self-distributivity, and Genevois's
  $3$-cube corner completion.
- `PaperLib.CactusGroup.exists_cube_corner`, `PaperLib.CactusGroup.permHom_surjective`,
  `PaperLib.CactusGroup.gen_ne_one`, `PaperLib.CactusGroup.orderOf_gen`,
  `PaperLib.CactusGroup.gen_injective`: group-level $3$-cube completion, surjectivity onto $S_n$,
  and generator independence.
- `PaperLib.PureCactusGroup.index_eq_factorial`, `PaperLib.PureCactusGroup.instFiniteIndex`:
  exact index $n!$ of $PJ_n$ in $J_n$.
- `PaperLib.cactusOneIndexedMulEquiv_gen`, `PaperLib.CactusGroup.subsingleton_of_le_one`,
  `PaperLib.CactusGroup.nontrivial_of_two_le`, `PaperLib.CactusGroup.twoMulEquiv`,
  `PaperLib.CactusGroup.card_two`, `PaperLib.CactusGroup.pureCactusGroup_two_eq_bot`,
  `PaperLib.CactusGroup.not_commute_of_three_le`,
  `PaperLib.CactusGroup.not_isMulCommutative_of_three_le`: presentation equivalence and
  low-degree structural witnesses.

## References

- M. W. Davis, T. Januszkiewicz, and R. Scott, *Fundamental groups of blow-ups*, Adv. Math.
  **177** (2003), 115–179, `doi:10.1016/s0001-8708(03)00075-6`.
- A. Henriques and J. Kamnitzer, *Crystals and coboundary categories*, Duke Math. J. **132**
  (2006), 191–216, `doi:10.1215/s0012-7094-06-13221-0`.
- S. L. Devadoss, *Tessellations of moduli spaces and the mosaic operad*, Contemp. Math. **239**
  (1999), 91–114, `doi:10.1090/conm/239/03599`.
- M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Springer, 2025 (orig. 2008),
  `doi:10.1007/978-3-031-91303-7`.
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, GTM **231**, Springer, 2005,
  ISBN `3-540-44238-3`.
-/

public section

namespace PaperLib

private lemma presentedGroup_mk_mul_eq {α : Type*} {rels : Set (FreeGroup α)} {a b c d : α}
    (h : (FreeGroup.of a * FreeGroup.of b) * (FreeGroup.of c * FreeGroup.of d)⁻¹ ∈ rels) :
    PresentedGroup.of (rels := rels) a * PresentedGroup.of (rels := rels) b =
      PresentedGroup.of (rels := rels) c * PresentedGroup.of (rels := rels) d :=
  ((map_mul (PresentedGroup.mk rels) _ _).symm.trans
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem h)).trans (map_mul (PresentedGroup.mk rels) _ _)

/-! ### Discrete intervals on `Fin n` -/

/-- A discrete interval $[p, q] \subseteq \mathrm{Fin}\;n$ with $p < q$, indexing a generator
$s_{p, q}$ of the finite-degree cactus group $J_n$. -/
@[ext] structure CactusInterval (n : ℕ) where
  /-- Left endpoint $p$ of the interval $[p, q]$. -/
  left : Fin n
  /-- Right endpoint $q$ of the interval $[p, q]$. -/
  right : Fin n
  /-- Strict ordering $p < q$ between the endpoints. -/
  lt : left < right
  deriving DecidableEq

namespace CactusInterval

section Basic
variable {n : ℕ}

/-- Construct a `CactusInterval n` from natural numbers $p < q < n$. -/
@[expose] def mkOfLt (p q : ℕ) (hpq : p < q) (hqn : q < n) : CactusInterval n :=
  ⟨⟨p, hpq.trans hqn⟩, ⟨q, hqn⟩, hpq⟩

lemma mkOfLt_def (p q : ℕ) (hpq : p < q) (hqn : q < n) :
    mkOfLt p q hpq hqn = ⟨⟨p, hpq.trans hqn⟩, ⟨q, hqn⟩, hpq⟩ := rfl

@[simp, grind =] lemma mkOfLt_left_val (p q : ℕ) (hpq : p < q) (hqn : q < n) :
    (mkOfLt p q hpq hqn).left.val = p := rfl

@[simp, grind =] lemma mkOfLt_right_val (p q : ℕ) (hpq : p < q) (hqn : q < n) :
    (mkOfLt p q hpq hqn).right.val = q := rfl

/-- The adjacent length-two interval $[i, i + 1]$ for $i + 1 < n$. -/
@[expose] def adjacent (i : Fin n) (hi : i.val + 1 < n) : CactusInterval n :=
  ⟨i, ⟨i.val + 1, hi⟩, Nat.lt_succ_self i.val⟩

lemma adjacent_def (i : Fin n) (hi : i.val + 1 < n) :
    adjacent i hi = ⟨i, ⟨i.val + 1, hi⟩, Nat.lt_succ_self i.val⟩ := rfl

@[simp, grind =] lemma adjacent_left (i : Fin n) (hi : i.val + 1 < n) :
    (adjacent i hi).left = i := rfl

@[simp, grind =] lemma adjacent_right_val (i : Fin n) (hi : i.val + 1 < n) :
    (adjacent i hi).right.val = i.val + 1 := rfl

lemma isEmpty_of_le_one (hn : n ≤ 1) : IsEmpty (CactusInterval n) :=
  ⟨fun I ↦ by have : I.left.val < I.right.val := I.lt; have := I.right.isLt; omega⟩

lemma nontrivial_of_three_le (hn : 3 ≤ n) : Nontrivial (CactusInterval n) :=
  ⟨mkOfLt 0 1 (by omega) (by omega), mkOfLt 0 2 (by omega) (by omega), fun h ↦ by
    have hr := congr_arg (fun I : CactusInterval n ↦ I.right.val) h; simp at hr⟩

/-- Bijection between `CactusInterval n` and $\sum_{b : \mathrm{Fin}\;n} \mathrm{Fin}\;b$. -/
@[expose] def sigmaEquiv (n : ℕ) : CactusInterval n ≃ Σ b : Fin n, Fin b.val where
  toFun I := ⟨I.right, ⟨I.left.val, I.lt⟩⟩
  invFun p := ⟨⟨p.2.val, p.2.isLt.trans p.1.isLt⟩, p.1, p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sigmaEquiv_def (n : ℕ) (I : CactusInterval n) :
    sigmaEquiv n I = ⟨I.right, ⟨I.left.val, I.lt⟩⟩ := rfl

@[simp, grind =] lemma sigmaEquiv_fst (I : CactusInterval n) : (sigmaEquiv n I).1 = I.right := rfl

@[simp, grind =] lemma sigmaEquiv_snd_val (I : CactusInterval n) :
    (sigmaEquiv n I).2.val = I.left.val := rfl

/-- Explicit `Fintype` instance on `CactusInterval n` via `sigmaEquiv`. -/
instance instFintype (n : ℕ) : Fintype (CactusInterval n) :=
  Fintype.ofEquiv _ (sigmaEquiv n).symm

/-- The number of intervals in `CactusInterval n` equals $n(n - 1)/2$. -/
theorem card_eq_mul_div (n : ℕ) : Fintype.card (CactusInterval n) = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (sigmaEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

/-- The number of intervals in `CactusInterval n` equals $\binom{n}{2}$. -/
theorem card_eq_choose_two (n : ℕ) : Fintype.card (CactusInterval n) = n.choose 2 := by
  rw [card_eq_mul_div, Nat.choose_two_right]

/-- The unique interval $[0, 1]$ at degree $n = 2$. -/
instance instUniqueTwo : Unique (CactusInterval 2) where
  default := mkOfLt 0 1 (by decide) (by decide)
  uniq I := by
    have : I.left.val < I.right.val := I.lt; have := I.right.isLt
    apply CactusInterval.ext <;> apply Fin.ext <;> simp <;> omega

end Basic

section OrderAndDisjoint
variable {n : ℕ}

/-- Membership of a strand index $i \in \mathrm{Fin}\;n$ in $I = [p, q]$. -/
@[expose] def mem (I : CactusInterval n) (i : Fin n) : Prop := I.left ≤ i ∧ i ≤ I.right

/-- `Membership` instance enabling `i ∈ I` notation. -/
instance instMembership : Membership (Fin n) (CactusInterval n) := ⟨CactusInterval.mem⟩

/-- Decidability of `i ∈ I`. -/
instance instDecidableMem (i : Fin n) (I : CactusInterval n) : Decidable (i ∈ I) :=
  inferInstanceAs (Decidable (I.left ≤ i ∧ i ≤ I.right))

@[simp, grind =] lemma mem_iff {I : CactusInterval n} {i : Fin n} :
    i ∈ I ↔ I.left ≤ i ∧ i ≤ I.right := Iff.rfl

lemma left_mem (I : CactusInterval n) : I.left ∈ I := ⟨le_rfl, I.lt.le⟩

lemma right_mem (I : CactusInterval n) : I.right ∈ I := ⟨I.lt.le, le_rfl⟩

/-- The finite set $\{p, \dots, q\} \subseteq \mathrm{Fin}\;n$ underlying $I = [p, q]$. -/
@[expose] def toFinset (I : CactusInterval n) : Finset (Fin n) := Finset.Icc I.left I.right

lemma toFinset_def (I : CactusInterval n) : I.toFinset = Finset.Icc I.left I.right := rfl

@[simp, grind =] lemma mem_toFinset_iff {I : CactusInterval n} {i : Fin n} :
    i ∈ I.toFinset ↔ i ∈ I := Finset.mem_Icc

/-- Subinterval containment $J \subseteq I$ ($I.\mathrm{left} \le J.\mathrm{left}$ and
$J.\mathrm{right} \le I.\mathrm{right}$). -/
@[expose] def IsSubinterval (J I : CactusInterval n) : Prop :=
  I.left ≤ J.left ∧ J.right ≤ I.right

/-- Decidability of `IsSubinterval`. -/
instance instDecidableIsSubinterval (J I : CactusInterval n) :
    Decidable (J.IsSubinterval I) :=
  inferInstanceAs (Decidable (I.left ≤ J.left ∧ J.right ≤ I.right))

/-- Partial order on `CactusInterval n` given by interval inclusion `J ≤ I`. -/
instance instPartialOrder : PartialOrder (CactusInterval n) where
  le := IsSubinterval
  lt J I := IsSubinterval J I ∧ J ≠ I
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  lt_iff_le_not_ge _ _ := ⟨fun ⟨hJI, hne⟩ ↦ ⟨hJI, fun hIJ ↦ hne (CactusInterval.ext
      (le_antisymm hIJ.1 hJI.1) (le_antisymm hJI.2 hIJ.2))⟩,
    fun ⟨hJI, hnot⟩ ↦ ⟨hJI, fun h ↦ hnot (h ▸ ⟨le_rfl, le_rfl⟩)⟩⟩
  le_antisymm _ _ h₁ h₂ := CactusInterval.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

/-- Decidability of `≤`. -/
instance instDecidableLE (J I : CactusInterval n) : Decidable (J ≤ I) :=
  instDecidableIsSubinterval J I

/-- Decidability of `<`. -/
instance instDecidableLT (J I : CactusInterval n) : Decidable (J < I) :=
  inferInstanceAs (Decidable (J.IsSubinterval I ∧ J ≠ I))

lemma isSubinterval_iff_le {J I : CactusInterval n} : J.IsSubinterval I ↔ J ≤ I := Iff.rfl

@[simp, grind =] lemma le_iff {J I : CactusInterval n} :
    J ≤ I ↔ I.left ≤ J.left ∧ J.right ≤ I.right := Iff.rfl

lemma lt_iff {J I : CactusInterval n} : J < I ↔ I.left ≤ J.left ∧ J.right ≤ I.right ∧ J ≠ I :=
  and_assoc

/-- Strict subinterval containment $J \subsetneq I$. -/
@[expose] def IsStrictSubinterval (J I : CactusInterval n) : Prop := J < I

/-- Decidability of `IsStrictSubinterval`. -/
instance instDecidableIsStrictSubinterval (J I : CactusInterval n) :
    Decidable (J.IsStrictSubinterval I) := instDecidableLT J I

@[simp, grind =] lemma isStrictSubinterval_iff_lt {J I : CactusInterval n} :
    J.IsStrictSubinterval I ↔ J < I := Iff.rfl

lemma mem_of_le {J I : CactusInterval n} (h : J ≤ I) {i : Fin n} (hi : i ∈ J) : i ∈ I :=
  ⟨h.1.trans hi.1, hi.2.trans h.2⟩

lemma le_iff_toFinset_subset {J I : CactusInterval n} : J ≤ I ↔ J.toFinset ⊆ I.toFinset :=
  ⟨fun h _ hi ↦ mem_toFinset_iff.mpr (mem_of_le h (mem_toFinset_iff.mp hi)),
    fun h ↦ ⟨(mem_toFinset_iff.mp (h (mem_toFinset_iff.mpr J.left_mem))).1,
      (mem_toFinset_iff.mp (h (mem_toFinset_iff.mpr J.right_mem))).2⟩⟩

lemma lt_iff_toFinset_ssubset {J I : CactusInterval n} : J < I ↔ J.toFinset ⊂ I.toFinset := by
  rw [lt_iff_le_and_ne, Finset.ssubset_iff_subset_ne, le_iff_toFinset_subset]
  exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ by rw [h], fun h ↦
    le_antisymm (le_iff_toFinset_subset.mpr h.le) (le_iff_toFinset_subset.mpr h.ge)⟩

lemma exists_isStrictSubinterval : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (J I : CactusInterval n), J.IsStrictSubinterval I :=
  ⟨3, nontrivial_of_three_le (by decide), mkOfLt 0 1 (by decide) (by decide),
    mkOfLt 0 2 (by decide) (by decide), by decide⟩

lemma exists_not_isSubinterval : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (J I : CactusInterval n), ¬ J.IsSubinterval I :=
  ⟨3, nontrivial_of_three_le (by decide), mkOfLt 1 2 (by decide) (by decide),
    mkOfLt 0 1 (by decide) (by decide), by decide⟩

/-- Disjointness of two intervals: either $I$ lies strictly left of $J$ or $J$ left of $I$. -/
@[expose] def IsDisjoint (I J : CactusInterval n) : Prop := I.right < J.left ∨ J.right < I.left

/-- Decidability of `IsDisjoint`. -/
instance instDecidableIsDisjoint (I J : CactusInterval n) : Decidable (I.IsDisjoint J) :=
  inferInstanceAs (Decidable (I.right < J.left ∨ J.right < I.left))

@[simp, grind =] lemma isDisjoint_iff {I J : CactusInterval n} :
    I.IsDisjoint J ↔ I.right < J.left ∨ J.right < I.left := Iff.rfl

lemma IsDisjoint.symm {I J : CactusInterval n} (h : I.IsDisjoint J) : J.IsDisjoint I := Or.symm h

lemma isDisjoint_comm {I J : CactusInterval n} : I.IsDisjoint J ↔ J.IsDisjoint I :=
  ⟨IsDisjoint.symm, IsDisjoint.symm⟩

lemma IsDisjoint.irrefl (I : CactusInterval n) : ¬ I.IsDisjoint I := fun h ↦ by
  have : I.left.val < I.right.val := I.lt
  rcases h with (h : I.right.val < I.left.val) | (h : I.right.val < I.left.val) <;> omega

lemma IsDisjoint.ne {I J : CactusInterval n} (h : I.IsDisjoint J) : I ≠ J :=
  fun e ↦ IsDisjoint.irrefl I (e ▸ h)

lemma IsDisjoint.not_le {I J : CactusInterval n} (h : I.IsDisjoint J) : ¬ J ≤ I := fun hle ↦ by
  simp only [le_iff, Fin.le_def] at hle
  have : I.left.val < I.right.val := I.lt; have : J.left.val < J.right.val := J.lt
  rcases h with (h : I.right.val < J.left.val) | (h : J.right.val < I.left.val) <;> omega

lemma IsDisjoint.mono_left {I I' J : CactusInterval n} (h : I.IsDisjoint J) (hle : I' ≤ I) :
    I'.IsDisjoint J :=
  h.elim (fun h1 ↦ Or.inl (lt_of_le_of_lt hle.2 h1)) (fun h2 ↦ Or.inr (lt_of_lt_of_le h2 hle.1))

lemma IsDisjoint.mono_right {I J J' : CactusInterval n} (h : I.IsDisjoint J) (hle : J' ≤ J) :
    I.IsDisjoint J' := (h.symm.mono_left hle).symm

lemma isDisjoint_iff_forall_not_mem {I J : CactusInterval n} :
    I.IsDisjoint J ↔ ∀ i : Fin n, ¬ (i ∈ I ∧ i ∈ J) := by
  refine ⟨fun h i ⟨hiI, hiJ⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [mem_iff, Fin.le_def] at hiI hiJ
    rcases h with (h : I.right.val < J.left.val) | (h : J.right.val < I.left.val) <;> omega
  · by_contra hnd; rw [isDisjoint_iff, not_or, not_lt, not_lt] at hnd
    have hm : max I.left J.left ≤ min I.right J.right :=
      le_min (max_le I.lt.le hnd.1) (max_le hnd.2 J.lt.le)
    exact h (max I.left J.left) ⟨⟨le_max_left _ _, hm.trans (min_le_left _ _)⟩,
      ⟨le_max_right _ _, hm.trans (min_le_right _ _)⟩⟩

lemma isDisjoint_iff_disjoint_toFinset {I J : CactusInterval n} :
    I.IsDisjoint J ↔ Disjoint I.toFinset J.toFinset := by
  rw [isDisjoint_iff_forall_not_mem, Finset.disjoint_left]; simp only [mem_toFinset_iff, not_and]

lemma exists_isDisjoint : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J : CactusInterval n), I.IsDisjoint J :=
  ⟨4, nontrivial_of_three_le (by decide), mkOfLt 0 1 (by decide) (by decide),
    mkOfLt 2 3 (by decide) (by decide), by decide⟩

lemma exists_not_isDisjoint : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J : CactusInterval n), I ≠ J ∧ ¬ I.IsDisjoint J :=
  ⟨3, nontrivial_of_three_le (by decide), mkOfLt 0 1 (by decide) (by decide),
    mkOfLt 1 2 (by decide) (by decide), by decide, by decide⟩

end OrderAndDisjoint

section ReflectionAndConjugation
variable {n : ℕ}

/-- Reflection of $i \in \mathrm{Fin}\;n$ across $I = [p, q]$: sends $i \in I$ to $p + q - i$
and fixes $i \notin I$. -/
@[expose] def reflect (I : CactusInterval n) (i : Fin n) : Fin n :=
  if h : i ∈ I then ⟨I.left.val + I.right.val - i.val, by
    simp only [mem_iff, Fin.le_def] at h; have := I.right.isLt; omega⟩ else i

lemma reflect_def (I : CactusInterval n) (i : Fin n) :
    I.reflect i = if h : i ∈ I then ⟨I.left.val + I.right.val - i.val, by
      simp only [mem_iff, Fin.le_def] at h; have := I.right.isLt; omega⟩ else i := rfl

lemma reflect_val_of_mem {I : CactusInterval n} {i : Fin n} (h : i ∈ I) :
    (I.reflect i).val = I.left.val + I.right.val - i.val := by rw [reflect_def, dite_eq_left h]

lemma reflect_of_not_mem {I : CactusInterval n} {i : Fin n} (h : i ∉ I) :
    I.reflect i = i := dite_eq_right h

@[simp, grind =] lemma reflect_left (I : CactusInterval n) : I.reflect I.left = I.right := by
  apply Fin.ext; rw [reflect_val_of_mem I.left_mem]; omega

@[simp, grind =] lemma reflect_right (I : CactusInterval n) : I.reflect I.right = I.left := by
  apply Fin.ext; rw [reflect_val_of_mem I.right_mem]; have : I.left.val < I.right.val := I.lt; omega

lemma reflect_mem_iff (I : CactusInterval n) (i : Fin n) : I.reflect i ∈ I ↔ i ∈ I := by
  by_cases h : i ∈ I
  · simp only [h, iff_true, mem_iff, Fin.le_def, reflect_val_of_mem h]
    simp only [mem_iff, Fin.le_def] at h; omega
  · simp [reflect_of_not_mem h, h]

@[simp, grind =] lemma reflect_reflect (I : CactusInterval n) (i : Fin n) :
    I.reflect (I.reflect i) = i := by
  by_cases h : i ∈ I
  · apply Fin.ext; rw [reflect_val_of_mem ((reflect_mem_iff I i).mpr h), reflect_val_of_mem h]
    simp only [mem_iff, Fin.le_def] at h; omega
  · rw [reflect_of_not_mem h, reflect_of_not_mem h]

lemma reflect_involutive (I : CactusInterval n) : Function.Involutive I.reflect := I.reflect_reflect

/-- Strand-reversal involution in $\mathrm{Equiv.Perm}\;(\mathrm{Fin}\;n)$ induced by `reflect`. -/
@[expose] def reversalPerm (I : CactusInterval n) : Equiv.Perm (Fin n) :=
  ⟨I.reflect, I.reflect, I.reflect_reflect, I.reflect_reflect⟩

lemma reversalPerm_def (I : CactusInterval n) :
    I.reversalPerm = ⟨I.reflect, I.reflect, I.reflect_reflect, I.reflect_reflect⟩ := rfl

@[simp, grind =] lemma reversalPerm_apply (I : CactusInterval n) (i : Fin n) :
    I.reversalPerm i = I.reflect i := rfl

@[simp, grind =] lemma reversalPerm_symm (I : CactusInterval n) :
    I.reversalPerm.symm = I.reversalPerm := rfl

@[simp, grind =] lemma reversalPerm_inv (I : CactusInterval n) :
    I.reversalPerm⁻¹ = I.reversalPerm := rfl

@[simp, grind =] lemma reversalPerm_mul_self (I : CactusInterval n) :
    I.reversalPerm * I.reversalPerm = 1 := Equiv.ext I.reflect_reflect

lemma reversalPerm_ne_one (I : CactusInterval n) : I.reversalPerm ≠ 1 := fun h ↦ by
  have h0 : I.reflect I.left = I.left := DFunLike.congr_fun h I.left
  rw [reflect_left] at h0; exact I.lt.ne' h0

/-- Distinct intervals induce distinct strand-reversal permutations. -/
theorem reversalPerm_injective : Function.Injective (reversalPerm (n := n)) := by
  intro I J h
  have hI : I.left ∈ J := by
    by_contra hm; have h0 := DFunLike.congr_fun h I.left
    simp only [reversalPerm_apply, reflect_left, reflect_of_not_mem hm] at h0; exact I.lt.ne' h0
  have hJ : J.left ∈ I := by
    by_contra hm; have h0 := DFunLike.congr_fun h J.left
    simp only [reversalPerm_apply, reflect_left, reflect_of_not_mem hm] at h0; exact J.lt.ne h0
  have hl : I.left = J.left := le_antisymm hJ.1 hI.1
  have hr : I.right = J.right := by
    have h0 : I.reflect I.left = J.reflect I.left := DFunLike.congr_fun h I.left
    rwa [reflect_left, hl, reflect_left] at h0
  exact CactusInterval.ext hl hr

lemma reversalPerm_comm_of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J) :
    I.reversalPerm * J.reversalPerm = J.reversalPerm * I.reversalPerm := by
  apply Equiv.ext; intro i; simp only [Equiv.Perm.mul_apply, reversalPerm_apply]
  have hmem := isDisjoint_iff_forall_not_mem.mp h
  by_cases hiI : i ∈ I
  · rw [reflect_of_not_mem (fun hJ ↦ hmem i ⟨hiI, hJ⟩),
      reflect_of_not_mem (fun hJ ↦ hmem (I.reflect i) ⟨(reflect_mem_iff I i).mpr hiI, hJ⟩)]
  · by_cases hiJ : i ∈ J
    · rw [reflect_of_not_mem hiI,
        reflect_of_not_mem (fun hI ↦ hmem (J.reflect i) ⟨hI, (reflect_mem_iff J i).mpr hiJ⟩)]
    · rw [reflect_of_not_mem hiI, reflect_of_not_mem hiJ, reflect_of_not_mem hiI]

/-- Reversal of an adjacent interval $[i, i + 1]$ equals `Equiv.swap i (i + 1)`. -/
lemma reversalPerm_adjacent (i : Fin n) (hi : i.val + 1 < n) :
    (adjacent i hi).reversalPerm = Equiv.swap i ⟨i.val + 1, hi⟩ := by
  apply Equiv.ext; intro x; simp only [reversalPerm_apply, Equiv.swap_apply_def]
  by_cases hx1 : x = i
  · subst hx1; simpa [adjacent] using (adjacent x hi).reflect_left
  · by_cases hx2 : x = ⟨i.val + 1, hi⟩
    · subst hx2; simpa [adjacent, hx1] using (adjacent i hi).reflect_right
    · have hxnot : x ∉ adjacent i hi := fun ⟨h1, h2⟩ ↦ by
        have : x.val ≠ i.val := fun e ↦ hx1 (Fin.ext e)
        have : x.val ≠ i.val + 1 := fun e ↦ hx2 (Fin.ext e)
        have : i.val ≤ x.val := h1; have : x.val ≤ i.val + 1 := h2; omega
      simp [reflect_of_not_mem hxnot, hx1, hx2]

/-- Reflection of a subinterval $J \subseteq I$ across $I$:
$[I.\mathrm{left} + I.\mathrm{right} - J.\mathrm{right},
I.\mathrm{left} + I.\mathrm{right} - J.\mathrm{left}]$. -/
@[expose] def conjInterval (I J : CactusInterval n) (h : J ≤ I) : CactusInterval n where
  left := ⟨I.left.val + I.right.val - J.right.val, by
    simp only [le_iff, Fin.le_def] at h
    have : J.left.val < J.right.val := J.lt; have := I.right.isLt; omega⟩
  right := ⟨I.left.val + I.right.val - J.left.val, by
    simp only [le_iff, Fin.le_def] at h
    have : J.left.val < J.right.val := J.lt; have := I.right.isLt; omega⟩
  lt := by
    change I.left.val + I.right.val - J.right.val < I.left.val + I.right.val - J.left.val
    simp only [le_iff, Fin.le_def] at h; have : J.left.val < J.right.val := J.lt; omega

@[simp, grind =] lemma conjInterval_left_val (I J : CactusInterval n) (h : J ≤ I) :
    (I.conjInterval J h).left.val = I.left.val + I.right.val - J.right.val := rfl

@[simp, grind =] lemma conjInterval_right_val (I J : CactusInterval n) (h : J ≤ I) :
    (I.conjInterval J h).right.val = I.left.val + I.right.val - J.left.val := rfl

lemma conjInterval_left (I J : CactusInterval n) (h : J ≤ I) :
    (I.conjInterval J h).left = I.reflect J.right :=
  Fin.ext (by rw [conjInterval_left_val, reflect_val_of_mem (mem_of_le h J.right_mem)])

lemma conjInterval_right (I J : CactusInterval n) (h : J ≤ I) :
    (I.conjInterval J h).right = I.reflect J.left :=
  Fin.ext (by rw [conjInterval_right_val, reflect_val_of_mem (mem_of_le h J.left_mem)])

@[simp, grind =] lemma conjInterval_self (I : CactusInterval n) : I.conjInterval I le_rfl = I := by
  have : I.left.val < I.right.val := I.lt
  apply CactusInterval.ext <;> apply Fin.ext <;>
    simp only [conjInterval_left_val, conjInterval_right_val] <;> omega

lemma conjInterval_le {I J : CactusInterval n} (h : J ≤ I) : I.conjInterval J h ≤ I := by
  simp only [le_iff, Fin.le_def] at h ⊢
  simp only [conjInterval_left_val, conjInterval_right_val]; omega

@[simp, grind =] lemma conjInterval_involutive {I J : CactusInterval n} (h : J ≤ I) :
    I.conjInterval (I.conjInterval J h) (I.conjInterval_le h) = J := by
  simp only [le_iff, Fin.le_def] at h
  have : I.left.val < I.right.val := I.lt; have : J.left.val < J.right.val := J.lt
  apply CactusInterval.ext <;> apply Fin.ext <;>
    simp only [conjInterval_left_val, conjInterval_right_val] <;> omega

lemma conjInterval_le_iff {I J K : CactusInterval n} (hJ : J ≤ I) (hK : K ≤ I) :
    I.conjInterval J hJ ≤ I.conjInterval K hK ↔ J ≤ K := by
  simp only [le_iff, Fin.le_def] at hJ hK ⊢
  have : J.left.val < J.right.val := J.lt; have : K.left.val < K.right.val := K.lt
  simp only [conjInterval_left_val, conjInterval_right_val]; omega

lemma conjInterval_lt_iff_lt {I J K : CactusInterval n} (hJ : J ≤ I) (hK : K ≤ I) :
    I.conjInterval J hJ < I.conjInterval K hK ↔ J < K := by
  have heq : I.conjInterval J hJ = I.conjInterval K hK ↔ J = K :=
    ⟨fun e ↦ le_antisymm ((conjInterval_le_iff hJ hK).mp e.le)
      ((conjInterval_le_iff hK hJ).mp e.ge), fun e ↦ by subst e; rfl⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, conjInterval_le_iff, ne_eq, ne_eq, heq]

lemma conjInterval_strict_preserve {I J : CactusInterval n} (h : J < I) :
    I.conjInterval J h.le < I := by simpa using (conjInterval_lt_iff_lt h.le (le_refl I)).mpr h

lemma conjInterval_isDisjoint_iff {I J K : CactusInterval n} (hJ : J ≤ I) (hK : K ≤ I) :
    (I.conjInterval J hJ).IsDisjoint (I.conjInterval K hK) ↔ J.IsDisjoint K := by
  simp only [le_iff, Fin.le_def] at hJ hK
  have : J.left.val < J.right.val := J.lt; have : K.left.val < K.right.val := K.lt
  simp only [isDisjoint_iff, Fin.lt_def, conjInterval_left_val, conjInterval_right_val]; omega

lemma mem_conjInterval_iff {I J : CactusInterval n} (h : J ≤ I) (x : Fin n) :
    x ∈ I.conjInterval J h ↔ I.reflect x ∈ J := by
  by_cases hx : x ∈ I
  · simp only [mem_iff, Fin.le_def, conjInterval_left_val, conjInterval_right_val,
      reflect_val_of_mem hx]
    simp only [mem_iff, Fin.le_def] at hx; simp only [le_iff, Fin.le_def] at h
    have : J.left.val < J.right.val := J.lt; omega
  · have h1 : x ∉ I.conjInterval J h := fun h' ↦ hx (mem_of_le (conjInterval_le h) h')
    have h2 : I.reflect x ∉ J := fun h' ↦
      hx (by rw [reflect_of_not_mem hx] at h'; exact mem_of_le h h')
    simp [h1, h2]

/-- Conjugating `J.reversalPerm` by `I.reversalPerm` yields `(I.conjInterval J h).reversalPerm`.
-/
theorem reversalPerm_conj {I J : CactusInterval n} (h : J ≤ I) :
    I.reversalPerm * J.reversalPerm * I.reversalPerm = (I.conjInterval J h).reversalPerm := by
  apply Equiv.ext; intro x; simp only [Equiv.Perm.mul_apply, reversalPerm_apply]
  by_cases hx : x ∈ I.conjInterval J h
  · have hrx : I.reflect x ∈ J := (mem_conjInterval_iff h x).mp hx
    have hxI : x ∈ I := mem_of_le (conjInterval_le h) hx
    have hJrxI : J.reflect (I.reflect x) ∈ I := mem_of_le h ((reflect_mem_iff J _).mpr hrx)
    apply Fin.ext
    rw [reflect_val_of_mem hJrxI, reflect_val_of_mem hrx, reflect_val_of_mem hxI,
      reflect_val_of_mem hx, conjInterval_left_val, conjInterval_right_val]
    simp only [le_iff, Fin.le_def] at h; simp only [mem_iff, Fin.le_def] at hxI hrx
    rw [reflect_val_of_mem hxI] at hrx
    have : I.left.val < I.right.val := I.lt; have : J.left.val < J.right.val := J.lt; omega
  · rw [reflect_of_not_mem (fun h' ↦ hx ((mem_conjInterval_iff h x).mpr h')),
      reflect_reflect, reflect_of_not_mem hx]

lemma conjInterval_nested {I J K : CactusInterval n} (hJI : J ≤ I) (hKJ : K ≤ J) :
    (I.conjInterval J hJI).conjInterval (I.conjInterval K (hKJ.trans hJI))
        ((conjInterval_le_iff (hKJ.trans hJI) hJI).mpr hKJ) =
      I.conjInterval (J.conjInterval K hKJ) ((conjInterval_le hKJ).trans hJI) := by
  simp only [le_iff, Fin.le_def] at hJI hKJ
  have : I.left.val < I.right.val := I.lt; have : J.left.val < J.right.val := J.lt
  have : K.left.val < K.right.val := K.lt
  apply CactusInterval.ext <;> apply Fin.ext <;>
    simp only [conjInterval_left_val, conjInterval_right_val] <;> omega

end ReflectionAndConjugation

section CompatibilityAndCubes
variable {n : ℕ}

/-- Laminar compatibility of two distinct intervals: disjoint or strictly nested. -/
@[expose] def IsCompatible (I J : CactusInterval n) : Prop :=
  I ≠ J ∧ (I.IsDisjoint J ∨ J < I ∨ I < J)

/-- Decidability of `IsCompatible`. -/
instance instDecidableIsCompatible (I J : CactusInterval n) :
    Decidable (I.IsCompatible J) :=
  inferInstanceAs (Decidable (I ≠ J ∧ (I.IsDisjoint J ∨ J < I ∨ I < J)))

@[simp, grind =] lemma isCompatible_iff {I J : CactusInterval n} :
    I.IsCompatible J ↔ I ≠ J ∧ (I.IsDisjoint J ∨ J < I ∨ I < J) := Iff.rfl

lemma IsCompatible.ne {I J : CactusInterval n} (h : I.IsCompatible J) : I ≠ J := h.1

lemma IsCompatible.irrefl (I : CactusInterval n) : ¬ I.IsCompatible I := fun h ↦ h.1 rfl

lemma IsCompatible.of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J) :
    I.IsCompatible J := ⟨h.ne, Or.inl h⟩

lemma IsCompatible.of_lt {I J : CactusInterval n} (h : J < I) : I.IsCompatible J :=
  ⟨h.ne', Or.inr (Or.inl h)⟩

lemma IsCompatible.of_gt {I J : CactusInterval n} (h : I < J) : I.IsCompatible J :=
  ⟨h.ne, Or.inr (Or.inr h)⟩

lemma IsCompatible.symm {I J : CactusInterval n} (h : I.IsCompatible J) : J.IsCompatible I :=
  ⟨h.1.symm, h.2.elim (fun hd ↦ Or.inl hd.symm)
    (fun ho ↦ ho.elim (fun hJI ↦ Or.inr (Or.inr hJI)) (fun hIJ ↦ Or.inr (Or.inl hIJ)))⟩

lemma exists_isCompatible : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J : CactusInterval n), I.IsCompatible J :=
  ⟨3, nontrivial_of_three_le (by decide), mkOfLt 0 2 (by decide) (by decide),
    mkOfLt 0 1 (by decide) (by decide), by decide⟩

lemma exists_not_isCompatible : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J : CactusInterval n), I ≠ J ∧ ¬ I.IsCompatible J :=
  ⟨3, nontrivial_of_three_le (by decide), mkOfLt 0 1 (by decide) (by decide),
    mkOfLt 1 2 (by decide) (by decide), by decide, by decide⟩

/-- Partner map: reflects $J$ inside $I$ when $J \le I$, and leaves $J$ fixed otherwise. -/
@[expose] def partner (I J : CactusInterval n) : CactusInterval n :=
  if h : J ≤ I then I.conjInterval J h else J

lemma partner_def (I J : CactusInterval n) :
    I.partner J = if h : J ≤ I then I.conjInterval J h else J := rfl

lemma partner_of_le {I J : CactusInterval n} (h : J ≤ I) :
    I.partner J = I.conjInterval J h := dite_eq_left h

lemma partner_of_not_le {I J : CactusInterval n} (h : ¬ J ≤ I) :
    I.partner J = J := dite_eq_right h

lemma partner_of_lt {I J : CactusInterval n} (h : J < I) :
    I.partner J = I.conjInterval J h.le := partner_of_le h.le

lemma partner_of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J) :
    I.partner J = J := partner_of_not_le h.not_le

@[simp, grind =] lemma partner_self (I : CactusInterval n) : I.partner I = I := by
  rw [partner_of_le le_rfl, conjInterval_self]

@[simp, grind =] lemma partner_partner_self (I J : CactusInterval n) :
    I.partner (I.partner J) = J := by
  by_cases h : J ≤ I
  · rw [partner_of_le h, partner_of_le (I.conjInterval_le h), conjInterval_involutive]
  · rw [partner_of_not_le h, partner_of_not_le h]

/-- Compatibility is preserved by `partner` on pairwise compatible triples. -/
lemma IsCompatible.partner {I J K : CactusInterval n}
    (hIJ : I.IsCompatible J) (hIK : I.IsCompatible K) (hJK : J.IsCompatible K) :
    (I.partner J).IsCompatible (I.partner K) := by
  by_cases hJ : J ≤ I
  · rw [partner_of_le hJ]
    by_cases hK : K ≤ I
    · rw [partner_of_le hK]; rcases hJK with ⟨_, hd | hKJ | hJK'⟩
      · exact IsCompatible.of_isDisjoint ((conjInterval_isDisjoint_iff hJ hK).mpr hd)
      · exact IsCompatible.of_lt ((conjInterval_lt_iff_lt hK hJ).mpr hKJ)
      · exact IsCompatible.of_gt ((conjInterval_lt_iff_lt hJ hK).mpr hJK')
    · rw [partner_of_not_le hK]; rcases hIK with ⟨_, hd | hKI | hIK'⟩
      · exact IsCompatible.of_isDisjoint (hd.mono_left (conjInterval_le hJ))
      · exact (hK hKI.le).elim
      · exact IsCompatible.of_gt (lt_of_le_of_lt (conjInterval_le hJ) hIK')
  · rw [partner_of_not_le hJ]
    by_cases hK : K ≤ I
    · rw [partner_of_le hK]; rcases hIJ with ⟨_, hd | hJI | hIJ'⟩
      · exact IsCompatible.of_isDisjoint (hd.symm.mono_right (conjInterval_le hK))
      · exact (hJ hJI.le).elim
      · exact IsCompatible.of_lt (lt_of_le_of_lt (conjInterval_le hK) hIJ')
    · rw [partner_of_not_le hK]; exact hJK

private lemma partner_partner_eq_of_lt {I₁ I₂ : CactusInterval n} (h₂₁ : I₂ < I₁)
    (I₃ : CactusInterval n) :
    (I₁.partner I₂).partner (I₁.partner I₃) = (I₂.partner I₁).partner (I₂.partner I₃) := by
  rw [partner_of_lt h₂₁, partner_of_not_le (not_le_of_gt h₂₁)]
  by_cases h₃₁ : I₃ ≤ I₁
  · rw [partner_of_le h₃₁]
    by_cases h₃₂ : I₃ ≤ I₂
    · rw [partner_of_le h₃₂, partner_of_le ((conjInterval_le_iff h₃₁ h₂₁.le).mpr h₃₂),
        partner_of_le ((conjInterval_le h₃₂).trans h₂₁.le)]; exact conjInterval_nested h₂₁.le h₃₂
    · rw [partner_of_not_le (fun hc ↦ h₃₂ ((conjInterval_le_iff h₃₁ h₂₁.le).mp hc)),
        partner_of_not_le h₃₂, partner_of_le h₃₁]
  · rw [partner_of_not_le h₃₁,
      partner_of_not_le (fun hc ↦ h₃₁ (hc.trans (conjInterval_le h₂₁.le))),
      partner_of_not_le (fun hc ↦ h₃₁ (hc.trans h₂₁.le)), partner_of_not_le h₃₁]

/-- Braided self-distributivity (Yang--Baxter law) of `partner` for any compatible pair
$(I_1, I_2)$ and any third interval $I_3$. -/
theorem partner_partner_eq {I₁ I₂ : CactusInterval n}
    (h₁₂ : I₁.IsCompatible I₂) (I₃ : CactusInterval n) :
    (I₁.partner I₂).partner (I₁.partner I₃) = (I₂.partner I₁).partner (I₂.partner I₃) := by
  rcases h₁₂ with ⟨_, hd₁₂ | h₂₁ | h₁₂'⟩
  · rw [partner_of_isDisjoint hd₁₂, partner_of_isDisjoint hd₁₂.symm]
    by_cases h₃₁ : I₃ ≤ I₁
    · rw [partner_of_le h₃₁, partner_of_isDisjoint (hd₁₂.mono_left h₃₁).symm,
        partner_of_isDisjoint (hd₁₂.mono_left (conjInterval_le h₃₁)).symm, partner_of_le h₃₁]
    · by_cases h₃₂ : I₃ ≤ I₂
      · rw [partner_of_not_le h₃₁, partner_of_le h₃₂,
          partner_of_isDisjoint (hd₁₂.mono_right (conjInterval_le h₃₂))]
      · rw [partner_of_not_le h₃₁, partner_of_not_le h₃₂, partner_of_not_le h₃₁]
  · exact partner_partner_eq_of_lt h₂₁ I₃
  · exact (partner_partner_eq_of_lt h₁₂' I₃).symm

/-- Defining square relation `SquareRel I J I' J'` encoding $s_I s_{I'} = s_J s_{J'}$. -/
@[expose] def SquareRel (I J I' J' : CactusInterval n) : Prop :=
  I.IsCompatible J ∧ I' = I.partner J ∧ J' = J.partner I

@[grind =] lemma squareRel_iff {I J I' J' : CactusInterval n} :
    SquareRel I J I' J' ↔ I.IsCompatible J ∧ I' = I.partner J ∧ J' = J.partner I := Iff.rfl

lemma IsCompatible.squareRel_partner {I J : CactusInterval n} (h : I.IsCompatible J) :
    SquareRel I J (I.partner J) (J.partner I) := ⟨h, rfl, rfl⟩

lemma SquareRel.ne {I J I' J' : CactusInterval n} (h : SquareRel I J I' J') : I ≠ J := h.1.ne

lemma SquareRel.symm {I J I' J' : CactusInterval n} (h : SquareRel I J I' J') :
    SquareRel J I J' I' := ⟨h.1.symm, h.2.2, h.2.1⟩

lemma squareRel_iff_cases {I J I' J' : CactusInterval n} :
    SquareRel I J I' J' ↔ I ≠ J ∧ ((I.IsDisjoint J ∧ I' = J ∧ J' = I) ∨
      (∃ h : J < I, I' = I.conjInterval J h.le ∧ J' = I) ∨
      (∃ h : I < J, I' = J ∧ J' = J.conjInterval I h.le)) := by
  constructor
  · rintro ⟨⟨hne, hd | hJI | hIJ⟩, rfl, rfl⟩
    · exact ⟨hne, Or.inl ⟨hd, partner_of_isDisjoint hd, partner_of_isDisjoint hd.symm⟩⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨hJI, partner_of_lt hJI, partner_of_not_le (not_le_of_gt hJI)⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨hIJ, partner_of_not_le (not_le_of_gt hIJ), partner_of_lt hIJ⟩)⟩
  · rintro ⟨hne, ⟨hd, rfl, rfl⟩ | ⟨hJI, rfl, rfl⟩ | ⟨hIJ, rfl, rfl⟩⟩
    · exact ⟨⟨hne, Or.inl hd⟩, (partner_of_isDisjoint hd).symm,
        (partner_of_isDisjoint hd.symm).symm⟩
    · exact ⟨⟨hne, Or.inr (Or.inl hJI)⟩, (partner_of_lt hJI).symm,
        (partner_of_not_le (not_le_of_gt hJI)).symm⟩
    · exact ⟨⟨hne, Or.inr (Or.inr hIJ)⟩, (partner_of_not_le (not_le_of_gt hIJ)).symm,
        (partner_of_lt hIJ).symm⟩

lemma exists_squareRel : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J I' J' : CactusInterval n), SquareRel I J I' J' :=
  let I := mkOfLt (n := 3) 0 2 (by decide) (by decide)
  let J := mkOfLt (n := 3) 0 1 (by decide) (by decide)
  ⟨3, nontrivial_of_three_le (by decide), I, J, I.partner J, J.partner I,
    (by decide : I.IsCompatible J).squareRel_partner⟩

lemma exists_not_squareRel : ∃ (n : ℕ) (_ : Nontrivial (CactusInterval n))
    (I J I' J' : CactusInterval n), I ≠ J ∧ ¬ SquareRel I J I' J' :=
  let I := mkOfLt (n := 3) 0 1 (by decide) (by decide)
  let J := mkOfLt (n := 3) 1 2 (by decide) (by decide)
  ⟨3, nontrivial_of_three_le (by decide), I, J, J, I, by decide,
    fun h ↦ (by decide : ¬ I.IsCompatible J) h.1⟩

/-- Genevois's interval-level $3$-cube corner completion for pairwise compatible triples. -/
theorem exists_cube_corner {I₁ I₂ I₃ : CactusInterval n}
    (h₁₂ : I₁.IsCompatible I₂) (h₂₃ : I₂.IsCompatible I₃) (h₁₃ : I₁.IsCompatible I₃) :
    ∃ K₁ K₂ K₃ : CactusInterval n,
      SquareRel (I₁.partner I₂) (I₁.partner I₃) K₃ K₂ ∧
      SquareRel (I₂.partner I₁) (I₂.partner I₃) K₃ K₁ ∧
      SquareRel (I₃.partner I₁) (I₃.partner I₂) K₂ K₁ :=
  ⟨(I₂.partner I₃).partner (I₂.partner I₁), (I₁.partner I₃).partner (I₁.partner I₂),
    (I₁.partner I₂).partner (I₁.partner I₃),
    (h₁₂.partner h₁₃ h₂₃).squareRel_partner,
    ⟨h₁₂.symm.partner h₂₃ h₁₃, partner_partner_eq h₁₂ I₃, rfl⟩,
    ⟨h₁₃.symm.partner h₂₃.symm h₁₂, partner_partner_eq h₁₃ I₂,
      (partner_partner_eq h₂₃.symm I₁).symm⟩⟩

end CompatibilityAndCubes
end CactusInterval

/-! ### The presented cactus group `CactusGroup n` and pure cactus group `PureCactusGroup n` -/

section CactusGroupDef

/-- Defining relations of the cactus group $J_n$ in `FreeGroup (CactusInterval n)`. -/
inductive CactusRel (n : ℕ) : FreeGroup (CactusInterval n) → Prop
  | invol (I : CactusInterval n) : CactusRel n (FreeGroup.of I * FreeGroup.of I)
  | comm (I J : CactusInterval n) (h : I.IsDisjoint J) :
      CactusRel n ((FreeGroup.of I * FreeGroup.of J) * (FreeGroup.of J * FreeGroup.of I)⁻¹)
  | conj (I J : CactusInterval n) (h : J ≤ I) :
      CactusRel n ((FreeGroup.of I * FreeGroup.of J) *
        (FreeGroup.of (I.conjInterval J h) * FreeGroup.of I)⁻¹)

/-- Relation set of `CactusGroup n` in `FreeGroup (CactusInterval n)`. -/
@[expose] def cactusRelSet (n : ℕ) : Set (FreeGroup (CactusInterval n)) :=
  Set.ofPred (CactusRel n)

lemma cactusRelSet_def (n : ℕ) : cactusRelSet n = Set.ofPred (CactusRel n) := rfl

@[simp, grind =] lemma mem_cactusRelSet_iff (n : ℕ) (w : FreeGroup (CactusInterval n)) :
    w ∈ cactusRelSet n ↔ CactusRel n w := Iff.rfl

/-- The cactus group $J_n$ of degree $n$, defined as `PresentedGroup (cactusRelSet n)`. -/
@[expose] def CactusGroup (n : ℕ) : Type := PresentedGroup (cactusRelSet n)

namespace CactusGroup

/-- Group structure on `CactusGroup n` inherited from `PresentedGroup`. -/
instance instGroup {n : ℕ} : Group (CactusGroup n) :=
  inferInstanceAs (Group (PresentedGroup (cactusRelSet n)))

/-- Canonical generator $s_I \in J_n$ associated to a discrete interval $I = [p, q]$. -/
@[expose] def gen {n : ℕ} (I : CactusInterval n) : CactusGroup n :=
  PresentedGroup.of (rels := cactusRelSet n) I

lemma gen_def {n : ℕ} (I : CactusInterval n) :
    gen I = PresentedGroup.of (rels := cactusRelSet n) I := rfl

@[ext] lemma hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : CactusGroup n →* G}
    (h : ∀ I : CactusInterval n, φ (gen I) = ψ (gen I)) : φ = ψ :=
  PresentedGroup.ext (rels := cactusRelSet n) h

/-- Universal property of `CactusGroup n`: lifts any relation-preserving generator map to
`CactusGroup n →* G`. -/
@[expose] def lift {n : ℕ} {G : Type*} [Group G] (f : CactusInterval n → G)
    (h_invol : ∀ I, f I * f I = 1)
    (h_comm : ∀ I J, I.IsDisjoint J → f I * f J = f J * f I)
    (h_conj : ∀ I J (h : J ≤ I), f I * f J = f (I.conjInterval J h) * f I) :
    CactusGroup n →* G :=
  PresentedGroup.toGroup (rels := cactusRelSet n) (f := f) <| by
    rintro r (⟨I⟩ | ⟨I, J, h⟩ | ⟨I, J, h⟩)
    · simp [h_invol I]
    · simp [h_comm I J h]
    · simp [h_conj I J h]

@[simp, grind =] lemma lift_gen {n : ℕ} {G : Type*} [Group G] (f : CactusInterval n → G)
    (h_invol : ∀ I, f I * f I = 1)
    (h_comm : ∀ I J, I.IsDisjoint J → f I * f J = f J * f I)
    (h_conj : ∀ I J (h : J ≤ I), f I * f J = f (I.conjInterval J h) * f I)
    (I : CactusInterval n) :
    lift f h_invol h_comm h_conj (gen I) = f I := PresentedGroup.toGroup.of _

lemma closure_range_gen (n : ℕ) : Subgroup.closure (Set.range (gen (n := n))) = ⊤ :=
  PresentedGroup.closure_range_of (cactusRelSet n)

/-- `CactusGroup n` is finitely generated for every $n \in \mathbb{N}$. -/
instance instFG (n : ℕ) : Group.FG (CactusGroup n) :=
  Group.isMulFG_iff_finite.mpr ⟨Set.range gen, Set.finite_range _, closure_range_gen n⟩

@[simp, grind =] lemma gen_mul_gen_self {n : ℕ} (I : CactusInterval n) : gen I * gen I = 1 :=
  (map_mul (PresentedGroup.mk (cactusRelSet n)) _ _).symm.trans
    (PresentedGroup.one_of_mem (CactusRel.invol I))

@[simp, grind =] lemma gen_inv {n : ℕ} (I : CactusInterval n) : (gen I)⁻¹ = gen I :=
  inv_eq_of_mul_eq_one_right (gen_mul_gen_self I)

lemma gen_mul_comm_of_isDisjoint {n : ℕ} {I J : CactusInterval n} (h : I.IsDisjoint J) :
    gen I * gen J = gen J * gen I := presentedGroup_mk_mul_eq (CactusRel.comm I J h)

lemma gen_mul_eq_conj_mul_gen {n : ℕ} {I J : CactusInterval n} (h : J ≤ I) :
    gen I * gen J = gen (I.conjInterval J h) * gen I :=
  presentedGroup_mk_mul_eq (CactusRel.conj I J h)

lemma gen_conj_gen {n : ℕ} {I J : CactusInterval n} (h : J ≤ I) :
    gen I * gen J * gen I = gen (I.conjInterval J h) := by
  rw [gen_mul_eq_conj_mul_gen h, mul_assoc, gen_mul_gen_self, mul_one]

lemma gen_mul_partner_eq {n : ℕ} {I J : CactusInterval n} (h : I.IsCompatible J) :
    gen I * gen (I.partner J) = gen J * gen (J.partner I) := by
  rcases h with ⟨_, hd | hJI | hIJ⟩
  · rw [CactusInterval.partner_of_isDisjoint hd, CactusInterval.partner_of_isDisjoint hd.symm]
    exact gen_mul_comm_of_isDisjoint hd
  · rw [CactusInterval.partner_of_lt hJI, CactusInterval.partner_of_not_le (not_le_of_gt hJI),
      gen_mul_eq_conj_mul_gen (I.conjInterval_le hJI.le), CactusInterval.conjInterval_involutive]
  · rw [CactusInterval.partner_of_not_le (not_le_of_gt hIJ), CactusInterval.partner_of_lt hIJ,
      gen_mul_eq_conj_mul_gen (J.conjInterval_le hIJ.le), CactusInterval.conjInterval_involutive]

lemma gen_mul_eq_of_squareRel {n : ℕ} {I J I' J' : CactusInterval n}
    (h : I.SquareRel J I' J') : gen I * gen I' = gen J * gen J' := by
  rcases h with ⟨hc, rfl, rfl⟩; exact gen_mul_partner_eq hc

/-- Opposite corner $s_I s_{I.\mathrm{partner}\;J} \in J_n$ of the defining square at $1$. -/
@[expose] def squareCorner {n : ℕ} (I J : CactusInterval n) : CactusGroup n :=
  gen I * gen (I.partner J)

lemma squareCorner_def {n : ℕ} (I J : CactusInterval n) :
    squareCorner I J = gen I * gen (I.partner J) := rfl

lemma squareCorner_comm {n : ℕ} {I J : CactusInterval n} (h : I.IsCompatible J) :
    squareCorner I J = squareCorner J I := gen_mul_partner_eq h

/-- Group-level Genevois $3$-cube corner completion in `CactusGroup n`. -/
theorem exists_cube_corner {n : ℕ} {I₁ I₂ I₃ : CactusInterval n}
    (h₁₂ : I₁.IsCompatible I₂) (h₂₃ : I₂.IsCompatible I₃) (h₁₃ : I₁.IsCompatible I₃) :
    ∃ (K₁ K₂ K₃ : CactusInterval n) (w : CactusGroup n),
      squareCorner I₁ I₂ * gen K₃ = w ∧ squareCorner I₂ I₃ * gen K₁ = w ∧
      squareCorner I₁ I₃ * gen K₂ = w ∧
      CactusInterval.SquareRel (I₁.partner I₂) (I₁.partner I₃) K₃ K₂ ∧
      CactusInterval.SquareRel (I₂.partner I₁) (I₂.partner I₃) K₃ K₁ ∧
      CactusInterval.SquareRel (I₃.partner I₁) (I₃.partner I₂) K₂ K₁ := by
  obtain ⟨K₁, K₂, K₃, hf1, hf2, hf3⟩ := CactusInterval.exists_cube_corner h₁₂ h₂₃ h₁₃
  refine ⟨K₁, K₂, K₃, squareCorner I₁ I₂ * gen K₃, rfl, ?_, ?_, hf1, hf2, hf3⟩
  · calc squareCorner I₂ I₃ * gen K₁ = gen I₂ * (gen (I₂.partner I₃) * gen K₁) := by
            rw [squareCorner_def, mul_assoc]
      _ = gen I₂ * (gen (I₂.partner I₁) * gen K₃) := by rw [← gen_mul_eq_of_squareRel hf2]
      _ = squareCorner I₁ I₂ * gen K₃ := by rw [← mul_assoc, ← squareCorner_def,
            squareCorner_comm h₁₂.symm]
  · calc squareCorner I₁ I₃ * gen K₂ = gen I₁ * (gen (I₁.partner I₃) * gen K₂) := by
            rw [squareCorner_def, mul_assoc]
      _ = gen I₁ * (gen (I₁.partner I₂) * gen K₃) := by rw [← gen_mul_eq_of_squareRel hf1]
      _ = squareCorner I₁ I₂ * gen K₃ := by rw [← mul_assoc, ← squareCorner_def]

/-- Natural strand-permutation homomorphism `CactusGroup n →* Equiv.Perm (Fin n)` sending
`gen I ↦ I.reversalPerm`. -/
@[expose] def permHom {n : ℕ} : CactusGroup n →* Equiv.Perm (Fin n) :=
  lift CactusInterval.reversalPerm CactusInterval.reversalPerm_mul_self
    (fun _ _ h ↦ CactusInterval.reversalPerm_comm_of_isDisjoint h)
    (fun _ _ h ↦ by
      rw [← CactusInterval.reversalPerm_conj h, mul_assoc,
        CactusInterval.reversalPerm_mul_self, mul_one])

@[simp, grind =] lemma permHom_gen {n : ℕ} (I : CactusInterval n) :
    permHom (gen I) = I.reversalPerm := lift_gen _ _ _ _ I

private lemma swap_mem_range_permHom_of_lt {n : ℕ} :
    ∀ (d : ℕ) (a b : Fin n), a < b → b.val - a.val = d →
      Equiv.swap a b ∈ (permHom (n := n)).range := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hab hd
    by_cases h1 : b.val = a.val + 1
    · have hi : a.val + 1 < n := by have := b.isLt; omega
      have hb : (⟨a.val + 1, hi⟩ : Fin n) = b := Fin.ext h1.symm
      exact ⟨gen (CactusInterval.adjacent a hi), by
        rw [permHom_gen, CactusInterval.reversalPerm_adjacent, hb]⟩
    · have hlt : a.val + 1 < b.val := by have : a.val < b.val := hab; omega
      let c : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
      have hac : a < c := by change a.val < b.val - 1; omega
      have hcb : c < b := by change b.val - 1 < b.val; omega
      have hmem_ac := ih (c.val - a.val) (by change b.val - 1 - a.val < d; omega) a c hac rfl
      have hmem_cb := ih (b.val - c.val) (by change b.val - (b.val - 1) < d; omega) c b hcb rfl
      have hconj : Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
        apply Equiv.ext; intro x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
          simp_all [hac.ne, hac.ne', hcb.ne, hcb.ne', hab.ne, hab.ne']
      rw [hconj]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hmem_cb hmem_ac) hmem_cb

/-- The strand-permutation homomorphism `permHom` is surjective onto `Equiv.Perm (Fin n)`. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom (n := n)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with h | h
  · exact swap_mem_range_permHom_of_lt (b.val - a.val) a b h rfl
  · rw [Equiv.swap_comm]; exact swap_mem_range_permHom_of_lt (a.val - b.val) b a h rfl

/-- Every standard generator $s_I \in J_n$ is nontrivial. -/
theorem gen_ne_one {n : ℕ} (I : CactusInterval n) : gen I ≠ 1 := fun h ↦ by
  have hp := congr_arg permHom h; rw [permHom_gen, map_one] at hp; exact I.reversalPerm_ne_one hp

/-- Every standard generator $s_I \in J_n$ has exact order $2$. -/
theorem orderOf_gen {n : ℕ} (I : CactusInterval n) : orderOf (gen I) = 2 :=
  orderOf_eq_prime (by rw [sq, gen_mul_gen_self]) (gen_ne_one I)

/-- Distinct intervals represent distinct generators in `CactusGroup n`. -/
theorem gen_injective (n : ℕ) : Function.Injective (gen (n := n)) := fun _ _ h ↦
  CactusInterval.reversalPerm_injective (by simpa only [permHom_gen] using congr_arg permHom h)

end CactusGroup

/-- The pure cactus group $PJ_n$ of degree $n$, defined as `permHom.ker`. -/
@[expose] def PureCactusGroup (n : ℕ) : Subgroup (CactusGroup n) :=
  (CactusGroup.permHom (n := n)).ker

namespace PureCactusGroup
lemma pureCactusGroup_def (n : ℕ) : PureCactusGroup n = (CactusGroup.permHom (n := n)).ker := rfl

@[simp, grind =] lemma mem_iff {n : ℕ} {x : CactusGroup n} :
    x ∈ PureCactusGroup n ↔ CactusGroup.permHom x = 1 := Iff.rfl

/-- `PureCactusGroup n` is normal in `CactusGroup n`. -/
instance instNormal (n : ℕ) : (PureCactusGroup n).Normal :=
  (CactusGroup.permHom (n := n)).normal_ker

/-- Canonical isomorphism $J_n / PJ_n \cong S_n$. -/
@[expose] noncomputable def quotientEquivPerm (n : ℕ) :
    CactusGroup n ⧸ PureCactusGroup n ≃* Equiv.Perm (Fin n) :=
  QuotientGroup.quotientKerEquivOfSurjective CactusGroup.permHom (CactusGroup.permHom_surjective n)

@[simp, grind =] lemma quotientEquivPerm_apply_mk (n : ℕ) (x : CactusGroup n) :
    quotientEquivPerm n (QuotientGroup.mk x) = CactusGroup.permHom x := rfl

/-- The pure cactus group $PJ_n$ has exact index $n!$ inside $J_n$. -/
theorem index_eq_factorial (n : ℕ) : (PureCactusGroup n).index = Nat.factorial n := by
  rw [pureCactusGroup_def, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (CactusGroup.permHom_surjective n),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- `PureCactusGroup n` has finite index in `CactusGroup n`. -/
instance instFiniteIndex (n : ℕ) : (PureCactusGroup n).FiniteIndex :=
  ⟨by rw [index_eq_factorial]; exact Nat.factorial_ne_zero n⟩

lemma gen_notMem {n : ℕ} (I : CactusInterval n) : CactusGroup.gen I ∉ PureCactusGroup n := by
  rw [mem_iff, CactusGroup.permHom_gen]; exact I.reversalPerm_ne_one
end PureCactusGroup
end CactusGroupDef

/-! ### Standard 1-indexed presentation ($1 \le p < q \le n$) -/

section OneIndexedPresentation

/-- A $1$-indexed discrete interval $[p, q] \subseteq \{1, \dots, n\}$ with $1 \le p < q \le n$. -/
@[ext] structure CactusOneIndexedInterval (n : ℕ) where
  /-- Left $1$-indexed endpoint $p$. -/
  left : ℕ
  /-- Right $1$-indexed endpoint $q$. -/
  right : ℕ
  /-- Lower bound $1 \le p$. -/
  one_le_left : 1 ≤ left
  /-- Strict ordering $p < q$. -/
  lt : left < right
  /-- Upper bound $q \le n$. -/
  right_le : right ≤ n
  deriving DecidableEq

namespace CactusOneIndexedInterval
variable {n : ℕ}

lemma nontrivial_of_three_le (hn : 3 ≤ n) : Nontrivial (CactusOneIndexedInterval n) :=
  ⟨⟨1, 2, by omega, by omega, by omega⟩, ⟨1, 3, by omega, by omega, by omega⟩, fun h ↦ by
    have hr := congr_arg right h; simp at hr⟩

/-- Disjointness $[p, q] \cap [m, r] = \emptyset$ of $1$-indexed intervals. -/
@[expose] def IsDisjoint (I J : CactusOneIndexedInterval n) : Prop :=
  Disjoint (Finset.Icc I.left I.right) (Finset.Icc J.left J.right)

@[simp, grind =] lemma isDisjoint_iff (I J : CactusOneIndexedInterval n) :
    I.IsDisjoint J ↔ Disjoint (Finset.Icc I.left I.right) (Finset.Icc J.left J.right) := Iff.rfl

lemma exists_isDisjoint : ∃ (n : ℕ) (_ : Nontrivial (CactusOneIndexedInterval n))
    (I J : CactusOneIndexedInterval n), I.IsDisjoint J :=
  ⟨4, nontrivial_of_three_le (by decide), ⟨1, 2, by decide, by decide, by decide⟩,
    ⟨3, 4, by decide, by decide, by decide⟩, by rw [isDisjoint_iff]; decide⟩

lemma exists_not_isDisjoint : ∃ (n : ℕ) (_ : Nontrivial (CactusOneIndexedInterval n))
    (I J : CactusOneIndexedInterval n), I ≠ J ∧ ¬ I.IsDisjoint J :=
  ⟨3, nontrivial_of_three_le (by decide), ⟨1, 2, by decide, by decide, by decide⟩,
    ⟨2, 3, by decide, by decide, by decide⟩, by decide, by rw [isDisjoint_iff]; decide⟩

/-- Subinterval containment $[m, r] \subseteq [p, q]$ (`J` inside `I`). -/
@[expose] def IsSubinterval (J I : CactusOneIndexedInterval n) : Prop :=
  Finset.Icc J.left J.right ⊆ Finset.Icc I.left I.right

@[simp, grind =] lemma isSubinterval_iff (J I : CactusOneIndexedInterval n) :
    J.IsSubinterval I ↔ Finset.Icc J.left J.right ⊆ Finset.Icc I.left I.right := Iff.rfl

lemma isSubinterval_iff_le (J I : CactusOneIndexedInterval n) :
    J.IsSubinterval I ↔ I.left ≤ J.left ∧ J.right ≤ I.right := by
  rw [isSubinterval_iff, Finset.subset_iff]
  exact ⟨fun h ↦ ⟨(Finset.mem_Icc.mp (h (Finset.mem_Icc.mpr ⟨le_rfl, J.lt.le⟩))).1,
      (Finset.mem_Icc.mp (h (Finset.mem_Icc.mpr ⟨J.lt.le, le_rfl⟩))).2⟩,
    fun ⟨hl, hr⟩ _ hx ↦ Finset.mem_Icc.mpr
      ⟨hl.trans (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hr⟩⟩

lemma exists_isSubinterval : ∃ (n : ℕ) (_ : Nontrivial (CactusOneIndexedInterval n))
    (J I : CactusOneIndexedInterval n), J ≠ I ∧ J.IsSubinterval I :=
  ⟨3, nontrivial_of_three_le (by decide), ⟨1, 2, by decide, by decide, by decide⟩,
    ⟨1, 3, by decide, by decide, by decide⟩, by decide, by rw [isSubinterval_iff]; decide⟩

lemma exists_not_isSubinterval : ∃ (n : ℕ) (_ : Nontrivial (CactusOneIndexedInterval n))
    (J I : CactusOneIndexedInterval n), ¬ J.IsSubinterval I :=
  ⟨3, nontrivial_of_three_le (by decide), ⟨2, 3, by decide, by decide, by decide⟩,
    ⟨1, 2, by decide, by decide, by decide⟩, by rw [isSubinterval_iff]; decide⟩

/-- Reflection $[p + q - r, p + q - m]$ of a $1$-indexed subinterval $[m, r] \subseteq [p, q]$. -/
@[expose] def conjInterval (I J : CactusOneIndexedInterval n) (h : J.IsSubinterval I) :
    CactusOneIndexedInterval n where
  left := I.left + I.right - J.right
  right := I.left + I.right - J.left
  one_le_left := by obtain ⟨_, _⟩ := (isSubinterval_iff_le J I).mp h; have := I.one_le_left; omega
  lt := by obtain ⟨_, _⟩ := (isSubinterval_iff_le J I).mp h; have := J.lt; omega
  right_le := by obtain ⟨_, _⟩ := (isSubinterval_iff_le J I).mp h; have := I.right_le; omega

@[simp, grind =] lemma conjInterval_left (I J : CactusOneIndexedInterval n)
    (h : J.IsSubinterval I) : (I.conjInterval J h).left = I.left + I.right - J.right := rfl

@[simp, grind =] lemma conjInterval_right (I J : CactusOneIndexedInterval n)
    (h : J.IsSubinterval I) : (I.conjInterval J h).right = I.left + I.right - J.left := rfl

/-- Canonical bijection $(p, q) \mapsto (p - 1, q - 1)$ to `CactusInterval n`. -/
@[expose] def toCactusIntervalEquiv (n : ℕ) : CactusOneIndexedInterval n ≃ CactusInterval n where
  toFun I := CactusInterval.mkOfLt (I.left - 1) (I.right - 1)
    (by have := I.one_le_left; have := I.lt; omega)
    (by have := I.one_le_left; have := I.lt; have := I.right_le; omega)
  invFun J := ⟨J.left.val + 1, J.right.val + 1, by omega,
    Nat.add_lt_add_right J.lt 1, by have := J.right.isLt; omega⟩
  left_inv I := by have := I.one_le_left; have := I.lt; ext <;> simp <;> omega
  right_inv J := by apply CactusInterval.ext <;> apply Fin.ext <;> simp

@[simp, grind =] lemma toCactusIntervalEquiv_apply_left (n : ℕ) (I : CactusOneIndexedInterval n) :
    (toCactusIntervalEquiv n I).left.val = I.left - 1 := rfl

@[simp, grind =] lemma toCactusIntervalEquiv_apply_right (n : ℕ) (I : CactusOneIndexedInterval n) :
    (toCactusIntervalEquiv n I).right.val = I.right - 1 := rfl

@[simp, grind =] lemma toCactusIntervalEquiv_symm_apply_left (n : ℕ) (J : CactusInterval n) :
    ((toCactusIntervalEquiv n).symm J).left = J.left.val + 1 := rfl

@[simp, grind =] lemma toCactusIntervalEquiv_symm_apply_right (n : ℕ) (J : CactusInterval n) :
    ((toCactusIntervalEquiv n).symm J).right = J.right.val + 1 := rfl

lemma isDisjoint_iff_toCactusInterval (n : ℕ) (I J : CactusOneIndexedInterval n) :
    I.IsDisjoint J ↔ (toCactusIntervalEquiv n I).IsDisjoint (toCactusIntervalEquiv n J) := by
  rw [isDisjoint_iff, CactusInterval.isDisjoint_iff, Finset.disjoint_left]
  simp only [Finset.mem_Icc, Fin.lt_def, toCactusIntervalEquiv_apply_left,
    toCactusIntervalEquiv_apply_right]
  have := I.one_le_left; have := I.lt; have := J.one_le_left; have := J.lt
  refine ⟨fun h ↦ by
    by_contra hc; push Not at hc; have hm : max I.left J.left ≤ min I.right J.right := by omega
    exact h (a := max I.left J.left) ⟨le_max_left _ _, hm.trans (min_le_left _ _)⟩
      ⟨le_max_right _ _, hm.trans (min_le_right _ _)⟩, fun h x hxI hxJ ↦ by omega⟩

lemma isSubinterval_iff_toCactusInterval (n : ℕ) (J I : CactusOneIndexedInterval n) :
    J.IsSubinterval I ↔ toCactusIntervalEquiv n J ≤ toCactusIntervalEquiv n I := by
  rw [isSubinterval_iff_le, CactusInterval.le_iff]
  simp only [Fin.le_def, toCactusIntervalEquiv_apply_left, toCactusIntervalEquiv_apply_right]
  have := I.one_le_left; have := I.lt; have := J.one_le_left; have := J.lt; omega

lemma toCactusIntervalEquiv_conjInterval (n : ℕ) (I J : CactusOneIndexedInterval n)
    (h : J.IsSubinterval I) :
    toCactusIntervalEquiv n (I.conjInterval J h) =
      (toCactusIntervalEquiv n I).conjInterval (toCactusIntervalEquiv n J)
        ((isSubinterval_iff_toCactusInterval n J I).mp h) := by
  obtain ⟨hl, hr⟩ := (isSubinterval_iff_le J I).mp h
  have := I.one_le_left; have := I.lt; have := J.one_le_left; have := J.lt
  apply CactusInterval.ext <;> apply Fin.ext <;> simp <;> omega

end CactusOneIndexedInterval

/-- Defining relations of the $1$-indexed presentation of $J_n$. -/
inductive CactusOneIndexedRel (n : ℕ) : FreeGroup (CactusOneIndexedInterval n) → Prop
  | invol (I : CactusOneIndexedInterval n) :
      CactusOneIndexedRel n (FreeGroup.of I * FreeGroup.of I)
  | comm (I J : CactusOneIndexedInterval n) (h : I.IsDisjoint J) :
      CactusOneIndexedRel n ((FreeGroup.of I * FreeGroup.of J) *
        (FreeGroup.of J * FreeGroup.of I)⁻¹)
  | conj (I J : CactusOneIndexedInterval n) (h : J.IsSubinterval I) :
      CactusOneIndexedRel n ((FreeGroup.of I * FreeGroup.of J) *
        (FreeGroup.of (I.conjInterval J h) * FreeGroup.of I)⁻¹)

/-- Relation set of the $1$-indexed presentation of $J_n$. -/
@[expose] def cactusOneIndexedRelSet (n : ℕ) : Set (FreeGroup (CactusOneIndexedInterval n)) :=
  Set.ofPred (CactusOneIndexedRel n)

lemma cactusOneIndexedRelSet_def (n : ℕ) :
    cactusOneIndexedRelSet n = Set.ofPred (CactusOneIndexedRel n) := rfl

@[simp, grind =] lemma mem_cactusOneIndexedRelSet_iff (n : ℕ)
    (w : FreeGroup (CactusOneIndexedInterval n)) :
    w ∈ cactusOneIndexedRelSet n ↔ CactusOneIndexedRel n w := Iff.rfl

/-- The $1$-indexed presented cactus group $J_n$ on generators $s_{p,q}$ ($1 \le p < q \le n$). -/
@[expose] def CactusOneIndexedGroup (n : ℕ) : Type := PresentedGroup (cactusOneIndexedRelSet n)

namespace CactusOneIndexedGroup
/-- Group structure on `CactusOneIndexedGroup n`. -/
instance instGroup {n : ℕ} : Group (CactusOneIndexedGroup n) :=
  inferInstanceAs (Group (PresentedGroup (cactusOneIndexedRelSet n)))

/-- Generator $s_{p,q}$ of `CactusOneIndexedGroup n`. -/
@[expose] def gen {n : ℕ} (I : CactusOneIndexedInterval n) : CactusOneIndexedGroup n :=
  PresentedGroup.of (rels := cactusOneIndexedRelSet n) I

lemma gen_def {n : ℕ} (I : CactusOneIndexedInterval n) :
    gen I = PresentedGroup.of (rels := cactusOneIndexedRelSet n) I := rfl

@[ext] lemma hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : CactusOneIndexedGroup n →* G}
    (h : ∀ I : CactusOneIndexedInterval n, φ (gen I) = ψ (gen I)) : φ = ψ :=
  PresentedGroup.ext (rels := cactusOneIndexedRelSet n) h

/-- Universal homomorphism constructor for `CactusOneIndexedGroup n`. -/
@[expose] def lift {n : ℕ} {G : Type*} [Group G] (f : CactusOneIndexedInterval n → G)
    (h_invol : ∀ I, f I * f I = 1)
    (h_comm : ∀ I J, I.IsDisjoint J → f I * f J = f J * f I)
    (h_conj : ∀ I J (h : J.IsSubinterval I), f I * f J = f (I.conjInterval J h) * f I) :
    CactusOneIndexedGroup n →* G :=
  PresentedGroup.toGroup (rels := cactusOneIndexedRelSet n) (f := f) <| by
    rintro r (⟨I⟩ | ⟨I, J, h⟩ | ⟨I, J, h⟩)
    · simp [h_invol I]
    · simp [h_comm I J h]
    · simp [h_conj I J h]

@[simp, grind =] lemma lift_gen {n : ℕ} {G : Type*} [Group G] (f : CactusOneIndexedInterval n → G)
    (h_invol : ∀ I, f I * f I = 1)
    (h_comm : ∀ I J, I.IsDisjoint J → f I * f J = f J * f I)
    (h_conj : ∀ I J (h : J.IsSubinterval I), f I * f J = f (I.conjInterval J h) * f I)
    (I : CactusOneIndexedInterval n) :
    lift f h_invol h_comm h_conj (gen I) = f I := PresentedGroup.toGroup.of _

@[simp, grind =] lemma gen_mul_gen_self {n : ℕ} (I : CactusOneIndexedInterval n) :
    gen I * gen I = 1 :=
  (map_mul (PresentedGroup.mk (cactusOneIndexedRelSet n)) _ _).symm.trans
    (PresentedGroup.one_of_mem (CactusOneIndexedRel.invol I))

lemma gen_mul_comm_of_isDisjoint {n : ℕ} {I J : CactusOneIndexedInterval n} (h : I.IsDisjoint J) :
    gen I * gen J = gen J * gen I := presentedGroup_mk_mul_eq (CactusOneIndexedRel.comm I J h)

lemma gen_mul_eq_conj_mul_gen {n : ℕ} {I J : CactusOneIndexedInterval n} (h : J.IsSubinterval I) :
    gen I * gen J = gen (I.conjInterval J h) * gen I :=
  presentedGroup_mk_mul_eq (CactusOneIndexedRel.conj I J h)
end CactusOneIndexedGroup

/-- Forward homomorphism `CactusOneIndexedGroup n →* CactusGroup n`. -/
@[expose] def cactusOneIndexedToCactus (n : ℕ) : CactusOneIndexedGroup n →* CactusGroup n :=
  CactusOneIndexedGroup.lift
    (fun I ↦ CactusGroup.gen (CactusOneIndexedInterval.toCactusIntervalEquiv n I))
    (fun _ ↦ CactusGroup.gen_mul_gen_self _)
    (fun I J h ↦ CactusGroup.gen_mul_comm_of_isDisjoint
      ((CactusOneIndexedInterval.isDisjoint_iff_toCactusInterval n I J).mp h))
    (fun I J h ↦ by
      rw [CactusOneIndexedInterval.toCactusIntervalEquiv_conjInterval n I J h]
      exact CactusGroup.gen_mul_eq_conj_mul_gen
        ((CactusOneIndexedInterval.isSubinterval_iff_toCactusInterval n J I).mp h))

/-- Backward homomorphism `CactusGroup n →* CactusOneIndexedGroup n`. -/
@[expose] def cactusToOneIndexed (n : ℕ) : CactusGroup n →* CactusOneIndexedGroup n :=
  CactusGroup.lift
    (fun J ↦ CactusOneIndexedGroup.gen ((CactusOneIndexedInterval.toCactusIntervalEquiv n).symm J))
    (fun _ ↦ CactusOneIndexedGroup.gen_mul_gen_self _)
    (fun I J h ↦ CactusOneIndexedGroup.gen_mul_comm_of_isDisjoint
      ((CactusOneIndexedInterval.isDisjoint_iff_toCactusInterval n _ _).mpr (by simpa using h)))
    (fun I J h ↦ by
      let e := CactusOneIndexedInterval.toCactusIntervalEquiv n
      have hsub : (e.symm J).IsSubinterval (e.symm I) :=
        (CactusOneIndexedInterval.isSubinterval_iff_toCactusInterval n _ _).mpr
          (by simpa [e] using h)
      have hconj : e.symm (I.conjInterval J h) = (e.symm I).conjInterval (e.symm J) hsub := by
        apply e.injective
        rw [e.apply_symm_apply,
          CactusOneIndexedInterval.toCactusIntervalEquiv_conjInterval n _ _ hsub]
        apply CactusInterval.ext <;> apply Fin.ext <;> simp [e]
      rw [hconj]; exact CactusOneIndexedGroup.gen_mul_eq_conj_mul_gen hsub)

@[simp, grind =] lemma cactusOneIndexedToCactus_gen (n : ℕ) (I : CactusOneIndexedInterval n) :
    cactusOneIndexedToCactus n (CactusOneIndexedGroup.gen I) =
      CactusGroup.gen (CactusOneIndexedInterval.toCactusIntervalEquiv n I) :=
  CactusOneIndexedGroup.lift_gen _ _ _ _ I

@[simp, grind =] lemma cactusToOneIndexed_gen (n : ℕ) (J : CactusInterval n) :
    cactusToOneIndexed n (CactusGroup.gen J) =
      CactusOneIndexedGroup.gen ((CactusOneIndexedInterval.toCactusIntervalEquiv n).symm J) :=
  CactusGroup.lift_gen _ _ _ _ J

/-- Canonical multiplicative isomorphism `CactusOneIndexedGroup n ≃* CactusGroup n` shifting
generators by $(p, q) \mapsto (p - 1, q - 1)$. -/
@[expose] def cactusOneIndexedMulEquiv (n : ℕ) : CactusOneIndexedGroup n ≃* CactusGroup n where
  toFun := cactusOneIndexedToCactus n
  invFun := cactusToOneIndexed n
  left_inv x := DFunLike.congr_fun
    (show (cactusToOneIndexed n).comp (cactusOneIndexedToCactus n) = MonoidHom.id _ by
      ext I; simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
        cactusOneIndexedToCactus_gen, cactusToOneIndexed_gen, Equiv.symm_apply_apply]) x
  right_inv y := DFunLike.congr_fun
    (show (cactusOneIndexedToCactus n).comp (cactusToOneIndexed n) = MonoidHom.id _ by
      ext J; simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
        cactusToOneIndexed_gen, cactusOneIndexedToCactus_gen, Equiv.apply_symm_apply]) y
  map_mul' := (cactusOneIndexedToCactus n).map_mul

@[simp, grind =] lemma cactusOneIndexedMulEquiv_gen (n : ℕ) (I : CactusOneIndexedInterval n) :
    cactusOneIndexedMulEquiv n (CactusOneIndexedGroup.gen I) =
      CactusGroup.gen (CactusOneIndexedInterval.toCactusIntervalEquiv n I) :=
  cactusOneIndexedToCactus_gen n I

@[simp, grind =] lemma cactusOneIndexedMulEquiv_symm_gen (n : ℕ) (J : CactusInterval n) :
    (cactusOneIndexedMulEquiv n).symm (CactusGroup.gen J) =
      CactusOneIndexedGroup.gen ((CactusOneIndexedInterval.toCactusIntervalEquiv n).symm J) :=
  cactusToOneIndexed_gen n J

end OneIndexedPresentation

/-! ### Low-degree structural witnesses ($n \le 1$, $n = 2$, $n \ge 3$) -/

section LowDegreeWitnesses
namespace CactusGroup

/-- For $n \le 1$, `CactusGroup n` has no generators and is trivial (`Subsingleton`). -/
lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (CactusGroup n) := by
  have : IsEmpty (CactusInterval n) := CactusInterval.isEmpty_of_le_one hn
  refine ⟨fun x y ↦ ?_⟩
  have htop : (⊥ : Subgroup (CactusGroup n)) = ⊤ := by
    rw [← closure_range_gen n, Set.range_eq_empty _, Subgroup.closure_empty]
  have hx : x ∈ (⊥ : Subgroup (CactusGroup n)) := by rw [htop]; trivial
  have hy : y ∈ (⊥ : Subgroup (CactusGroup n)) := by rw [htop]; trivial
  rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]

/-- `CactusGroup 0` is trivial. -/
instance instSubsingletonZero : Subsingleton (CactusGroup 0) := subsingleton_of_le_one (by decide)

/-- `CactusGroup 1` is trivial. -/
instance instSubsingletonOne : Subsingleton (CactusGroup 1) := subsingleton_of_le_one (by decide)

/-- For $n \ge 2$, `CactusGroup n` is nontrivial (containing the order-$2$ generator $s_{0,1}$).
-/
lemma nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (CactusGroup n) :=
  ⟨⟨gen (CactusInterval.mkOfLt 0 1 (by omega) (by omega)), 1, gen_ne_one _⟩⟩

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Forward homomorphism `CactusGroup 2 →* Multiplicative (ZMod 2)`. -/
@[expose] def twoToZMod : CactusGroup 2 →* Multiplicative (ZMod 2) :=
  lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2))
    (fun _ ↦ by decide) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =] lemma twoToZMod_gen (I : CactusInterval 2) :
    twoToZMod (gen I) = Multiplicative.ofAdd (1 : ZMod 2) := lift_gen _ _ _ _ I

/-- Backward homomorphism `Multiplicative (ZMod 2) →* CactusGroup 2`. -/
@[expose] def zmodToTwo : Multiplicative (ZMod 2) →* CactusGroup 2 where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else gen (default : CactusInterval 2)
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd x) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy <;>
    simp [hx, hy, h11, gen_mul_gen_self]

/-- Canonical isomorphism `CactusGroup 2 ≃* Multiplicative (ZMod 2)`. -/
@[expose] def twoMulEquiv : CactusGroup 2 ≃* Multiplicative (ZMod 2) where
  toFun := twoToZMod
  invFun := zmodToTwo
  left_inv x := DFunLike.congr_fun
    (show zmodToTwo.comp twoToZMod = MonoidHom.id _ by
      ext I; rw [Subsingleton.elim I default]; simp [twoToZMod_gen, zmodToTwo]) x
  right_inv y := by
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy
    · have : y = Multiplicative.ofAdd (0 : ZMod 2) := by
        simpa using congr_arg Multiplicative.ofAdd hy
      subst this; simp [zmodToTwo]
    · have : y = Multiplicative.ofAdd (1 : ZMod 2) := by
        simpa using congr_arg Multiplicative.ofAdd hy
      subst this; simp [zmodToTwo, twoToZMod_gen]
  map_mul' := twoToZMod.map_mul

@[simp, grind =] lemma twoMulEquiv_gen (I : CactusInterval 2) :
    twoMulEquiv (gen I) = Multiplicative.ofAdd (1 : ZMod 2) := twoToZMod_gen I

lemma twoMulEquiv_symm_ofAdd_zero :
    twoMulEquiv.symm (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change zmodToTwo (Multiplicative.ofAdd (0 : ZMod 2)) = 1; simp [zmodToTwo]

@[simp, grind =] lemma twoMulEquiv_symm_ofAdd_one :
    twoMulEquiv.symm (Multiplicative.ofAdd (1 : ZMod 2)) = gen (default : CactusInterval 2) := by
  change zmodToTwo (Multiplicative.ofAdd (1 : ZMod 2)) = gen default; simp [zmodToTwo]

/-- `CactusGroup 2` has exact cardinality $2$. -/
theorem card_two : Nat.card (CactusGroup 2) = 2 := by
  rw [Nat.card_congr (twoMulEquiv.toEquiv.trans Multiplicative.toAdd),
    Nat.card_eq_fintype_card, ZMod.card]

/-- The pure cactus group `PureCactusGroup 2` is trivial. -/
theorem pureCactusGroup_two_eq_bot : PureCactusGroup 2 = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd (twoMulEquiv x)) with ha | ha
  · exact twoMulEquiv.injective (by simpa using congr_arg Multiplicative.ofAdd ha)
  · have hx' : x = gen (default : CactusInterval 2) :=
      twoMulEquiv.injective (by simpa using congr_arg Multiplicative.ofAdd ha)
    subst hx'; exact (PureCactusGroup.gen_notMem (default : CactusInterval 2) hx).elim

/-- For every $n \ge 3$, $s_{0,1}$ and $s_{1,2}$ do not commute in `CactusGroup n`. -/
theorem not_commute_of_three_le {n : ℕ} (hn : 3 ≤ n) : ∃ x y : CactusGroup n, x * y ≠ y * x := by
  let I : CactusInterval n := CactusInterval.mkOfLt 0 1 (by omega) (by omega)
  let J : CactusInterval n := CactusInterval.mkOfLt 1 2 (by omega) (by omega)
  refine ⟨gen I, gen J, fun h ↦ ?_⟩
  have hp := congr_arg (fun g ↦ permHom g ⟨0, by omega⟩) h
  have hl : (permHom (gen I * gen J) ⟨0, by omega⟩).val = 1 := by
    simp only [map_mul, permHom_gen, Equiv.Perm.mul_apply, CactusInterval.reversalPerm_apply]
    have h0J : (⟨0, by omega⟩ : Fin n) ∉ J := by rw [CactusInterval.mem_iff]; simp [J, Fin.le_def]
    rw [CactusInterval.reflect_of_not_mem h0J]; exact congr_arg Fin.val I.reflect_left
  have hr : (permHom (gen J * gen I) ⟨0, by omega⟩).val = 2 := by
    simp only [map_mul, permHom_gen, Equiv.Perm.mul_apply, CactusInterval.reversalPerm_apply]
    have h1 : I.reflect ⟨0, by omega⟩ = J.left := I.reflect_left.trans (Fin.ext rfl)
    rw [h1]; exact congr_arg Fin.val J.reflect_left
  have := congr_arg Fin.val hp; omega

/-- For every $n \ge 3$, `CactusGroup n` is non-abelian. -/
theorem not_isMulCommutative_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsMulCommutative (CactusGroup n) := fun hc ↦ by
  obtain ⟨x, y, hxy⟩ := not_commute_of_three_le hn; exact hxy (hc.is_comm.comm x y)

/-- In particular, `CactusGroup 3` is non-abelian. -/
theorem not_isMulCommutative_three : ¬ IsMulCommutative (CactusGroup 3) :=
  not_isMulCommutative_of_three_le (by decide)

end CactusGroup
end LowDegreeWitnesses

end PaperLib
