module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic-Increment Maps on $\mathbb{Z}$, Positive-Drift Orbits, and Crossing-Window Partitions

This module develops the general theory of periodic-increment maps $f(x) = x + s(x)$ on
$\mathbb{Z}$, where the increment function $s : \mathbb{Z} \to \mathbb{Z}$ is periodic with
positive integer period $L > 0$.

Equivariance under translation by integer multiples of $L$ induces a well-defined residue map
$\bar{f}(a) = a + s(\mathrm{val}(a))$ on $\mathbb{Z}/L\mathbb{Z}$, and $f$ is bijective on
$\mathbb{Z}$ if and only if $\bar{f}$ is bijective on $\mathbb{Z}/L\mathbb{Z}$. When every orbit
experiences a uniform positive drift $T > 0$ divisible by $L$, each point $x \in \mathbb{Z}$ admits
a unique positive return step $k(x) \in \mathbb{N}$ such that $f^{[k(x)]}(x) = x + T$, and every
orbit is unbounded forward (and backward when $f$ is bijective).

For any threshold $p \in \mathbb{Z}$ that is forward-invariant under $f$ (meaning
$p < x \Rightarrow p < f(x)$), the threshold-crossing set
$J_p = \{x \in \mathbb{Z} \mid x \le p < f(x)\}$ is finite, and the forward orbit segments
$W_T(x) = [f(x), f^{[2]}(x), \dots, f^{[k(f(x))]}(x)]$ indexed by $x \in J_p$ are duplicate-free,
pairwise disjoint, and partition the half-open integer interval $(p, p + T]$. In addition, each
residue class modulo $L$ occurs with exact multiplicity $T / L$ in $(p, p + T]$.

## Main declarations

- `PaperLib.Dynamics.periodicIncrementMap`, `PaperLib.Dynamics.IsPeriodicIncrement`,
  `PaperLib.Dynamics.periodicStepOfList`, `PaperLib.Dynamics.residueStepMap`: periodic-increment
  maps, periodicity predicates, list-generated periodic step functions, and induced residue maps on
  `ZMod L`.
- `PaperLib.Dynamics.periodicIncrementMap_add_mul`,
  `PaperLib.Dynamics.iterate_periodicIncrementMap_add_mul`,
  `PaperLib.Dynamics.bijective_periodicIncrementMap_iff_residueStepMap`,
  `PaperLib.Dynamics.periodicIncrementEquiv`: translation equivariance and the bijectivity
  equivalence with `residueStepMap`.
- `PaperLib.Dynamics.HasPositiveDriftDividing`,
  `PaperLib.Dynamics.hasPositiveDriftDividing_of_fin_cycles`,
  `PaperLib.Dynamics.hasPositiveDriftDividing_of_fin_return`, `PaperLib.Dynamics.returnStep_unique`,
  `PaperLib.Dynamics.orbitReturnStep`: positive-drift orbits, finite-residue sufficient criteria,
  unique return steps, and forward/backward orbit unboundedness.
- `PaperLib.Dynamics.IsThresholdInvariant`, `PaperLib.Dynamics.crossingSet`,
  `PaperLib.Dynamics.crossingWindow`, `PaperLib.Dynamics.finite_crossingSet`,
  `PaperLib.Dynamics.nodup_crossingWindow`, `PaperLib.Dynamics.mem_Ioc_of_mem_crossingWindow`,
  `PaperLib.Dynamics.disjoint_crossingWindow`,
  `PaperLib.Dynamics.existsUnique_crossingSet_mem_crossingWindow`,
  `PaperLib.Dynamics.biUnion_crossingWindow_eq_Ioc`,
  `PaperLib.Dynamics.sum_length_crossingWindow_eq`,
  `PaperLib.Dynamics.crossingWindow_partition_Ioc`:
  threshold-invariant crossing sets and the crossing-window partition of $(p, p + T]$.
- `PaperLib.Dynamics.card_filter_Ioc_zmod_eq`, `PaperLib.Dynamics.card_filter_Ioc_emod_eq`: exact
  residue equidistribution on $(p, p + T]$ modulo $L$.

## Source correspondence

- Section `\label{sec:periodic-increment-maps}`: `PaperLib.Dynamics.periodicIncrementMap`,
  `PaperLib.Dynamics.IsPeriodicIncrement`, `PaperLib.Dynamics.periodicStepOfList`,
  `PaperLib.Dynamics.residueStepMap`, `PaperLib.Dynamics.HasPositiveDriftDividing`,
  `PaperLib.Dynamics.orbitReturnStep`, `PaperLib.Dynamics.IsThresholdInvariant`,
  `PaperLib.Dynamics.crossingSet`, `PaperLib.Dynamics.crossingWindow`
- Definition `\label{def:periodic-increment-map}`: `PaperLib.Dynamics.periodicIncrementMap`,
  `PaperLib.Dynamics.periodicIncrementMap_def`, `PaperLib.Dynamics.IsPeriodicIncrement`,
  `PaperLib.Dynamics.isPeriodicIncrement_iff`, `PaperLib.Dynamics.periodicStepOfList`,
  `PaperLib.Dynamics.periodicStepOfList_def`, `PaperLib.Dynamics.residueStepMap`,
  `PaperLib.Dynamics.residueStepMap_def`
- Lemma `\label{lem:periodic-increment-equivariance}`:
  `PaperLib.Dynamics.isPeriodicIncrement_add_mul`,
  `PaperLib.Dynamics.isPeriodicIncrement_periodicStepOfList`,
  `PaperLib.Dynamics.periodicStepOfList_eq_getElem`,
  `PaperLib.Dynamics.exists_le_periodicStepOfList`,
  `PaperLib.Dynamics.exists_periodicStepOfList_le`,
  `PaperLib.Dynamics.periodicIncrementMap_add_mul`,
  `PaperLib.Dynamics.iterate_periodicIncrementMap_add_mul`
- Proposition `\label{prop:bijective-periodic-increment-iff}`:
  `PaperLib.Dynamics.bijective_periodicIncrementMap_iff_residueStepMap`,
  `PaperLib.Dynamics.periodicIncrementEquiv`, `PaperLib.Dynamics.periodicIncrementEquiv_apply`,
  `PaperLib.Dynamics.periodicIncrementEquiv_symm_add_mul`
- Definition `\label{def:positive-drift-return-step}`: `PaperLib.Dynamics.HasPositiveDriftDividing`,
  `PaperLib.Dynamics.hasPositiveDriftDividing_iff`, `PaperLib.Dynamics.orbitReturnStep`
- Proposition `\label{prop:positive-drift-return-step}`:
  `PaperLib.Dynamics.hasPositiveDriftDividing_of_fin_cycles`,
  `PaperLib.Dynamics.hasPositiveDriftDividing_of_fin_return`, `PaperLib.Dynamics.returnStep_unique`,
  `PaperLib.Dynamics.orbitReturnStep_pos`, `PaperLib.Dynamics.iterate_orbitReturnStep`,
  `PaperLib.Dynamics.orbitReturnStep_eq_of_iterate_eq`, `PaperLib.Dynamics.orbitReturnStep_add_mul`,
  `PaperLib.Dynamics.orbitReturnStep_apply`,
  `PaperLib.Dynamics.exists_lt_iterate_periodicIncrementMap`,
  `PaperLib.Dynamics.exists_iterate_symm_periodicIncrementEquiv_le`
- Definition `\label{def:threshold-invariant-crossing-window}`:
  `PaperLib.Dynamics.IsThresholdInvariant`, `PaperLib.Dynamics.isThresholdInvariant_iff`,
  `PaperLib.Dynamics.crossingSet`, `PaperLib.Dynamics.crossingSet_def`,
  `PaperLib.Dynamics.crossingWindow`, `PaperLib.Dynamics.crossingWindow_def`
- Theorem `\label{thm:crossing-window-partition}`: `PaperLib.Dynamics.isThresholdInvariant_add_mul`,
  `PaperLib.Dynamics.crossingSet_subset_Ioc_of_step_le`, `PaperLib.Dynamics.finite_crossingSet`,
  `PaperLib.Dynamics.nodup_crossingWindow`, `PaperLib.Dynamics.mem_Ioc_of_mem_crossingWindow`,
  `PaperLib.Dynamics.disjoint_crossingWindow`,
  `PaperLib.Dynamics.existsUnique_crossingSet_mem_crossingWindow`,
  `PaperLib.Dynamics.biUnion_crossingWindow_eq_Ioc`,
  `PaperLib.Dynamics.sum_length_crossingWindow_eq`,
  `PaperLib.Dynamics.crossingWindow_partition_Ioc`
- Proposition `\label{prop:residue-equidistribution-ioc}`:
  `PaperLib.Dynamics.card_filter_Ioc_zmod_eq`, `PaperLib.Dynamics.card_filter_Ioc_emod_eq`
- Example `\label{ex:periodic-increment-witnesses}`:
  `PaperLib.Dynamics.isPeriodicIncrement_const_one`,
  `PaperLib.Dynamics.bijective_periodicIncrementMap_const_one`,
  `PaperLib.Dynamics.hasPositiveDriftDividing_const_one`,
  `PaperLib.Dynamics.isThresholdInvariant_const_one`,
  `PaperLib.Dynamics.crossingSet_const_one_zero`,
  `PaperLib.Dynamics.crossingWindow_const_one_zero`,
  `PaperLib.Dynamics.not_bijective_periodicIncrementMap_even_step`,
  `PaperLib.Dynamics.not_isThresholdInvariant_const_neg_one`,
  `PaperLib.Dynamics.not_hasPositiveDriftDividing_const_neg_one`
-/

public section

namespace PaperLib.Dynamics

/-! ### Periodic-Increment Maps, List-Generated Steps, and Residue Bijectivity -/

section Basic

/-- The periodic-increment map $x \mapsto x + s(x)$ on $\mathbb{Z}$ determined by an increment
function $s : \mathbb{Z} \to \mathbb{Z}$. -/
def periodicIncrementMap (s : ℤ → ℤ) (x : ℤ) : ℤ :=
  x + s x

/-- Definitional unfolding of `PaperLib.Dynamics.periodicIncrementMap`. -/
lemma periodicIncrementMap_def (s : ℤ → ℤ) (x : ℤ) :
    periodicIncrementMap s x = x + s x := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.periodicIncrementMap`. -/
@[simp, grind =]
lemma periodicIncrementMap_apply (s : ℤ → ℤ) (x : ℤ) :
    periodicIncrementMap s x = x + s x := by
  rfl

/-- An increment function $s : \mathbb{Z} \to \mathbb{Z}$ is $L$-periodic if $L > 0$ and
$s(x + L) = s(x)$ for every $x \in \mathbb{Z}$. -/
def IsPeriodicIncrement (L : ℕ) (s : ℤ → ℤ) : Prop :=
  0 < L ∧ ∀ x : ℤ, s (x + L) = s x

/-- Definitional unfolding of `PaperLib.Dynamics.IsPeriodicIncrement`. -/
lemma isPeriodicIncrement_def (L : ℕ) (s : ℤ → ℤ) :
    IsPeriodicIncrement L s ↔ 0 < L ∧ ∀ x : ℤ, s (x + L) = s x :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsPeriodicIncrement`. -/
lemma isPeriodicIncrement_iff (L : ℕ) (s : ℤ → ℤ) :
    IsPeriodicIncrement L s ↔ 0 < L ∧ ∀ x : ℤ, s (x + L) = s x :=
  Iff.rfl

/-- For an $L$-periodic increment function $s$, shifting the input by any integer multiple $k L$
leaves $s$ unchanged. -/
lemma isPeriodicIncrement_add_mul {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    (k x : ℤ) : s (x + k * L) = s x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have hstep : x + ((n : ℤ) + 1) * L = (x + (n : ℤ) * L) + L := by ring
      rw [hstep, hs.2, ih]
  | pred n ih =>
      have hstep : (x + (-(n : ℤ) - 1) * L) + L = x + (-(n : ℤ)) * L := by ring
      have h1 := hs.2 (x + (-(n : ℤ) - 1) * L)
      rw [hstep] at h1
      rw [← h1, ih]

/-- For an $L$-periodic increment function $s$, $s(x)$ depends only on $x \bmod L$. -/
lemma isPeriodicIncrement_emod {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s) (x : ℤ) :
    s (x.emod L) = s x := by
  have h := isPeriodicIncrement_add_mul hs (x.ediv L) (x.emod L)
  have hdiv : x.emod L + x.ediv L * (L : ℤ) = x := by
    have h1 := Int.emod_add_mul_ediv x (L : ℤ)
    change x.emod (L : ℤ) + (L : ℤ) * x.ediv (L : ℤ) = x at h1
    linarith
  rw [hdiv] at h
  exact h.symm

/-- An $L$-periodic increment function $s : \mathbb{Z} \to \mathbb{Z}$ agrees on integers having
the same residue in `ZMod L`. -/
lemma isPeriodicIncrement_eq_of_zmod_eq {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    {x y : ℤ} (h : (x : ZMod L) = (y : ZMod L)) : s x = s y := by
  have hsub : ((x - y : ℤ) : ZMod L) = 0 := by push_cast; exact sub_eq_zero.mpr h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  rcases hsub with ⟨k, hk⟩
  have hxy : x = y + k * L := by linarith
  rw [hxy, isPeriodicIncrement_add_mul hs k y]

private lemma mem_image_fin_of_isPeriodicIncrement {L : ℕ} {s : ℤ → ℤ}
    (hs : IsPeriodicIncrement L s) (x : ℤ) :
    s x ∈ Finset.univ.image (fun i : Fin L ↦ s i.1) := by
  have hLne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs.1)
  have hmod_nonneg : 0 ≤ x.emod L := Int.emod_nonneg x hLne
  have hmod_lt : x.emod L < L := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hs.1)
  have htoNat_lt : (x.emod L).toNat < L := by omega
  have hcast : ((x.emod L).toNat : ℤ) = x.emod L := Int.toNat_of_nonneg hmod_nonneg
  rw [← isPeriodicIncrement_emod hs x, ← hcast]
  exact Finset.mem_image.mpr ⟨⟨(x.emod L).toNat, htoNat_lt⟩, Finset.mem_univ _, rfl⟩

/-- An $L$-periodic increment function is bounded above on $\mathbb{Z}$. -/
lemma exists_isPeriodicIncrement_le {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s) :
    ∃ M : ℤ, ∀ x : ℤ, s x ≤ M := by
  let vals : Finset ℤ := Finset.univ.image (fun i : Fin L ↦ s i.1)
  have hne : vals.Nonempty := ⟨s 0, mem_image_fin_of_isPeriodicIncrement hs 0⟩
  exact ⟨vals.max' hne, fun x ↦ Finset.le_max' vals _ (mem_image_fin_of_isPeriodicIncrement hs x)⟩

/-- An $L$-periodic increment function is bounded below on $\mathbb{Z}$. -/
lemma exists_le_isPeriodicIncrement {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s) :
    ∃ m : ℤ, ∀ x : ℤ, m ≤ s x := by
  let vals : Finset ℤ := Finset.univ.image (fun i : Fin L ↦ s i.1)
  have hne : vals.Nonempty := ⟨s 0, mem_image_fin_of_isPeriodicIncrement hs 0⟩
  exact ⟨vals.min' hne, fun x ↦ Finset.min'_le vals _ (mem_image_fin_of_isPeriodicIncrement hs x)⟩

/-- The periodic step function generated by a list $S$ of integers with phase shift $r \in
\mathbb{Z}$, returning the entry of $S$ at index $(x + r) \bmod |S|$ (or $0$ if $S$ is empty). -/
def periodicStepOfList (S : List ℤ) (r : ℤ) (x : ℤ) : ℤ :=
  S.getD ((x + r).emod S.length).toNat 0

/-- Definitional unfolding of `PaperLib.Dynamics.periodicStepOfList`. -/
lemma periodicStepOfList_def (S : List ℤ) (r : ℤ) (x : ℤ) :
    periodicStepOfList S r x = S.getD ((x + r).emod S.length).toNat 0 := by
  rfl

/-- For a nonempty list $S$, `PaperLib.Dynamics.periodicStepOfList` evaluates directly via list
indexing `S[...]`. -/
lemma periodicStepOfList_eq_getElem {S : List ℤ} (hS : 0 < S.length) (r : ℤ) (x : ℤ) :
    periodicStepOfList S r x =
      S[((x + r).emod S.length).toNat]'(by
        have hlt : (x + r).emod S.length < S.length :=
          Int.emod_lt_of_pos (x + r) (Nat.cast_pos.mpr hS)
        omega) := by
  have hlt : ((x + r).emod S.length).toNat < S.length := by
    have h1 : (x + r).emod S.length < S.length :=
      Int.emod_lt_of_pos (x + r) (Nat.cast_pos.mpr hS)
    omega
  simp [periodicStepOfList, List.getD_eq_getElem?_getD, hlt]

/-- Every nonempty list $S$ generates an $|S|$-periodic increment function via
`PaperLib.Dynamics.periodicStepOfList`. -/
lemma isPeriodicIncrement_periodicStepOfList {S : List ℤ} (hS : 0 < S.length) (r : ℤ) :
    IsPeriodicIncrement S.length (periodicStepOfList S r) := by
  refine ⟨hS, fun x ↦ ?_⟩
  simp only [periodicStepOfList]
  have hmod : ((x + (S.length : ℤ)) + r).emod S.length = (x + r).emod S.length := by
    have hrearr : x + (S.length : ℤ) + r = (x + r) + (S.length : ℤ) := by ring
    rw [hrearr]
    exact Int.add_emod_right (x + r) (S.length : ℤ)
  rw [hmod]

/-- The list-generated periodic step function `PaperLib.Dynamics.periodicStepOfList` is bounded
below on $\mathbb{Z}$. -/
lemma exists_le_periodicStepOfList (S : List ℤ) (r : ℤ) :
    ∃ m : ℤ, ∀ x : ℤ, m ≤ periodicStepOfList S r x := by
  by_cases hS : 0 < S.length
  · exact exists_le_isPeriodicIncrement (isPeriodicIncrement_periodicStepOfList hS r)
  · rcases List.eq_nil_of_length_eq_zero (by omega : S.length = 0) with rfl
    exact ⟨0, fun _ ↦ by simp [periodicStepOfList]⟩

/-- The list-generated periodic step function `PaperLib.Dynamics.periodicStepOfList` is bounded
above on $\mathbb{Z}$. -/
lemma exists_periodicStepOfList_le (S : List ℤ) (r : ℤ) :
    ∃ M : ℤ, ∀ x : ℤ, periodicStepOfList S r x ≤ M := by
  by_cases hS : 0 < S.length
  · exact exists_isPeriodicIncrement_le (isPeriodicIncrement_periodicStepOfList hS r)
  · rcases List.eq_nil_of_length_eq_zero (by omega : S.length = 0) with rfl
    exact ⟨0, fun _ ↦ by simp [periodicStepOfList]⟩

/-- The residue map $a \mapsto a + s(\mathrm{val}(a))$ on $\mathbb{Z}/L\mathbb{Z}$ induced by an
increment function $s : \mathbb{Z} \to \mathbb{Z}$. -/
def residueStepMap (L : ℕ) (s : ℤ → ℤ) (a : ZMod L) : ZMod L :=
  a + (s a.val : ZMod L)

/-- Definitional unfolding of `PaperLib.Dynamics.residueStepMap`. -/
lemma residueStepMap_def (L : ℕ) (s : ℤ → ℤ) (a : ZMod L) :
    residueStepMap L s a = a + (s a.val : ZMod L) := by
  rfl

/-- Evaluation of `PaperLib.Dynamics.residueStepMap`. -/
@[simp, grind =]
lemma residueStepMap_apply (L : ℕ) (s : ℤ → ℤ) (a : ZMod L) :
    residueStepMap L s a = a + (s a.val : ZMod L) := by
  rfl

/-- Under $L$-periodicity of $s$, the canonical projection $\mathbb{Z} \to \mathbb{Z}/L\mathbb{Z}$
semiconjugates `periodicIncrementMap s` to `residueStepMap L s`. -/
lemma intCast_periodicIncrementMap {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s) (x : ℤ) :
    ((periodicIncrementMap s x : ℤ) : ZMod L) = residueStepMap L s (x : ZMod L) := by
  have : NeZero L := ⟨Nat.ne_of_gt hs.1⟩
  have hseq : s ((x : ZMod L).val : ℤ) = s x := isPeriodicIncrement_eq_of_zmod_eq hs (by simp)
  simp only [periodicIncrementMap, residueStepMap, Int.cast_add]
  rw [hseq]

/-- Under $L$-periodicity of $s$, `periodicIncrementMap s` is equivariant with respect to
translation by integer multiples of $L$. -/
lemma periodicIncrementMap_add_mul {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    (k x : ℤ) : periodicIncrementMap s (x + k * L) = periodicIncrementMap s x + k * L := by
  simp only [periodicIncrementMap]
  rw [isPeriodicIncrement_add_mul hs k x]
  ring

/-- Under $L$-periodicity of $s$, every iterate `(periodicIncrementMap s)^[m]` is equivariant with
respect to translation by integer multiples of $L$. -/
lemma iterate_periodicIncrementMap_add_mul {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    (m : ℕ) (k x : ℤ) :
    (periodicIncrementMap s)^[m] (x + k * L) = (periodicIncrementMap s)^[m] x + k * L := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      simp only [Function.iterate_succ_apply]
      rw [periodicIncrementMap_add_mul hs k x, ih]

/-- Under $L$-periodicity of $s$, the periodic-increment map $f(x) = x + s(x)$ on $\mathbb{Z}$ is
bijective if and only if its induced residue map on $\mathbb{Z}/L\mathbb{Z}$ is bijective. -/
theorem bijective_periodicIncrementMap_iff_residueStepMap {L : ℕ} {s : ℤ → ℤ}
    (hs : IsPeriodicIncrement L s) :
    Function.Bijective (periodicIncrementMap s) ↔ Function.Bijective (residueStepMap L s) := by
  have : NeZero L := ⟨Nat.ne_of_gt hs.1⟩
  constructor
  · intro hbij
    refine Finite.injective_iff_bijective.mp fun a b hab ↦ ?_
    rcases ZMod.intCast_surjective a with ⟨x, rfl⟩
    rcases ZMod.intCast_surjective b with ⟨y, rfl⟩
    rw [← intCast_periodicIncrementMap hs x, ← intCast_periodicIncrementMap hs y] at hab
    have hsub : ((periodicIncrementMap s x - periodicIncrementMap s y : ℤ) : ZMod L) = 0 := by
      push_cast; exact sub_eq_zero.mpr hab
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
    rcases hsub with ⟨k, hk⟩
    have hfx : periodicIncrementMap s x = periodicIncrementMap s (y + k * L) := by
      rw [periodicIncrementMap_add_mul hs k y]; linarith
    rw [hbij.1 hfx]
    push_cast
    simp
  · intro hbij
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hres : residueStepMap L s (x : ZMod L) = residueStepMap L s (y : ZMod L) := by
        rw [← intCast_periodicIncrementMap hs x, ← intCast_periodicIncrementMap hs y, hxy]
      have hsxy : s x = s y := isPeriodicIncrement_eq_of_zmod_eq hs (hbij.1 hres)
      simp only [periodicIncrementMap] at hxy
      linarith
    · rcases hbij.2 (y : ZMod L) with ⟨a, ha⟩
      let x₀ : ℤ := (a.val : ℤ)
      have hfy : ((periodicIncrementMap s x₀ : ℤ) : ZMod L) = (y : ZMod L) := by
        rw [intCast_periodicIncrementMap hs x₀]
        simpa [x₀] using ha
      have hsub : ((y - periodicIncrementMap s x₀ : ℤ) : ZMod L) = 0 := by
        push_cast; exact sub_eq_zero.mpr hfy.symm
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
      rcases hsub with ⟨k, hk⟩
      exact ⟨x₀ + k * L, by rw [periodicIncrementMap_add_mul hs k x₀]; linarith⟩

/-- The bijection `ℤ ≃ ℤ` associated to a bijective periodic-increment map. -/
noncomputable def periodicIncrementEquiv {s : ℤ → ℤ}
    (hbij : Function.Bijective (periodicIncrementMap s)) : ℤ ≃ ℤ :=
  Equiv.ofBijective (periodicIncrementMap s) hbij

/-- Forward evaluation of `PaperLib.Dynamics.periodicIncrementEquiv`. -/
@[simp, grind =]
lemma periodicIncrementEquiv_apply {s : ℤ → ℤ}
    (hbij : Function.Bijective (periodicIncrementMap s)) (x : ℤ) :
    periodicIncrementEquiv hbij x = periodicIncrementMap s x := by
  rfl

/-- Under $L$-periodicity and bijectivity, the inverse of `periodicIncrementEquiv` is equivariant
with respect to translation by integer multiples of $L$. -/
lemma periodicIncrementEquiv_symm_add_mul {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    (hbij : Function.Bijective (periodicIncrementMap s)) (k x : ℤ) :
    (periodicIncrementEquiv hbij).symm (x + k * L) =
      (periodicIncrementEquiv hbij).symm x + k * L := by
  apply (periodicIncrementEquiv hbij).injective
  simp only [Equiv.apply_symm_apply, periodicIncrementEquiv_apply]
  rw [periodicIncrementMap_add_mul hs k ((periodicIncrementEquiv hbij).symm x)]
  have h := (periodicIncrementEquiv hbij).apply_symm_apply x
  simp only [periodicIncrementEquiv_apply] at h
  rw [h]

/-- Under $L$-periodicity and bijectivity, every iterate of `(periodicIncrementEquiv hbij).symm` is
equivariant with respect to translation by integer multiples of $L$. -/
lemma iterate_periodicIncrementEquiv_symm_add_mul {L : ℕ} {s : ℤ → ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (m : ℕ) (k x : ℤ) :
    ((periodicIncrementEquiv hbij).symm)^[m] (x + k * L) =
      ((periodicIncrementEquiv hbij).symm)^[m] x + k * L := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      simp only [Function.iterate_succ_apply]
      rw [periodicIncrementEquiv_symm_add_mul hs hbij k x, ih]

end Basic

/-! ### Positive-Drift Orbits and Unique Return Steps -/

section PositiveDrift

/-- A periodic-increment map $f(x) = x + s(x)$ has positive drift $T$ divisible by $L$ if
$0 < T$, $L \mid T$, and every $x \in \mathbb{Z}$ returns to $x + T$ after some positive number of
iterates. -/
def HasPositiveDriftDividing (L : ℕ) (s : ℤ → ℤ) (T : ℤ) : Prop :=
  0 < T ∧ (L : ℤ) ∣ T ∧ ∀ x : ℤ, ∃ k : ℕ, 0 < k ∧ (periodicIncrementMap s)^[k] x = x + T

/-- Definitional unfolding of `PaperLib.Dynamics.HasPositiveDriftDividing`. -/
lemma hasPositiveDriftDividing_def (L : ℕ) (s : ℤ → ℤ) (T : ℤ) :
    HasPositiveDriftDividing L s T ↔
      0 < T ∧ (L : ℤ) ∣ T ∧
        ∀ x : ℤ, ∃ k : ℕ, 0 < k ∧ (periodicIncrementMap s)^[k] x = x + T :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.HasPositiveDriftDividing`. -/
lemma hasPositiveDriftDividing_iff (L : ℕ) (s : ℤ → ℤ) (T : ℤ) :
    HasPositiveDriftDividing L s T ↔
      0 < T ∧ (L : ℤ) ∣ T ∧
        ∀ x : ℤ, ∃ k : ℕ, 0 < k ∧ (periodicIncrementMap s)^[k] x = x + T :=
  Iff.rfl

private lemma iterate_mul_eq_add_mul_of_dvd {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s)
    {x Δ : ℤ} {c : ℕ} (hΔ : (L : ℤ) ∣ Δ) (hstep : (periodicIncrementMap s)^[c] x = x + Δ)
    (q : ℕ) : (periodicIncrementMap s)^[q * c] x = x + (q : ℤ) * Δ := by
  rcases hΔ with ⟨r, rfl⟩
  induction q with
  | zero => simp
  | succ q ih =>
      have hmul : (q + 1) * c = c + q * c := by ring
      rw [hmul, Function.iterate_add_apply, ih]
      have heq : x + (q : ℤ) * ((L : ℤ) * r) = x + ((q : ℤ) * r) * (L : ℤ) := by ring
      rw [heq, iterate_periodicIncrementMap_add_mul hs c ((q : ℤ) * r) x, hstep]
      push_cast
      ring

private lemma iterate_mul_fix {f : ℤ → ℤ} {y : ℤ} {d : ℕ} (hfix : f^[d] y = y) (m : ℕ) :
    f^[m * d] y = y := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm : (m + 1) * d = d + m * d := by ring
      rw [hm, Function.iterate_add_apply, ih, hfix]

/-- Sufficient finite-residue criterion for `PaperLib.Dynamics.HasPositiveDriftDividing`: if every
residue representative $i \in \{0, \dots, L - 1\}$ admits a positive iterate returning to $i + T$,
then every integer $x \in \mathbb{Z}$ does so. -/
theorem hasPositiveDriftDividing_of_fin_return {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hT : 0 < T) (hdvd : (L : ℤ) ∣ T)
    (hfin : ∀ i : Fin L, ∃ k : ℕ, 0 < k ∧ (periodicIncrementMap s)^[k] (i.1 : ℤ) = i.1 + T) :
    HasPositiveDriftDividing L s T := by
  refine ⟨hT, hdvd, fun x ↦ ?_⟩
  have hLne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs.1)
  have hmod_nonneg : 0 ≤ x.emod L := Int.emod_nonneg x hLne
  have hmod_lt : x.emod L < L := Int.emod_lt_of_pos x (Nat.cast_pos.mpr hs.1)
  rcases hfin ⟨(x.emod L).toNat, by omega⟩ with ⟨k, hkpos, hk⟩
  refine ⟨k, hkpos, ?_⟩
  have hcast : ((x.emod L).toNat : ℤ) = x.emod L := Int.toNat_of_nonneg hmod_nonneg
  have hx : x = ((x.emod L).toNat : ℤ) + x.ediv L * (L : ℤ) := by
    have h1 := Int.emod_add_mul_ediv x (L : ℤ)
    change x.emod (L : ℤ) + (L : ℤ) * x.ediv (L : ℤ) = x at h1
    linarith
  rw [hx, iterate_periodicIncrementMap_add_mul hs k (x.ediv L) ((x.emod L).toNat : ℤ), hk]
  ring

/-- Sufficient finite-residue cycle criterion for `PaperLib.Dynamics.HasPositiveDriftDividing`: if
$0 < T$, $L \mid T$, and each residue representative $i \in \{0, \dots, L - 1\}$ shifts by a
positive divisor $\Delta \mid T$ with $L \mid \Delta$ after $c > 0$ iterates, then
`HasPositiveDriftDividing L s T` holds. -/
theorem hasPositiveDriftDividing_of_fin_cycles {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hT : 0 < T) (hdvd : (L : ℤ) ∣ T)
    (hfin : ∀ i : Fin L, ∃ (c : ℕ) (Δ : ℤ),
      0 < c ∧ 0 < Δ ∧ (L : ℤ) ∣ Δ ∧ Δ ∣ T ∧
        (periodicIncrementMap s)^[c] (i.1 : ℤ) = (i.1 : ℤ) + Δ) :
    HasPositiveDriftDividing L s T := by
  refine hasPositiveDriftDividing_of_fin_return hs hT hdvd fun i ↦ ?_
  rcases hfin i with ⟨c, Δ, hcpos, hΔpos, hLΔ, ⟨q, hq⟩, hstep⟩
  have hqpos : 0 < q := by nlinarith
  refine ⟨q.toNat * c, Nat.mul_pos (by omega) hcpos, ?_⟩
  rw [iterate_mul_eq_add_mul_of_dvd hs hLΔ hstep q.toNat, Int.toNat_of_nonneg (by omega)]
  linarith

/-- Uniqueness of the positive return step for a periodic-increment map with positive drift $T$
divisible by $L$: if $f^{[k_1]}(x) = x + T$ and $f^{[k_2]}(x) = x + T$ with $k_1, k_2 > 0$, then
$k_1 = k_2$. -/
theorem returnStep_unique {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) {x : ℤ} {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : (periodicIncrementMap s)^[k₁] x = x + T)
    (h₂ : (periodicIncrementMap s)^[k₂] x = x + T) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk₂ hk₁ h₂ h₁ (Ne.symm hne) (by omega)
  let d : ℕ := k₂ - k₁
  have hsplit : k₂ = d + k₁ := by omega
  have hfix : (periodicIncrementMap s)^[d] (x + T) = x + T := by
    calc (periodicIncrementMap s)^[d] (x + T)
        = (periodicIncrementMap s)^[d] ((periodicIncrementMap s)^[k₁] x) := by rw [h₁]
      _ = (periodicIncrementMap s)^[d + k₁] x := by rw [← Function.iterate_add_apply]
      _ = (periodicIncrementMap s)^[k₂] x := by rw [← hsplit]
      _ = x + T := h₂
  rcases hdrift.2.1 with ⟨r, hr⟩
  have hstep_xT : (periodicIncrementMap s)^[k₁] (x + T) = (x + T) + T := by
    have hre : x + T = x + r * (L : ℤ) := by linarith
    rw [hre, iterate_periodicIncrementMap_add_mul hs k₁ r x, h₁]; ring
  have h1 := iterate_mul_fix hfix k₁
  have h2 := iterate_mul_eq_add_mul_of_dvd hs hdrift.2.1 hstep_xT d
  rw [Nat.mul_comm k₁ d, h2] at h1
  have hTpos : 0 < T := hdrift.1
  have hdpos' : (0 : ℤ) < (d : ℤ) := by omega
  nlinarith

/-- The unique positive return step $k(x) \in \mathbb{N}$ such that $f^{[k(x)]}(x) = x + T$ when
such a positive return step exists (and $0$ otherwise). -/
noncomputable def orbitReturnStep (s : ℤ → ℤ) (T : ℤ) (x : ℤ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 0 < k ∧ (periodicIncrementMap s)^[k] x = x + T
    then Classical.choose h else 0

/-- Under `HasPositiveDriftDividing L s T`, `orbitReturnStep s T x` is strictly positive. -/
lemma orbitReturnStep_pos {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    0 < orbitReturnStep s T x := by
  classical
  have h := hdrift.2.2 x
  simp only [orbitReturnStep, h, ↓reduceDIte]
  exact (Classical.choose_spec h).1

/-- Under `HasPositiveDriftDividing L s T`, iterating `periodicIncrementMap s` by
`orbitReturnStep s T x` shifts $x$ by $T$. -/
lemma iterate_orbitReturnStep {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    (periodicIncrementMap s)^[orbitReturnStep s T x] x = x + T := by
  classical
  have h := hdrift.2.2 x
  simp only [orbitReturnStep, h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

/-- Characterization of `orbitReturnStep`: any positive $k$ satisfying $f^{[k]}(x) = x + T$ equals
`orbitReturnStep s T x`. -/
lemma orbitReturnStep_eq_of_iterate_eq {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) {x : ℤ} {k : ℕ}
    (hk : 0 < k) (hiter : (periodicIncrementMap s)^[k] x = x + T) :
    orbitReturnStep s T x = k :=
  returnStep_unique hs hdrift (orbitReturnStep_pos hdrift x) hk
    (iterate_orbitReturnStep hdrift x) hiter

/-- `orbitReturnStep` is invariant under shifting the base point by any integer multiple of $L$. -/
lemma orbitReturnStep_add_mul {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) (k x : ℤ) :
    orbitReturnStep s T (x + k * L) = orbitReturnStep s T x := by
  refine orbitReturnStep_eq_of_iterate_eq hs hdrift (orbitReturnStep_pos hdrift x) ?_
  rw [iterate_periodicIncrementMap_add_mul hs (orbitReturnStep s T x) k x,
    iterate_orbitReturnStep hdrift x]
  ring

/-- `orbitReturnStep` is invariant along forward orbits of `periodicIncrementMap s`. -/
lemma orbitReturnStep_apply {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    orbitReturnStep s T (periodicIncrementMap s x) = orbitReturnStep s T x := by
  refine orbitReturnStep_eq_of_iterate_eq hs hdrift (orbitReturnStep_pos hdrift x) ?_
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    iterate_orbitReturnStep hdrift x]
  rcases hdrift.2.1 with ⟨r, hr⟩
  have hre : x + T = x + r * (L : ℤ) := by linarith
  rw [hre, periodicIncrementMap_add_mul hs r x]
  linarith

/-- Forward orbit unboundedness: under `HasPositiveDriftDividing L s T`, the forward orbit of any
$x \in \mathbb{Z}$ exceeds every integer bound $B$. -/
theorem exists_lt_iterate_periodicIncrementMap {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) (x B : ℤ) :
    ∃ m : ℕ, B < (periodicIncrementMap s)^[m] x := by
  let q : ℕ := (max (B - x) 0 + 1).toNat
  refine ⟨q * orbitReturnStep s T x, ?_⟩
  rw [iterate_mul_eq_add_mul_of_dvd hs hdrift.2.1 (iterate_orbitReturnStep hdrift x) q]
  have hq : (q : ℤ) = max (B - x) 0 + 1 := Int.toNat_of_nonneg (by omega)
  have hT : 1 ≤ T := by linarith [hdrift.1]
  have hq_pos : 0 < (q : ℤ) := by omega
  nlinarith [le_max_left (B - x) 0]

private lemma iterate_symm_apply_iterate (e : ℤ ≃ ℤ) (n : ℕ) (z : ℤ) :
    e.symm^[n] (e^[n] z) = z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.symm_apply_apply]

private lemma iterate_apply_iterate_symm (e : ℤ ≃ ℤ) (n : ℕ) (z : ℤ) :
    e^[n] (e.symm^[n] z) = z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]

/-- Backward orbit unboundedness: under bijectivity and `HasPositiveDriftDividing L s T`, the
backward orbit of any $x \in \mathbb{Z}$ eventually drops to or below every integer bound $B$. -/
theorem exists_iterate_symm_periodicIncrementEquiv_le {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (hdrift : HasPositiveDriftDividing L s T) (x B : ℤ) :
    ∃ m : ℕ, ((periodicIncrementEquiv hbij).symm)^[m] x ≤ B := by
  let e := periodicIncrementEquiv hbij
  let k : ℕ := orbitReturnStep s T x
  rcases hdrift.2.1 with ⟨r, hr⟩
  have hsymm_x : e.symm^[k] (x + T) = x := by
    have hek : e^[k] x = x + T := iterate_orbitReturnStep hdrift x
    rw [← hek, iterate_symm_apply_iterate]
  have hx' : e.symm^[k] x = x - T := by
    have hre : x + T = x + r * (L : ℤ) := by linarith
    rw [hre, iterate_periodicIncrementEquiv_symm_add_mul hs hbij k r x] at hsymm_x
    linarith
  have hsymm_mul : ∀ q : ℕ, e.symm^[q * k] x = x - (q : ℤ) * T := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        have hm : (q + 1) * k = k + q * k := by ring
        rw [hm, Function.iterate_add_apply, ih]
        have hre : x - (q : ℤ) * T = x + (-(q : ℤ) * r) * (L : ℤ) := by rw [hr]; ring
        rw [hre, iterate_periodicIncrementEquiv_symm_add_mul hs hbij k (-(q : ℤ) * r) x, hx']
        push_cast
        rw [hr]
        ring
  let q : ℕ := (max (x - B) 0).toNat
  refine ⟨q * k, ?_⟩
  rw [hsymm_mul q]
  have hq : (q : ℤ) = max (x - B) 0 := Int.toNat_of_nonneg (by omega)
  have hT : 1 ≤ T := by linarith [hdrift.1]
  have hq_nonneg : 0 ≤ (q : ℤ) := by omega
  nlinarith [le_max_left (x - B) 0]

end PositiveDrift

/-! ### Threshold Invariance, Crossing Sets, and Crossing-Window Partitions -/

section CrossingWindow

/-- A threshold $p \in \mathbb{Z}$ is forward-invariant under $f : \mathbb{Z} \to \mathbb{Z}$ if
$p < x$ implies $p < f(x)$ for every $x \in \mathbb{Z}$. -/
def IsThresholdInvariant (f : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ x : ℤ, p < x → p < f x

/-- Definitional unfolding of `PaperLib.Dynamics.IsThresholdInvariant`. -/
lemma isThresholdInvariant_def (f : ℤ → ℤ) (p : ℤ) :
    IsThresholdInvariant f p ↔ ∀ x : ℤ, p < x → p < f x :=
  Iff.rfl

/-- Characterization of `PaperLib.Dynamics.IsThresholdInvariant`. -/
lemma isThresholdInvariant_iff (f : ℤ → ℤ) (p : ℤ) :
    IsThresholdInvariant f p ↔ ∀ x : ℤ, p < x → p < f x :=
  Iff.rfl

/-- Forward invariance of a threshold persists under every iterate $f^{[m]}$. -/
lemma isThresholdInvariant_iterate {f : ℤ → ℤ} {p : ℤ} (hinv : IsThresholdInvariant f p)
    (m : ℕ) {x : ℤ} (hx : p < x) : p < f^[m] x := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Function.iterate_succ_apply']; exact hinv _ ih

/-- Under $L$-periodicity of $s$, threshold invariance at $p$ transfers to $p + T$ whenever
$L \mid T$. -/
lemma isThresholdInvariant_add_mul {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hinv : IsThresholdInvariant (periodicIncrementMap s) p)
    (hdvd : (L : ℤ) ∣ T) :
    IsThresholdInvariant (periodicIncrementMap s) (p + T) := by
  rcases hdvd with ⟨r, rfl⟩
  intro x hx
  have hf := hinv (x + (-r) * (L : ℤ)) (by linarith)
  rw [periodicIncrementMap_add_mul hs (-r) x] at hf
  linarith

/-- The threshold-crossing set $J_p(f) = \{x \in \mathbb{Z} \mid x \le p < f(x)\}$ of integers
that jump strictly above $p$ in a single step of $f$. -/
def crossingSet (f : ℤ → ℤ) (p : ℤ) : Set ℤ :=
  {x : ℤ | x ≤ p ∧ p < f x}

/-- Definitional unfolding of `PaperLib.Dynamics.crossingSet`. -/
lemma crossingSet_def (f : ℤ → ℤ) (p : ℤ) :
    crossingSet f p = {x : ℤ | x ≤ p ∧ p < f x} := by
  rfl

/-- Membership in `PaperLib.Dynamics.crossingSet`. -/
@[simp, grind =]
lemma mem_crossingSet_iff (f : ℤ → ℤ) (p x : ℤ) :
    x ∈ crossingSet f p ↔ x ≤ p ∧ p < f x :=
  Iff.rfl

/-- Explicit interval bound on `crossingSet`: if $s(x) \le M$ for all $x \in \mathbb{Z}$, then
every $x \in \mathrm{crossingSet}(f, p)$ satisfies $p - M < x \le p$. -/
lemma crossingSet_subset_Ioc_of_step_le {s : ℤ → ℤ} {p M : ℤ}
    (hM : ∀ x : ℤ, s x ≤ M) {x : ℤ} (hx : x ∈ crossingSet (periodicIncrementMap s) p) :
    p - M < x ∧ x ≤ p := by
  rcases hx with ⟨hxp, hfx⟩
  simp only [periodicIncrementMap] at hfx
  exact ⟨by linarith [hM x], hxp⟩

/-- For any $L$-periodic increment function $s$ and threshold $p$, the crossing set
`crossingSet (periodicIncrementMap s) p` is finite. -/
theorem finite_crossingSet {L : ℕ} {s : ℤ → ℤ} (hs : IsPeriodicIncrement L s) (p : ℤ) :
    Set.Finite (crossingSet (periodicIncrementMap s) p) := by
  rcases exists_isPeriodicIncrement_le hs with ⟨M, hM⟩
  refine (Finset.Ioc (p - M) p).finite_toSet.subset fun x hx ↦ ?_
  exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr (crossingSet_subset_Ioc_of_step_le hM hx))

/-- The forward crossing window
$W_T(x) = [f(x), f^{[2]}(x), \dots, f^{[k(f(x))]}(x)]$ starting at $f(x)$ and running for
`orbitReturnStep s T (f x)` steps. -/
noncomputable def crossingWindow (s : ℤ → ℤ) (T : ℤ) (x : ℤ) : List ℤ :=
  List.ofFn (fun j : Fin (orbitReturnStep s T (periodicIncrementMap s x)) ↦
    (periodicIncrementMap s)^[j.1 + 1] x)

/-- Definitional unfolding of `PaperLib.Dynamics.crossingWindow`. -/
lemma crossingWindow_def (s : ℤ → ℤ) (T : ℤ) (x : ℤ) :
    crossingWindow s T x =
      List.ofFn (fun j : Fin (orbitReturnStep s T (periodicIncrementMap s x)) ↦
        (periodicIncrementMap s)^[j.1 + 1] x) := by
  rfl

/-- The length of `crossingWindow s T x` equals `orbitReturnStep s T (periodicIncrementMap s x)`. -/
@[simp, grind =]
lemma length_crossingWindow (s : ℤ → ℤ) (T : ℤ) (x : ℤ) :
    (crossingWindow s T x).length = orbitReturnStep s T (periodicIncrementMap s x) := by
  simp [crossingWindow]

/-- Indexing into `crossingWindow s T x` yields the `(i + 1)`-st iterate of $x$. -/
@[simp, grind =]
lemma crossingWindow_getElem (s : ℤ → ℤ) (T : ℤ) (x : ℤ) (i : ℕ)
    (hi : i < (crossingWindow s T x).length) :
    (crossingWindow s T x)[i]'hi = (periodicIncrementMap s)^[i + 1] x := by
  simp [crossingWindow]

/-- Membership in `crossingWindow s T x` characterizes iterates $f^{[j + 1]}(x)$ for
$j < \mathrm{orbitReturnStep}(s, T, f(x))$. -/
lemma mem_crossingWindow_iff (s : ℤ → ℤ) (T : ℤ) (x z : ℤ) :
    z ∈ crossingWindow s T x ↔
      ∃ j : ℕ, j < orbitReturnStep s T (periodicIncrementMap s x) ∧
        (periodicIncrementMap s)^[j + 1] x = z := by
  simp only [crossingWindow, List.mem_ofFn]
  exact ⟨fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩⟩

/-- Under `HasPositiveDriftDividing L s T`, every crossing window `crossingWindow s T x` is
nonempty. -/
lemma crossingWindow_ne_nil {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    crossingWindow s T x ≠ [] := by
  intro hnil
  have hlen : (crossingWindow s T x).length = 0 := by simp [hnil]
  rw [length_crossingWindow] at hlen
  exact Nat.ne_of_gt (orbitReturnStep_pos hdrift (periodicIncrementMap s x)) hlen

/-- The first element of `crossingWindow s T x` is `periodicIncrementMap s x`. -/
lemma crossingWindow_head {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    (crossingWindow s T x).head (crossingWindow_ne_nil hdrift x) =
      periodicIncrementMap s x := by
  have hpos : 0 < (crossingWindow s T x).length := by
    rw [length_crossingWindow]
    exact orbitReturnStep_pos hdrift (periodicIncrementMap s x)
  rw [List.head_eq_getElem_zero, crossingWindow_getElem s T x 0 hpos]
  simp

/-- Applying `periodicIncrementMap s` to the last element of `crossingWindow s T x` yields
`periodicIncrementMap s x + T`. -/
lemma crossingWindow_getLast_step {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    periodicIncrementMap s ((crossingWindow s T x).getLast (crossingWindow_ne_nil hdrift x)) =
      periodicIncrementMap s x + T := by
  have hpos : 0 < orbitReturnStep s T (periodicIncrementMap s x) :=
    orbitReturnStep_pos hdrift (periodicIncrementMap s x)
  rw [List.getLast_eq_getElem, crossingWindow_getElem]
  have hidx : (crossingWindow s T x).length - 1 + 1 =
      orbitReturnStep s T (periodicIncrementMap s x) := by rw [length_crossingWindow]; omega
  rw [hidx]
  have hstep : periodicIncrementMap s
      ((periodicIncrementMap s)^[orbitReturnStep s T (periodicIncrementMap s x)] x) =
      (periodicIncrementMap s)^[orbitReturnStep s T (periodicIncrementMap s x) + 1] x :=
    (Function.iterate_succ_apply' (periodicIncrementMap s) _ x).symm
  rw [hstep, Function.iterate_succ_apply]
  exact iterate_orbitReturnStep hdrift (periodicIncrementMap s x)

private lemma le_add_of_iterate_le_add {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hinv : IsThresholdInvariant (periodicIncrementMap s) p)
    (hdvd : (L : ℤ) ∣ T) {y : ℤ} {m : ℕ}
    (hym : (periodicIncrementMap s)^[m] y ≤ p + T) : y ≤ p + T := by
  by_contra hgt
  push Not at hgt
  have hlt := isThresholdInvariant_iterate (isThresholdInvariant_add_mul hs hinv hdvd) m hgt
  linarith

/-- For every $x \in \mathrm{crossingSet}(f, p)$ and every $z \in \mathrm{crossingWindow}(s, T, x)$,
$z$ lies in the half-open interval $(p, p + T]$. -/
theorem mem_Ioc_of_mem_crossingWindow {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T)
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p)
    {x z : ℤ} (hx : x ∈ crossingSet (periodicIncrementMap s) p)
    (hz : z ∈ crossingWindow s T x) :
    p < z ∧ z ≤ p + T := by
  rw [mem_crossingWindow_iff] at hz
  rcases hz with ⟨j, hj, rfl⟩
  have hlower : p < (periodicIncrementMap s)^[j + 1] x := by
    rw [Function.iterate_succ_apply]
    exact isThresholdInvariant_iterate hinv j hx.2
  have hk_eq := orbitReturnStep_apply hs hdrift x
  have hj' : j + 1 ≤ orbitReturnStep s T x := by omega
  have hrem : (periodicIncrementMap s)^[orbitReturnStep s T x - (j + 1)]
      ((periodicIncrementMap s)^[j + 1] x) = x + T := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj']
    exact iterate_orbitReturnStep hdrift x
  have hle : x + T ≤ p + T := by linarith [hx.1]
  exact ⟨hlower, le_add_of_iterate_le_add hs hinv hdrift.2.1 (by rwa [hrem])⟩

/-- Every crossing window `crossingWindow s T x` is duplicate-free when $s$ is $L$-periodic with
positive drift $T$ divisible by $L$. -/
theorem nodup_crossingWindow {L : ℕ} {s : ℤ → ℤ} {T : ℤ}
    (hs : IsPeriodicIncrement L s) (hdrift : HasPositiveDriftDividing L s T) (x : ℤ) :
    (crossingWindow s T x).Nodup := by
  rw [crossingWindow, List.nodup_ofFn]
  have haux : ∀ a b : ℕ, a < b →
      (periodicIncrementMap s)^[a + 1] x ≠ (periodicIncrementMap s)^[b + 1] x := by
    intro a b hlt hab
    let d : ℕ := b - a
    have hsplit : b + 1 = d + (a + 1) := by omega
    let y : ℤ := (periodicIncrementMap s)^[a + 1] x
    have hfix : (periodicIncrementMap s)^[d] y = y := by
      calc (periodicIncrementMap s)^[d] y
          = (periodicIncrementMap s)^[d + (a + 1)] x := by rw [← Function.iterate_add_apply]
        _ = (periodicIncrementMap s)^[b + 1] x := by rw [← hsplit]
        _ = y := hab.symm
    let ky : ℕ := orbitReturnStep s T y
    have h1 := iterate_mul_fix hfix ky
    have h2 := iterate_mul_eq_add_mul_of_dvd hs hdrift.2.1 (iterate_orbitReturnStep hdrift y) d
    rw [Nat.mul_comm ky d, h2] at h1
    have hTpos : 0 < T := hdrift.1
    have hdpos' : (0 : ℤ) < (d : ℤ) := by omega
    nlinarith
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact (haux i.1 j.1 hlt hij).elim
  · exact Fin.ext heq
  · exact (haux j.1 i.1 hgt hij.symm).elim

/-- Crossing windows attached to distinct elements $x \ne y$ of `crossingSet f p` are disjoint. -/
theorem disjoint_crossingWindow {s : ℤ → ℤ} {p T : ℤ}
    (hbij : Function.Bijective (periodicIncrementMap s))
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p)
    {x y : ℤ} (hx : x ∈ crossingSet (periodicIncrementMap s) p)
    (hy : y ∈ crossingSet (periodicIncrementMap s) p) (hxy : x ≠ y) :
    List.Disjoint (crossingWindow s T x) (crossingWindow s T y) := by
  intro z hzx hzy
  rw [mem_crossingWindow_iff] at hzx hzy
  rcases hzx with ⟨i, _, hzi⟩
  rcases hzy with ⟨j, _, hzj⟩
  have heq : (periodicIncrementMap s)^[i + 1] x = (periodicIncrementMap s)^[j + 1] y := by
    rw [hzi, hzj]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsplit : j + 1 = (i + 1) + (j - i) := by omega
    have heq' : (periodicIncrementMap s)^[i + 1] x =
        (periodicIncrementMap s)^[i + 1] ((periodicIncrementMap s)^[j - i] y) := by
      rw [← Function.iterate_add_apply, ← hsplit, heq]
    have hxeq : x = (periodicIncrementMap s)^[j - i] y := (hbij.1.iterate (i + 1)) heq'
    have hpred : j - i = (j - i - 1) + 1 := by omega
    have hpx : p < x := by
      rw [hxeq, hpred, Function.iterate_succ_apply]
      exact isThresholdInvariant_iterate hinv (j - i - 1) hy.2
    linarith [hx.1]
  · exact hxy ((hbij.1.iterate (i + 1)) heq)
  · have hsplit : i + 1 = (j + 1) + (i - j) := by omega
    have heq' : (periodicIncrementMap s)^[j + 1] ((periodicIncrementMap s)^[i - j] x) =
        (periodicIncrementMap s)^[j + 1] y := by
      rw [← Function.iterate_add_apply, ← hsplit, heq]
    have hyeq : (periodicIncrementMap s)^[i - j] x = y := (hbij.1.iterate (j + 1)) heq'
    have hpred : i - j = (i - j - 1) + 1 := by omega
    have hpy : p < y := by
      rw [← hyeq, hpred, Function.iterate_succ_apply]
      exact isThresholdInvariant_iterate hinv (i - j - 1) hx.2
    linarith [hy.1]

/-- Every $z \in (p, p + T]$ lies in `crossingWindow s T x` for a unique
$x \in \mathrm{crossingSet}(f, p)$. -/
theorem existsUnique_crossingSet_mem_crossingWindow {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (hdrift : HasPositiveDriftDividing L s T)
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p)
    {z : ℤ} (hpz : p < z) (hzT : z ≤ p + T) :
    ∃! x : ℤ, x ∈ crossingSet (periodicIncrementMap s) p ∧ z ∈ crossingWindow s T x := by
  classical
  let e := periodicIncrementEquiv hbij
  have hex : ∃ m : ℕ, e.symm^[m] z ≤ p :=
    exists_iterate_symm_periodicIncrementEquiv_le hs hbij hdrift z p
  let m : ℕ := Nat.find hex
  have hm_le : e.symm^[m] z ≤ p := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, Function.iterate_zero_apply] at hm_le
    linarith
  let x : ℤ := e.symm^[m] z
  have hfx_gt : p < periodicIncrementMap s x := by
    have hnot : ¬ (e.symm^[m - 1] z ≤ p) := Nat.find_min hex (by omega)
    have hstep : periodicIncrementMap s x = e.symm^[m - 1] z := by
      have hm1 : m = (m - 1) + 1 := by omega
      dsimp [x]
      conv_lhs => rw [hm1]
      rw [Function.iterate_succ_apply']
      exact e.apply_symm_apply _
    rw [hstep]
    omega
  have hx_mem : x ∈ crossingSet (periodicIncrementMap s) p := ⟨hm_le, hfx_gt⟩
  have hiter_m : (periodicIncrementMap s)^[m] x = z := iterate_apply_iterate_symm e m z
  have hm_le_k : m ≤ orbitReturnStep s T (periodicIncrementMap s x) := by
    by_contra hgt
    push Not at hgt
    have hk_eq := orbitReturnStep_apply hs hdrift x
    let kx : ℕ := orbitReturnStep s T x
    have hfx_iter : (periodicIncrementMap s)^[kx] x = x + T := iterate_orbitReturnStep hdrift x
    have hm_split : m = (m - kx) + kx := by omega
    have hz_eq : (periodicIncrementMap s)^[m - kx] (x + T) = z := by
      calc (periodicIncrementMap s)^[m - kx] (x + T)
          = (periodicIncrementMap s)^[m - kx] ((periodicIncrementMap s)^[kx] x) := by rw [hfx_iter]
        _ = (periodicIncrementMap s)^[(m - kx) + kx] x := by rw [← Function.iterate_add_apply]
        _ = (periodicIncrementMap s)^[m] x := by rw [← hm_split]
        _ = z := hiter_m
    have hsub_pred : m - kx = (m - kx - 1) + 1 := by omega
    have hfx_T_gt : p + T < periodicIncrementMap s (x + T) := by
      rcases hdrift.2.1 with ⟨r, hr⟩
      have hre : x + T = x + r * (L : ℤ) := by linarith
      rw [hre, periodicIncrementMap_add_mul hs r x]
      linarith
    have hz_gt : p + T < z := by
      rw [← hz_eq, hsub_pred, Function.iterate_succ_apply]
      exact isThresholdInvariant_iterate (isThresholdInvariant_add_mul hs hinv hdrift.2.1)
        (m - kx - 1) hfx_T_gt
    linarith
  have hz_win : z ∈ crossingWindow s T x := by
    rw [mem_crossingWindow_iff]
    refine ⟨m - 1, by omega, ?_⟩
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, hiter_m]
  refine ⟨x, ⟨hx_mem, hz_win⟩, ?_⟩
  rintro y ⟨hy_mem, hzy⟩
  by_contra hne
  exact disjoint_crossingWindow hbij hinv hy_mem hx_mem hne hzy hz_win

/-- The crossing windows over the finite crossing set partition `Finset.Ioc p (p + T)`. -/
theorem biUnion_crossingWindow_eq_Ioc {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (hdrift : HasPositiveDriftDividing L s T)
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p) :
    (finite_crossingSet hs p).toFinset.biUnion (fun x ↦ (crossingWindow s T x).toFinset) =
      Finset.Ioc p (p + T) := by
  ext z
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, List.mem_toFinset, Finset.mem_Ioc]
  refine ⟨fun ⟨x, hx, hz⟩ ↦ mem_Ioc_of_mem_crossingWindow hs hdrift hinv hx hz,
    fun ⟨hpz, hzT⟩ ↦ ?_⟩
  rcases (existsUnique_crossingSet_mem_crossingWindow hs hbij hdrift hinv hpz hzT).exists with
    ⟨x, hx, hz⟩
  exact ⟨x, hx, hz⟩

/-- The sum of the lengths of the crossing windows over the finite crossing set equals
`T.toNat`. -/
theorem sum_length_crossingWindow_eq {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (hdrift : HasPositiveDriftDividing L s T)
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p) :
    ∑ x ∈ (finite_crossingSet hs p).toFinset, (crossingWindow s T x).length = T.toNat := by
  have hdisj : Set.PairwiseDisjoint (↑(finite_crossingSet hs p).toFinset : Set ℤ)
      (fun x ↦ (crossingWindow s T x).toFinset) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx hy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    rw [List.mem_toFinset] at hzx hzy
    exact disjoint_crossingWindow hbij hinv hx hy hxy hzx hzy
  have hcard_union := Finset.card_biUnion hdisj
  rw [biUnion_crossingWindow_eq_Ioc hs hbij hdrift hinv, Int.card_Ioc, add_sub_cancel_left]
    at hcard_union
  have hsum_eq : ∑ x ∈ (finite_crossingSet hs p).toFinset, (crossingWindow s T x).toFinset.card =
      ∑ x ∈ (finite_crossingSet hs p).toFinset, (crossingWindow s T x).length :=
    Finset.sum_congr rfl fun x _ ↦ List.toFinset_card_of_nodup (nodup_crossingWindow hs hdrift x)
  rw [hsum_eq] at hcard_union
  exact hcard_union.symm

/-- Bundled crossing-window partition theorem for `(p, p + T]`: under $L$-periodicity, bijectivity,
positive drift $T$ divisible by $L$, and threshold invariance at $p$, the crossing windows over the
finite crossing set are duplicate-free, lie inside `(p, p + T]`, are pairwise disjoint, cover
`(p, p + T]` uniquely, and have lengths summing to `T.toNat`. -/
theorem crossingWindow_partition_Ioc {L : ℕ} {s : ℤ → ℤ} {p T : ℤ}
    (hs : IsPeriodicIncrement L s) (hbij : Function.Bijective (periodicIncrementMap s))
    (hdrift : HasPositiveDriftDividing L s T)
    (hinv : IsThresholdInvariant (periodicIncrementMap s) p) :
    (∀ x ∈ crossingSet (periodicIncrementMap s) p, (crossingWindow s T x).Nodup) ∧
    (∀ x ∈ crossingSet (periodicIncrementMap s) p, ∀ z ∈ crossingWindow s T x,
      p < z ∧ z ≤ p + T) ∧
    (∀ x ∈ crossingSet (periodicIncrementMap s) p,
      ∀ y ∈ crossingSet (periodicIncrementMap s) p,
      x ≠ y → List.Disjoint (crossingWindow s T x) (crossingWindow s T y)) ∧
    (∀ z : ℤ, p < z → z ≤ p + T →
      ∃! x : ℤ, x ∈ crossingSet (periodicIncrementMap s) p ∧ z ∈ crossingWindow s T x) ∧
    ((finite_crossingSet hs p).toFinset.biUnion (fun x ↦ (crossingWindow s T x).toFinset) =
      Finset.Ioc p (p + T)) ∧
    (∑ x ∈ (finite_crossingSet hs p).toFinset, (crossingWindow s T x).length = T.toNat) :=
  ⟨fun x _ ↦ nodup_crossingWindow hs hdrift x,
    fun _ hx _ hz ↦ mem_Ioc_of_mem_crossingWindow hs hdrift hinv hx hz,
    fun _ hx _ hy hxy ↦ disjoint_crossingWindow hbij hinv hx hy hxy,
    fun _ hpz hzT ↦ existsUnique_crossingSet_mem_crossingWindow hs hbij hdrift hinv hpz hzT,
    biUnion_crossingWindow_eq_Ioc hs hbij hdrift hinv,
    sum_length_crossingWindow_eq hs hbij hdrift hinv⟩

end CrossingWindow

/-! ### Residue Equidistribution on Half-Open Integer Intervals -/

section ResidueEquidistribution

/-- Exact residue equidistribution on `(p, p + T]` in `ZMod L`: when $0 < L$, $0 < T$, and
$L \mid T$, every residue class $a \in \mathbb{Z}/L\mathbb{Z}$ occurs exactly $(T / L)$ times in
`Finset.Ioc p (p + T)`. -/
theorem card_filter_Ioc_zmod_eq {L : ℕ} {p T : ℤ} (hL : 0 < L) (hT : 0 < T)
    (hdvd : (L : ℤ) ∣ T) (a : ZMod L) :
    ((Finset.Ioc p (p + T)).filter (fun z : ℤ ↦ (z : ZMod L) = a)).card = (T / L).toNat := by
  have : NeZero L := ⟨Nat.ne_of_gt hL⟩
  rcases hdvd with ⟨q, hq⟩
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℤ) ≠ 0 := ne_of_gt hLpos
  have hqpos : 0 < q := by nlinarith
  rw [show T / (L : ℤ) = q by rw [hq, Int.mul_ediv_cancel_left q hLne]]
  let rem : ℤ := ((a.val : ℤ) - (p + 1)) % (L : ℤ)
  have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg _ hLne
  have hrem_lt : rem < (L : ℤ) := Int.emod_lt_of_pos _ hLpos
  let z₀ : ℤ := p + 1 + rem
  have hz₀_cast : (z₀ : ZMod L) = a := by
    have h1 : (rem : ZMod L) = (((a.val : ℤ) - (p + 1) : ℤ) : ZMod L) :=
      ZMod.intCast_mod ((a.val : ℤ) - (p + 1)) L
    have hmod_eq : (rem : ZMod L) = a - ((p + 1 : ℤ) : ZMod L) := by
      rw [h1]; push_cast; simp
    have h2 : (z₀ : ZMod L) = ((p + 1 : ℤ) : ZMod L) + (rem : ZMod L) := by
      dsimp [z₀]; push_cast; ring
    rw [h2, hmod_eq]; ring
  have hcard :
      ((Finset.Ioc p (p + T)).filter (fun z : ℤ ↦ (z : ZMod L) = a)).card =
        (Finset.range q.toNat).card := by
    refine Finset.card_bij (fun z _ ↦ ((z - z₀) / (L : ℤ)).toNat) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter, Finset.mem_Ioc] at hz
      have hsub : ((z - z₀ : ℤ) : ZMod L) = 0 := by push_cast; rw [hz.2, hz₀_cast, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub with ⟨k, hk⟩
      rw [Finset.mem_range, hk, Int.mul_ediv_cancel_left k hLne]
      have hk_nonneg : 0 ≤ k := by nlinarith [hz.1.1]
      have hk_lt : k < q := by nlinarith [hz.1.2]
      omega
    · intro z₁ hz₁ z₂ hz₂ heq
      rw [Finset.mem_filter, Finset.mem_Ioc] at hz₁ hz₂
      have hsub₁ : ((z₁ - z₀ : ℤ) : ZMod L) = 0 := by push_cast; rw [hz₁.2, hz₀_cast, sub_self]
      have hsub₂ : ((z₂ - z₀ : ℤ) : ZMod L) = 0 := by push_cast; rw [hz₂.2, hz₀_cast, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub₁ with ⟨k₁, hk₁⟩
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub₂ with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂, Int.mul_ediv_cancel_left k₁ hLne, Int.mul_ediv_cancel_left k₂ hLne] at heq
      have hk₁_nonneg : 0 ≤ k₁ := by nlinarith [hz₁.1.1]
      have hk₂_nonneg : 0 ≤ k₂ := by nlinarith [hz₂.1.1]
      have hk_eq : k₁ = k₂ := by omega
      rw [hk_eq] at hk₁
      linarith
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj_lt : (j : ℤ) + 1 ≤ q := by omega
      refine ⟨z₀ + (j : ℤ) * (L : ℤ), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by nlinarith, ?_⟩, by push_cast; rw [hz₀_cast]; simp⟩
        have hbound : ((j : ℤ) + 1) * (L : ℤ) ≤ q * (L : ℤ) := by nlinarith
        dsimp [z₀]
        linarith
      · have hsub : z₀ + (j : ℤ) * (L : ℤ) - z₀ = (L : ℤ) * (j : ℤ) := by ring
        rw [hsub, Int.mul_ediv_cancel_left (j : ℤ) hLne]
        omega
  rw [hcard, Finset.card_range]

/-- Exact residue equidistribution on `(p, p + T]` in terms of Euclidean remainder `Int.emod`:
for $0 < L$, $0 < T$, $L \mid T$, shift $r \in \mathbb{Z}$, and remainder $0 \le k < L$, the
number of $z \in (p, p + T]$ satisfying $(z + r) \bmod L = k$ equals $(T / L)$. -/
theorem card_filter_Ioc_emod_eq {L : ℕ} {p T r k : ℤ} (hL : 0 < L) (hT : 0 < T)
    (hdvd : (L : ℤ) ∣ T) (hk0 : 0 ≤ k) (hkL : k < L) :
    ((Finset.Ioc p (p + T)).filter (fun z : ℤ ↦ (z + r).emod L = k)).card = (T / L).toNat := by
  have : NeZero L := ⟨Nat.ne_of_gt hL⟩
  have hfilter :
      (Finset.Ioc p (p + T)).filter (fun z : ℤ ↦ (z + r).emod L = k) =
        (Finset.Ioc p (p + T)).filter (fun z : ℤ ↦ (z : ZMod L) = ((k - r : ℤ) : ZMod L)) := by
    ext z
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun hmod ↦ ?_, fun hz ↦ ?_⟩
    · have h1 : (((z + r) % (L : ℤ) : ℤ) : ZMod L) = (k : ZMod L) := by
        change (((z + r).emod L : ℤ) : ZMod L) = (k : ZMod L); rw [hmod]
      rw [ZMod.intCast_mod] at h1
      push_cast at h1 ⊢
      exact eq_sub_of_add_eq h1
    · have h1 : ((z + r - k : ℤ) : ZMod L) = 0 := by
        push_cast; rw [hz]; push_cast; ring
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1 with ⟨m, hm⟩
      have hzr : z + r = k + m * (L : ℤ) := by linarith
      change (z + r) % (L : ℤ) = k
      rw [hzr, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hk0 hkL]
  rw [hfilter]
  exact card_filter_Ioc_zmod_eq hL hT hdvd ((k - r : ℤ) : ZMod L)

end ResidueEquidistribution

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: the constant unit step $s(x) = 1$ is $1$-periodic. -/
lemma isPeriodicIncrement_const_one :
    IsPeriodicIncrement 1 (fun _ : ℤ ↦ (1 : ℤ)) :=
  ⟨by omega, fun _ ↦ rfl⟩

/-- Positive witness: the constant unit step produces the bijective shift $x \mapsto x + 1$. -/
lemma bijective_periodicIncrementMap_const_one :
    Function.Bijective (periodicIncrementMap (fun _ : ℤ ↦ (1 : ℤ))) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨y - 1, by simp [periodicIncrementMap]⟩⟩
  simp only [periodicIncrementMap] at h; linarith

/-- Positive witness: the constant unit step has positive drift $T = 3$ divisible by $L = 1$. -/
lemma hasPositiveDriftDividing_const_one :
    HasPositiveDriftDividing 1 (fun _ : ℤ ↦ (1 : ℤ)) 3 := by
  refine ⟨by omega, by omega, fun x ↦ ⟨3, by omega, ?_⟩⟩
  simp [periodicIncrementMap, Function.iterate_succ_apply']; ring

/-- Positive witness: threshold $p = 0$ is forward-invariant under $x \mapsto x + 1$. -/
lemma isThresholdInvariant_const_one :
    IsThresholdInvariant (periodicIncrementMap (fun _ : ℤ ↦ (1 : ℤ))) 0 := fun x hx ↦ by
  simp only [periodicIncrementMap]; linarith

/-- Positive witness: for $s \equiv 1$ and $p = 0$, the crossing set is $\{0\}$. -/
lemma crossingSet_const_one_zero :
    crossingSet (periodicIncrementMap (fun _ : ℤ ↦ (1 : ℤ))) 0 = {0} := by
  ext x; simp only [mem_crossingSet_iff, periodicIncrementMap, Set.mem_singleton_iff]; omega

/-- Positive witness: for $s \equiv 1$ and $T = 3$, the crossing window at $0$ is `[1, 2, 3]`. -/
lemma crossingWindow_const_one_zero :
    crossingWindow (fun _ : ℤ ↦ (1 : ℤ)) 3 0 = [1, 2, 3] := by
  have hk : orbitReturnStep (fun _ : ℤ ↦ (1 : ℤ)) 3 (periodicIncrementMap (fun _ ↦ 1) 0) = 3 := by
    refine orbitReturnStep_eq_of_iterate_eq isPeriodicIncrement_const_one
      hasPositiveDriftDividing_const_one (by omega) ?_
    simp [periodicIncrementMap, Function.iterate_succ_apply']
  have hlen : (crossingWindow (fun _ : ℤ ↦ (1 : ℤ)) 3 0).length = 3 := by
    rw [length_crossingWindow, hk]
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  rw [crossingWindow_getElem]
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi3 with rfl | rfl | rfl <;>
    simp [periodicIncrementMap, Function.iterate_succ_apply']

/-- Negative witness: the $2$-periodic increment $s(x) = 1$ for even $x$ and $s(x) = 0$ for odd $x$
fails bijectivity of `periodicIncrementMap` (since $f(0) = 1 = f(1)$). -/
lemma not_bijective_periodicIncrementMap_even_step :
    IsPeriodicIncrement 2 (fun x : ℤ ↦ if x % 2 = 0 then 1 else 0) ∧
      ¬ Function.Bijective (periodicIncrementMap (fun x : ℤ ↦ if x % 2 = 0 then 1 else 0)) := by
  refine ⟨⟨by omega, fun x ↦ ?_⟩, fun hbij ↦ ?_⟩
  · have hmod : (x + 2) % 2 = x % 2 := by omega
    simp only [Nat.cast_ofNat, hmod]
  · have h01 : periodicIncrementMap (fun x : ℤ ↦ if x % 2 = 0 then 1 else 0) 0 =
        periodicIncrementMap (fun x : ℤ ↦ if x % 2 = 0 then 1 else 0) 1 := by
      simp [periodicIncrementMap]
    have hcontra : (0 : ℤ) = 1 := hbij.1 h01
    omega

/-- Negative witness: the constant step $s(x) = -1$ fails threshold invariance at $p = 0$. -/
lemma not_isThresholdInvariant_const_neg_one :
    ¬ IsThresholdInvariant (periodicIncrementMap (fun _ : ℤ ↦ (-1 : ℤ))) 0 := by
  intro hinv
  have h1 := hinv 1 (by omega)
  simp only [periodicIncrementMap] at h1; omega

/-- Negative witness: the constant step $s(x) = -1$ fails `HasPositiveDriftDividing 1 s T` for
every $T \in \mathbb{Z}$. -/
lemma not_hasPositiveDriftDividing_const_neg_one (T : ℤ) :
    ¬ HasPositiveDriftDividing 1 (fun _ : ℤ ↦ (-1 : ℤ)) T := by
  intro hdrift
  rcases hdrift.2.2 0 with ⟨k, hkpos, hk⟩
  have hiter : ∀ n : ℕ, (periodicIncrementMap (fun _ : ℤ ↦ (-1 : ℤ)))^[n] 0 = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih]; simp only [periodicIncrementMap]; push_cast; ring
  rw [hiter k] at hk
  have hTpos : 0 < T := hdrift.1
  omega

end Witnesses

end PaperLib.Dynamics
