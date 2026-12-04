module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.SetNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-!
# Good Value Sets, Good Semigroups, Ideals, and Fibers

This module develops the foundational combinatorial theory of good value sets, good semigroups,
good semigroup ideals, minimum elements, conductors, Frobenius vectors, and open and closed fibers
in `ι → ℤ` over a finite index type `ι`.

## Main declarations

- `GoodSemigroup.IsGoodValueSet`, `GoodSemigroup.IsGoodSemigroup`,
  `GoodSemigroup.IsGoodSemigroupIdeal`, `GoodSemigroup.isGoodValueSet_iff_exists_lower_upper`,
  `GoodSemigroup.IsGoodSemigroup.nonneg`: defining axioms of good value sets, good semigroups,
  and good semigroup ideals, equivalence with unconstrained upper-bound vectors, and
  nonnegativity of good semigroups.
- `GoodSemigroup.translate`, `GoodSemigroup.IsGoodValueSet.translate`,
  `GoodSemigroup.IsGoodSemigroupIdeal.translate`: translation action on subsets of `ι → ℤ` and
  invariance of good value sets and good semigroup ideals.
- `GoodSemigroup.IsGoodValueSet.minElem`, `GoodSemigroup.IsGoodValueSet.conductor`,
  `GoodSemigroup.IsGoodValueSet.frobenius`, `GoodSemigroup.indicatorVec`,
  `GoodSemigroup.basisVec`: existence, uniqueness, and full API for the minimum element,
  conductor, Frobenius vector, and subset/coordinate indicator vectors.
- `GoodSemigroup.openFiber`, `GoodSemigroup.closedFiber`, `GoodSemigroup.coordOpenFiber`,
  `GoodSemigroup.coordClosedFiber`, `GoodSemigroup.fiber`,
  `GoodSemigroup.openFiber_eq_iInter_coordClosedFiber`,
  `GoodSemigroup.coordOpenFiber_eq_coordClosedFiber`: open and closed fibers and their
  intersection identities.
- `GoodSemigroup.IsGoodValueSet.fiber_frobenius_eq_empty`,
  `GoodSemigroup.IsGoodValueSet.mem_of_forall_coordClosedFiber_nonempty`,
  `GoodSemigroup.IsGoodValueSet.openFiber_nonempty_of_forall_coordClosedFiber_nonempty`,
  `GoodSemigroup.IsGoodValueSet.exists_coord_eq_and_lt_and_fiber_eq_empty`: vanishing of the
  Frobenius fiber, infimum closure of fibers, and existence of empty-fiber witnesses below
  empty coordinate closed fibers.
- `GoodSemigroup.twoBranchSemigroup`, `GoodSemigroup.isGoodSemigroup_twoBranchSemigroup`,
  `GoodSemigroup.nonGoodSet`, `GoodSemigroup.not_isGoodValueSet_nonGoodSet`: concrete positive
  and negative witnesses on `Fin 2 → ℤ`.
-/

@[expose] public section

namespace GoodSemigroup

section Predicates

variable {ι : Type*}

/-- A subset `E ⊆ ι → ℤ` is a *good value set* if it satisfies:
- `(E_0)` there exist `α, β : ι → ℤ` with `0 ≤ β` such that `{x | β ≤ x} ⊆ E ⊆ {x | α ≤ x}`;
- `(E_1)` `E` is closed under componentwise minima `a ⊓ b`;
- `(E_3)` whenever `a, b ∈ E` are distinct and agree at a coordinate `i`, there exists `c ∈ E`
  with `a i < c i`, `min (a j) (b j) ≤ c j` for all `j ≠ i`, and equality whenever `a j ≠ b j`. -/
def IsGoodValueSet (E : Set (ι → ℤ)) : Prop :=
  (∃ α β : ι → ℤ, (∀ i, 0 ≤ β i) ∧ {x | β ≤ x} ⊆ E ∧ E ⊆ {x | α ≤ x}) ∧
  (∀ a ∈ E, ∀ b ∈ E, a ⊓ b ∈ E) ∧
  (∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ i, a i = b i →
    ∃ c ∈ E, a i < c i ∧ (∀ j ≠ i, min (a j) (b j) ≤ c j) ∧
      (∀ j ≠ i, a j ≠ b j → c j = min (a j) (b j)))

theorem isGoodValueSet_def (E : Set (ι → ℤ)) :
    IsGoodValueSet E ↔
      (∃ α β : ι → ℤ, (∀ i, 0 ≤ β i) ∧ {x | β ≤ x} ⊆ E ∧ E ⊆ {x | α ≤ x}) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ⊓ b ∈ E) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ i, a i = b i →
        ∃ c ∈ E, a i < c i ∧ (∀ j ≠ i, min (a j) (b j) ≤ c j) ∧
          (∀ j ≠ i, a j ≠ b j → c j = min (a j) (b j))) :=
  Iff.rfl

/-- Characterization of `IsGoodValueSet` without requiring nonnegativity of the upper threshold
vector `β`. -/
theorem isGoodValueSet_iff_exists_lower_upper {E : Set (ι → ℤ)} :
    IsGoodValueSet E ↔
      (∃ α β : ι → ℤ, {x | β ≤ x} ⊆ E ∧ E ⊆ {x | α ≤ x}) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ⊓ b ∈ E) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ i, a i = b i →
        ∃ c ∈ E, a i < c i ∧ (∀ j ≠ i, min (a j) (b j) ≤ c j) ∧
          (∀ j ≠ i, a j ≠ b j → c j = min (a j) (b j))) := by
  constructor
  · rintro ⟨⟨α, β, _, hβ, hα⟩, h1, h3⟩
    exact ⟨⟨α, β, hβ, hα⟩, h1, h3⟩
  · rintro ⟨⟨α, β, hβ, hα⟩, h1, h3⟩
    refine ⟨⟨α, fun i ↦ max (β i) 0, fun i ↦ le_max_right _ _, ?_, hα⟩, h1, h3⟩
    intro x hx
    exact hβ fun i ↦ le_trans (le_max_left _ _) (hx i)

/-- Every good value set has lower and upper orthant bounds. -/
theorem IsGoodValueSet.exists_bounds {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) :
    ∃ α β : ι → ℤ, (∀ i, 0 ≤ β i) ∧ {x | β ≤ x} ⊆ E ∧ E ⊆ {x | α ≤ x} :=
  hE.1

/-- Every good value set is closed under componentwise infima. -/
theorem IsGoodValueSet.inf_mem {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {a b : ι → ℤ} (ha : a ∈ E) (hb : b ∈ E) : a ⊓ b ∈ E :=
  hE.2.1 a ha b hb

/-- Property `(E_3)` of a good value set. -/
theorem IsGoodValueSet.exists_gt_of_eq {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {a b : ι → ℤ} (ha : a ∈ E) (hb : b ∈ E) (hne : a ≠ b) {i : ι} (hi : a i = b i) :
    ∃ c ∈ E, a i < c i ∧ (∀ j ≠ i, min (a j) (b j) ≤ c j) ∧
      (∀ j ≠ i, a j ≠ b j → c j = min (a j) (b j)) :=
  hE.2.2 a ha b hb hne i hi

/-- Every good value set is nonempty. -/
theorem IsGoodValueSet.nonempty {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) : E.Nonempty := by
  obtain ⟨_, β, _, hβ, _⟩ := hE.exists_bounds
  exact ⟨β, hβ (show β ≤ β from le_rfl)⟩

/-- A *good semigroup* is a good value set in `ι → ℤ` containing `0` and closed under addition. -/
def IsGoodSemigroup (S : Set (ι → ℤ)) : Prop :=
  IsGoodValueSet S ∧ (0 : ι → ℤ) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

theorem isGoodSemigroup_def (S : Set (ι → ℤ)) :
    IsGoodSemigroup S ↔ IsGoodValueSet S ∧ (0 : ι → ℤ) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S :=
  Iff.rfl

/-- Every good semigroup is a good value set. -/
theorem IsGoodSemigroup.isGoodValueSet {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S) :
    IsGoodValueSet S :=
  hS.1

/-- Zero belongs to every good semigroup. -/
theorem IsGoodSemigroup.zero_mem {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S) :
    (0 : ι → ℤ) ∈ S :=
  hS.2.1

/-- A good semigroup is closed under addition. -/
theorem IsGoodSemigroup.add_mem {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S)
    {a b : ι → ℤ} (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  hS.2.2 a ha b hb

/-- A good semigroup is closed under natural-number scalar multiples. -/
theorem IsGoodSemigroup.nsmul_mem {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S)
    (n : ℕ) {s : ι → ℤ} (hs : s ∈ S) : n • s ∈ S := by
  induction n with
  | zero => simpa using hS.zero_mem
  | succ k ih =>
    rw [succ_nsmul]
    exact hS.add_mem ih hs

/-- Every element of a good semigroup has nonnegative coordinates. -/
theorem IsGoodSemigroup.nonneg {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S)
    {s : ι → ℤ} (hs : s ∈ S) : 0 ≤ s := by
  obtain ⟨α, _, _, _, hα⟩ := hS.isGoodValueSet.exists_bounds
  intro i
  by_contra hlt
  push Not at hlt
  have hle : s i ≤ -1 := by simp only [Pi.zero_apply] at hlt; omega
  set n : ℕ := (max 0 (1 - α i)).toNat
  have hbound : α i ≤ (n • s) i := hα (hS.nsmul_mem n hs) i
  have hns : (n • s) i = (n : ℤ) * s i := by simp
  rw [hns] at hbound
  have hn_ge : 1 - α i ≤ (n : ℤ) := by dsimp [n]; omega
  have hmul : (n : ℤ) * s i ≤ -(n : ℤ) := by nlinarith
  linarith

/-- A subset `E ⊆ ι → ℤ` is a *good semigroup ideal* of `S` if `S` is a good semigroup,
`E` is a good value set, and `S + E ⊆ E`. -/
def IsGoodSemigroupIdeal (S E : Set (ι → ℤ)) : Prop :=
  IsGoodSemigroup S ∧ IsGoodValueSet E ∧ ∀ s ∈ S, ∀ x ∈ E, s + x ∈ E

theorem isGoodSemigroupIdeal_def (S E : Set (ι → ℤ)) :
    IsGoodSemigroupIdeal S E ↔
      IsGoodSemigroup S ∧ IsGoodValueSet E ∧ ∀ s ∈ S, ∀ x ∈ E, s + x ∈ E :=
  Iff.rfl

/-- The ambient semigroup of a good semigroup ideal is a good semigroup. -/
theorem IsGoodSemigroupIdeal.isGoodSemigroup {S E : Set (ι → ℤ)}
    (hSE : IsGoodSemigroupIdeal S E) : IsGoodSemigroup S :=
  hSE.1

/-- Every good semigroup ideal is a good value set. -/
theorem IsGoodSemigroupIdeal.isGoodValueSet {S E : Set (ι → ℤ)}
    (hSE : IsGoodSemigroupIdeal S E) : IsGoodValueSet E :=
  hSE.2.1

/-- A good semigroup ideal is closed under translation by elements of its semigroup. -/
theorem IsGoodSemigroupIdeal.add_mem {S E : Set (ι → ℤ)} (hSE : IsGoodSemigroupIdeal S E)
    {s x : ι → ℤ} (hs : s ∈ S) (hx : x ∈ E) : s + x ∈ E :=
  hSE.2.2 s hs x hx

/-- Every good semigroup is a good semigroup ideal over itself. -/
theorem IsGoodSemigroup.isGoodSemigroupIdeal_self {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S) :
    IsGoodSemigroupIdeal S S :=
  ⟨hS, hS.isGoodValueSet, fun _ ha _ hb ↦ hS.add_mem ha hb⟩

/-- Translation of a subset `E ⊆ ι → ℤ` by a vector `v : ι → ℤ`. -/
def translate (v : ι → ℤ) (E : Set (ι → ℤ)) : Set (ι → ℤ) :=
  (fun x ↦ v + x) '' E

theorem translate_def (v : ι → ℤ) (E : Set (ι → ℤ)) :
    translate v E = (fun x ↦ v + x) '' E :=
  rfl

@[simp]
theorem mem_translate_iff {v y : ι → ℤ} {E : Set (ι → ℤ)} :
    y ∈ translate v E ↔ y - v ∈ E := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [add_sub_cancel_left] using hx
  · intro hy
    exact ⟨y - v, hy, add_sub_cancel v y⟩

theorem add_mem_translate_iff {v x : ι → ℤ} {E : Set (ι → ℤ)} :
    v + x ∈ translate v E ↔ x ∈ E := by simp

@[simp]
theorem translate_zero (E : Set (ι → ℤ)) : translate 0 E = E := by ext x; simp

theorem translate_translate (u v : ι → ℤ) (E : Set (ι → ℤ)) :
    translate u (translate v E) = translate (u + v) E := by ext x; simp [sub_sub]

/-- Translating a good value set by any vector in `ι → ℤ` yields a good value set. -/
theorem IsGoodValueSet.translate {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) (v : ι → ℤ) :
    IsGoodValueSet (translate v E) := by
  rw [isGoodValueSet_iff_exists_lower_upper]
  obtain ⟨α, β, _, hβ, hα⟩ := hE.exists_bounds
  refine ⟨⟨v + α, v + β, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact mem_translate_iff.mpr (hβ fun i ↦ by
      have := hx i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega)
  · intro x hx i
    have := hα (mem_translate_iff.mp hx) i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  · intro a ha b hb
    rw [mem_translate_iff] at ha hb ⊢
    convert hE.inf_mem ha hb using 1
    ext i; simp only [Pi.sub_apply, Pi.inf_apply]; omega
  · intro a ha b hb hne i hi
    rw [mem_translate_iff] at ha hb
    obtain ⟨c, hcE, hci, hcj, hceq⟩ :=
      hE.exists_gt_of_eq ha hb (fun h ↦ hne (sub_left_inj.mp h)) (i := i) (by simp [hi])
    refine ⟨v + c, by simpa using hcE, ?_, fun j hj ↦ ?_, fun j hj hneq ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.sub_apply] at hci ⊢; omega
    · have := hcj j hj; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
    · have hneq' : (a - v) j ≠ (b - v) j := fun h ↦
        hneq (by simp only [Pi.sub_apply] at h; omega)
      have := hceq j hj hneq'; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega

/-- Translating a good semigroup ideal by any vector in `ι → ℤ` yields a good semigroup ideal
of the same semigroup. -/
theorem IsGoodSemigroupIdeal.translate {S E : Set (ι → ℤ)}
    (hSE : IsGoodSemigroupIdeal S E) (v : ι → ℤ) :
    IsGoodSemigroupIdeal S (translate v E) := by
  refine ⟨hSE.isGoodSemigroup, hSE.isGoodValueSet.translate v, fun s hs x hx ↦ ?_⟩
  rw [mem_translate_iff] at hx ⊢
  convert hSE.add_mem hs hx using 1
  ext i; simp [add_sub_assoc]

end Predicates

section Invariants

variable {ι : Type*}

/-- Indicator vector of a finite subset `J : Finset ι`, taking value `1` on `J` and `0` outside. -/
noncomputable def indicatorVec (J : Finset ι) : ι → ℤ :=
  fun i ↦ by classical exact if i ∈ J then 1 else 0

/-- Standard basis vector at coordinate `i : ι`, taking value `1` at `i` and `0` elsewhere. -/
noncomputable def basisVec (i : ι) : ι → ℤ :=
  fun j ↦ by classical exact if j = i then 1 else 0

theorem indicatorVec_def (J : Finset ι) :
    indicatorVec J = fun i ↦ by classical exact if i ∈ J then 1 else 0 := rfl

theorem basisVec_def (i : ι) :
    basisVec i = fun j ↦ by classical exact if j = i then 1 else 0 := rfl

@[simp]
theorem indicatorVec_apply_of_mem {J : Finset ι} {i : ι} (hi : i ∈ J) :
    indicatorVec J i = 1 := by classical simp [indicatorVec, hi]

@[simp]
theorem indicatorVec_apply_of_notMem {J : Finset ι} {i : ι} (hi : i ∉ J) :
    indicatorVec J i = 0 := by classical simp [indicatorVec, hi]

@[simp]
theorem basisVec_apply_self (i : ι) : basisVec i i = 1 := by classical simp [basisVec]

@[simp]
theorem basisVec_apply_of_ne {i j : ι} (h : j ≠ i) : basisVec i j = 0 := by
  classical simp [basisVec, h]

@[simp]
theorem indicatorVec_singleton (i : ι) : indicatorVec {i} = basisVec i := by
  classical ext j; simp [indicatorVec, basisVec]

@[simp]
theorem indicatorVec_empty : indicatorVec (∅ : Finset ι) = 0 := by ext i; simp

@[simp]
theorem indicatorVec_univ [Fintype ι] : indicatorVec (Finset.univ : Finset ι) = 1 := by ext i; simp

theorem indicatorVec_compl [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    indicatorVec Jᶜ = 1 - indicatorVec J := by
  ext i; by_cases hi : i ∈ J <;> simp [hi]

@[simp]
theorem indicatorVec_add_compl [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    indicatorVec J + indicatorVec Jᶜ = 1 := by rw [indicatorVec_compl, add_sub_cancel]

private theorem finset_inf'_mem_of_inf_closed {P : Set (ι → ℤ)}
    (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → (ι → ℤ)} (hf : ∀ i ∈ s, f i ∈ P) :
    s.inf' hs f ∈ P :=
  Finset.inf'_induction hs f (fun _ ha _ hb ↦ hinf _ ha _ hb) hf

private theorem eval_finset_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → (ι → ℤ)) (k : ι) :
    (s.inf' hs f) k = s.inf' hs (fun i ↦ f i k) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hi ht _ => simp

private theorem existsUnique_min_of_inf_closed [Finite ι] {P : Set (ι → ℤ)}
    (hneP : P.Nonempty) (hlb : ∃ α : ι → ℤ, ∀ x ∈ P, α ≤ x)
    (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P) :
    ∃! m, m ∈ P ∧ ∀ x ∈ P, m ≤ x := by
  have := Fintype.ofFinite ι
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨α, hα⟩ := hlb
    obtain ⟨x₀, hx₀⟩ := hneP
    have hcoord : ∀ i : ι, ∃ x ∈ P, ∀ y ∈ P, x i ≤ y i := fun i ↦ by
      have hex : ∃ n : ℤ, ∃ x ∈ P, x i = n := ⟨x₀ i, x₀, hx₀, rfl⟩
      have hb : ∀ n : ℤ, (∃ x ∈ P, x i = n) → α i ≤ n := by rintro n ⟨x, hx, rfl⟩; exact hα x hx i
      obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := Int.exists_least_of_bdd ⟨α i, hb⟩ hex
      exact ⟨x, hx, fun y hy ↦ hmin (y i) ⟨y, hy, rfl⟩⟩
    choose f hfP hfmin using hcoord
    let m : ι → ℤ := Finset.univ.inf' Finset.univ_nonempty f
    have hmP : m ∈ P := finset_inf'_mem_of_inf_closed hinf Finset.univ_nonempty (fun i _ ↦ hfP i)
    have hmle : ∀ x ∈ P, m ≤ x := fun x hx i ↦ by
      dsimp [m]; rw [eval_finset_inf']
      exact le_trans (Finset.inf'_le (fun j ↦ f j i) (Finset.mem_univ i)) (hfmin i x hx)
    exact ⟨m, ⟨hmP, hmle⟩, fun m' ⟨hm'P, hm'le⟩ ↦ le_antisymm (hm'le m hmP) (hmle m' hm'P)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    obtain ⟨m, hmP⟩ := hneP
    exact ⟨m, ⟨hmP, fun _ _ i ↦ IsEmpty.elim ‹IsEmpty ι› i⟩, fun m' _ ↦ Subsingleton.elim m' m⟩

/-- Every good value set over a finite index type has a unique componentwise minimum element. -/
theorem IsGoodValueSet.existsUnique_minElem [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) :
    ∃! m, m ∈ E ∧ ∀ x ∈ E, m ≤ x := by
  obtain ⟨α, _, _, _, hα⟩ := hE.exists_bounds
  exact existsUnique_min_of_inf_closed hE.nonempty ⟨α, fun x hx ↦ hα hx⟩
    (fun _ ha _ hb ↦ hE.inf_mem ha hb)

/-- Every good value set over a finite index type has a unique conductor: the least element `c`
such that `{x | c ≤ x} ⊆ E`. -/
theorem IsGoodValueSet.existsUnique_conductor [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) :
    ∃! c, c ∈ E ∧ {x | c ≤ x} ⊆ E ∧ ∀ c' : ι → ℤ, {x | c' ≤ x} ⊆ E → c ≤ c' := by
  let U : Set (ι → ℤ) := {c | {x | c ≤ x} ⊆ E}
  have hU_inf : ∀ c₁ ∈ U, ∀ c₂ ∈ U, c₁ ⊓ c₂ ∈ U := fun c₁ hc₁ c₂ hc₂ x hx ↦ by
    have h1 : x ⊔ c₁ ∈ E := hc₁ (show c₁ ≤ x ⊔ c₁ from le_sup_right)
    have h2 : x ⊔ c₂ ∈ E := hc₂ (show c₂ ≤ x ⊔ c₂ from le_sup_right)
    have heq : (x ⊔ c₁) ⊓ (x ⊔ c₂) = x := by
      ext i; have hxi : min (c₁ i) (c₂ i) ≤ x i := hx i
      simp only [Pi.inf_apply, Pi.sup_apply]; omega
    exact heq ▸ hE.inf_mem h1 h2
  obtain ⟨α, β, _, hβ, hα⟩ := hE.exists_bounds
  obtain ⟨c, ⟨hcU, hcle⟩, huniq⟩ := existsUnique_min_of_inf_closed (P := U) ⟨β, hβ⟩
    ⟨α, fun c hc ↦ hα (hc (show c ≤ c from le_rfl))⟩ hU_inf
  exact ⟨c, ⟨hcU (show c ≤ c from le_rfl), hcU, hcle⟩,
    fun c' ⟨_, hc'U, hc'le⟩ ↦ huniq c' ⟨hc'U, hc'le⟩⟩

/-- The unique componentwise minimum element of a good value set. -/
noncomputable def IsGoodValueSet.minElem [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : ι → ℤ :=
  Classical.choose hE.existsUnique_minElem

/-- The unique conductor of a good value set `E`, i.e., the least `c` with `{x | c ≤ x} ⊆ E`. -/
noncomputable def IsGoodValueSet.conductor [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : ι → ℤ :=
  Classical.choose hE.existsUnique_conductor

/-- The Frobenius vector of a good value set `E`, defined as `hE.conductor - 1`. -/
noncomputable def IsGoodValueSet.frobenius [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : ι → ℤ :=
  hE.conductor - 1

theorem IsGoodValueSet.minElem_mem [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) :
    hE.minElem ∈ E :=
  (Classical.choose_spec hE.existsUnique_minElem).1.1

theorem IsGoodValueSet.minElem_le [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {x : ι → ℤ} (hx : x ∈ E) : hE.minElem ≤ x :=
  (Classical.choose_spec hE.existsUnique_minElem).1.2 x hx

theorem IsGoodValueSet.eq_minElem [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {m : ι → ℤ} (hm : m ∈ E) (hle : ∀ x ∈ E, m ≤ x) : m = hE.minElem :=
  (Classical.choose_spec hE.existsUnique_minElem).2 m ⟨hm, hle⟩

theorem IsGoodValueSet.minElem_translate [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) (v : ι → ℤ) :
    (hE.translate v).minElem = v + hE.minElem := by
  symm
  apply (hE.translate v).eq_minElem
  · simpa using hE.minElem_mem
  · intro x hx
    rw [mem_translate_iff] at hx
    intro i
    have := hE.minElem_le hx i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega

theorem IsGoodValueSet.conductor_mem [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) :
    hE.conductor ∈ E :=
  (Classical.choose_spec hE.existsUnique_conductor).1.1

theorem IsGoodValueSet.mem_of_conductor_le [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {x : ι → ℤ} (hx : hE.conductor ≤ x) : x ∈ E :=
  (Classical.choose_spec hE.existsUnique_conductor).1.2.1 hx

theorem IsGoodValueSet.conductor_le_of_forall_mem [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) {c' : ι → ℤ} (hc' : {x | c' ≤ x} ⊆ E) : hE.conductor ≤ c' :=
  (Classical.choose_spec hE.existsUnique_conductor).1.2.2 c' hc'

theorem IsGoodValueSet.eq_conductor [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {c : ι → ℤ} (hc : c ∈ E) (hsub : {x | c ≤ x} ⊆ E)
    (hmin : ∀ c' : ι → ℤ, {x | c' ≤ x} ⊆ E → c ≤ c') : c = hE.conductor :=
  (Classical.choose_spec hE.existsUnique_conductor).2 c ⟨hc, hsub, hmin⟩

theorem IsGoodValueSet.minElem_le_conductor [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : hE.minElem ≤ hE.conductor :=
  hE.minElem_le hE.conductor_mem

theorem IsGoodValueSet.conductor_translate [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) (v : ι → ℤ) :
    (hE.translate v).conductor = v + hE.conductor := by
  symm
  apply (hE.translate v).eq_conductor
  · simpa using hE.conductor_mem
  · intro x hx
    rw [mem_translate_iff]
    exact hE.mem_of_conductor_le fun i ↦ by
      have := hx i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
  · intro c' hc'
    have hsub : {x | c' - v ≤ x} ⊆ E := by
      intro x hx
      have hmem : v + x ∈ GoodSemigroup.translate v E :=
        hc' (show c' ≤ v + x from fun i ↦ by
          have := hx i; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega)
      simpa using hmem
    have hle := hE.conductor_le_of_forall_mem hsub
    intro i
    have := hle i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega

theorem IsGoodValueSet.frobenius_def [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) :
    hE.frobenius = hE.conductor - 1 :=
  rfl

@[simp]
theorem IsGoodValueSet.frobenius_apply [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    (i : ι) : hE.frobenius i = hE.conductor i - 1 :=
  rfl

@[simp]
theorem IsGoodValueSet.frobenius_add_one [Finite ι] {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) :
    hE.frobenius + 1 = hE.conductor :=
  sub_add_cancel hE.conductor 1

theorem IsGoodValueSet.frobenius_translate [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) (v : ι → ℤ) :
    (hE.translate v).frobenius = v + hE.frobenius := by
  rw [frobenius_def, conductor_translate, frobenius_def, add_sub_assoc]

end Invariants

section Fibers

variable {ι : Type*}

/-- The open fiber `F_J(E, α)` of `α` in `E` with respect to `J : Finset ι`. -/
def openFiber (J : Finset ι) (E : Set (ι → ℤ)) (α : ι → ℤ) : Set (ι → ℤ) :=
  {β ∈ E | (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j < β j)}

/-- The closed fiber `\overline{F}_J(E, α)` of `α` in `E` with respect to `J : Finset ι`. -/
def closedFiber (J : Finset ι) (E : Set (ι → ℤ)) (α : ι → ℤ) : Set (ι → ℤ) :=
  {β ∈ E | (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j ≤ β j)}

/-- The coordinate open fiber `F_i(E, α) = F_{i}(E, α)`. -/
def coordOpenFiber (i : ι) (E : Set (ι → ℤ)) (α : ι → ℤ) : Set (ι → ℤ) :=
  openFiber {i} E α

/-- The coordinate closed fiber `\overline{F}_i(E, α) = \overline{F}_{i}(E, α)`. -/
def coordClosedFiber (i : ι) (E : Set (ι → ℤ)) (α : ι → ℤ) : Set (ι → ℤ) :=
  closedFiber {i} E α

/-- The total fiber `F(E, α) = ⋃ i, F_i(E, α)` of `α` in `E`. -/
def fiber (E : Set (ι → ℤ)) (α : ι → ℤ) : Set (ι → ℤ) :=
  ⋃ i : ι, coordOpenFiber i E α

theorem openFiber_def (J : Finset ι) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    openFiber J E α = {β ∈ E | (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j < β j)} := rfl

theorem closedFiber_def (J : Finset ι) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    closedFiber J E α = {β ∈ E | (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j ≤ β j)} := rfl

theorem coordOpenFiber_def (i : ι) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    coordOpenFiber i E α = openFiber {i} E α := rfl

theorem coordClosedFiber_def (i : ι) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    coordClosedFiber i E α = closedFiber {i} E α := rfl

theorem fiber_def (E : Set (ι → ℤ)) (α : ι → ℤ) :
    fiber E α = ⋃ i : ι, coordOpenFiber i E α := rfl

@[simp]
theorem mem_openFiber_iff {J : Finset ι} {E : Set (ι → ℤ)} {α β : ι → ℤ} :
    β ∈ openFiber J E α ↔ β ∈ E ∧ (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j < β j) := Iff.rfl

@[simp]
theorem mem_closedFiber_iff {J : Finset ι} {E : Set (ι → ℤ)} {α β : ι → ℤ} :
    β ∈ closedFiber J E α ↔ β ∈ E ∧ (∀ j ∈ J, β j = α j) ∧ (∀ j ∉ J, α j ≤ β j) := Iff.rfl

@[simp]
theorem mem_coordOpenFiber_iff {i : ι} {E : Set (ι → ℤ)} {α β : ι → ℤ} :
    β ∈ coordOpenFiber i E α ↔ β ∈ E ∧ β i = α i ∧ ∀ j ≠ i, α j < β j := by
  simp only [coordOpenFiber, mem_openFiber_iff, Finset.mem_singleton, forall_eq]

@[simp]
theorem mem_coordClosedFiber_iff {i : ι} {E : Set (ι → ℤ)} {α β : ι → ℤ} :
    β ∈ coordClosedFiber i E α ↔ β ∈ E ∧ β i = α i ∧ ∀ j ≠ i, α j ≤ β j := by
  simp only [coordClosedFiber, mem_closedFiber_iff, Finset.mem_singleton, forall_eq]

@[simp]
theorem mem_fiber_iff {E : Set (ι → ℤ)} {α β : ι → ℤ} :
    β ∈ fiber E α ↔ ∃ i : ι, β ∈ coordOpenFiber i E α := Set.mem_iUnion

theorem openFiber_mono {J : Finset ι} {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) (α : ι → ℤ) :
    openFiber J E₁ α ⊆ openFiber J E₂ α := fun _ hβ ↦ ⟨h hβ.1, hβ.2⟩

theorem closedFiber_mono {J : Finset ι} {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) (α : ι → ℤ) :
    closedFiber J E₁ α ⊆ closedFiber J E₂ α := fun _ hβ ↦ ⟨h hβ.1, hβ.2⟩

theorem fiber_mono {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) (α : ι → ℤ) :
    fiber E₁ α ⊆ fiber E₂ α := fun _ hβ ↦ by
  obtain ⟨i, hi⟩ := mem_fiber_iff.mp hβ
  exact mem_fiber_iff.mpr ⟨i, openFiber_mono h α hi⟩

/-- The full-index open fiber `F_univ(E, α)` is `E ∩ {α}`. -/
theorem openFiber_univ [Fintype ι] (E : Set (ι → ℤ)) (α : ι → ℤ) :
    openFiber Finset.univ E α = E ∩ {α} := by
  ext β
  simp only [mem_openFiber_iff, Finset.mem_univ, forall_const, not_true_eq_false,
    IsEmpty.forall_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hE, h, _⟩ ↦ ⟨hE, funext h⟩, fun ⟨hE, h⟩ ↦ ⟨hE, fun j ↦ congrFun h j, fun _ ↦ trivial⟩⟩

@[simp]
theorem openFiber_univ_nonempty_iff [Fintype ι] {E : Set (ι → ℤ)} {α : ι → ℤ} :
    (openFiber Finset.univ E α).Nonempty ↔ α ∈ E := by
  rw [openFiber_univ]
  exact ⟨fun ⟨_, hE, hEq⟩ ↦ hEq ▸ hE, fun h ↦ ⟨α, h, rfl⟩⟩

theorem openFiber_translate (J : Finset ι) (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    openFiber J (translate v E) (v + α) = translate v (openFiber J E α) := by
  ext β
  simp only [mem_openFiber_iff, mem_translate_iff, Pi.add_apply, Pi.sub_apply]
  exact and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun _ _ ↦ by omega) (forall₂_congr fun _ _ ↦ by omega)

theorem closedFiber_translate (J : Finset ι) (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    closedFiber J (translate v E) (v + α) = translate v (closedFiber J E α) := by
  ext β
  simp only [mem_closedFiber_iff, mem_translate_iff, Pi.add_apply, Pi.sub_apply]
  exact and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun _ _ ↦ by omega) (forall₂_congr fun _ _ ↦ by omega)

theorem coordOpenFiber_translate (i : ι) (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    coordOpenFiber i (translate v E) (v + α) = translate v (coordOpenFiber i E α) :=
  openFiber_translate {i} v E α

theorem coordClosedFiber_translate (i : ι) (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    coordClosedFiber i (translate v E) (v + α) = translate v (coordClosedFiber i E α) :=
  closedFiber_translate {i} v E α

theorem fiber_translate (v : ι → ℤ) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    fiber (translate v E) (v + α) = translate v (fiber E α) := by
  ext β; simp only [mem_fiber_iff, mem_translate_iff, coordOpenFiber_translate]

/-- Expression of an open fiber over a nonempty subset `J` as the intersection of shifted
coordinate closed fibers. -/
theorem openFiber_eq_iInter_coordClosedFiber [Fintype ι] [DecidableEq ι]
    {J : Finset ι} (hJ : J.Nonempty) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    openFiber J E α = ⋂ i ∈ J, coordClosedFiber i E (α + indicatorVec Jᶜ) := by
  ext β
  simp only [mem_openFiber_iff, Set.mem_iInter, mem_coordClosedFiber_iff, Pi.add_apply]
  constructor
  · rintro ⟨hβE, heq, hlt⟩ i hi
    refine ⟨hβE, by simp [heq i hi, show i ∉ Jᶜ by simp [hi]], fun j _ ↦ ?_⟩
    by_cases hj : j ∈ J
    · simp [heq j hj, show j ∉ Jᶜ by simp [hj]]
    · rw [indicatorVec_apply_of_mem (by simp [hj])]; exact Int.add_one_le_iff.mpr (hlt j hj)
  · intro h
    obtain ⟨i₀, hi₀⟩ := hJ
    refine ⟨(h i₀ hi₀).1, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simpa [show j ∉ Jᶜ by simp [hj]] using (h j hj).2.1
    · have hle := (h i₀ hi₀).2.2 j (fun hji ↦ hj (hji ▸ hi₀))
      rw [indicatorVec_apply_of_mem (by simp [hj])] at hle
      exact Int.add_one_le_iff.mp hle

/-- Every coordinate open fiber coincides with a shifted coordinate closed fiber. -/
theorem coordOpenFiber_eq_coordClosedFiber (i : ι) (E : Set (ι → ℤ)) (α : ι → ℤ) :
    coordOpenFiber i E α = coordClosedFiber i E (α + 1 - basisVec i) := by
  ext β
  simp only [mem_coordOpenFiber_iff, mem_coordClosedFiber_iff, Pi.sub_apply, Pi.add_apply,
    Pi.one_apply, basisVec_apply_self, add_sub_cancel_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
  rw [basisVec_apply_of_ne hj, sub_zero, Int.add_one_le_iff]

/-- The total fiber of the Frobenius vector of a good value set is empty. -/
theorem IsGoodValueSet.fiber_frobenius_eq_empty [Finite ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) : fiber E hE.frobenius = ∅ := by
  have := Fintype.ofFinite ι
  classical
  ext β
  simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
  intro i hβ
  obtain ⟨hβE, hβi, hβgt⟩ := mem_coordOpenFiber_iff.mp hβ
  have hβi' : β i = hE.conductor i - 1 := by simpa using hβi
  have hβge : ∀ j ≠ i, hE.conductor j ≤ β j := fun j hj ↦ by
    have := hβgt j hj; simp only [frobenius_apply] at this; omega
  have hsub : {x | hE.conductor - basisVec i ≤ x} ⊆ E := by
    intro x hx
    have hxge : ∀ j ≠ i, hE.conductor j ≤ x j := fun j hj ↦ by
      have := hx j; simp only [Pi.sub_apply, basisVec_apply_of_ne hj, sub_zero] at this; exact this
    by_cases hxi : hE.conductor i ≤ x i
    · exact hE.mem_of_conductor_le fun j ↦ if hji : j = i then hji ▸ hxi else hxge j hji
    · have hxi_eq : x i = hE.conductor i - 1 := by
        have := hx i; simp only [Pi.sub_apply, basisVec_apply_self] at this; omega
      let y : ι → ℤ := fun k ↦ if k = i then hE.conductor i else x k
      have hyE : y ∈ E := hE.mem_of_conductor_le fun k ↦ by
        dsimp [y]; split_ifs with hki
        · exact hki ▸ le_rfl
        · exact hxge k hki
      have hstep : ∀ d : ℕ, ∀ z ∈ E, z i = hE.conductor i - 1 →
          (∀ k ≠ i, hE.conductor k ≤ z k) → z ≤ x →
          (∑ k : ι, (x k - z k).toNat) = d → x ∈ E := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro z hzE hzi hzc hzx hd
          by_cases hzx_eq : z = x
          · exact hzx_eq ▸ hzE
          · obtain ⟨j, hjlt⟩ : ∃ j : ι, z j < x j := by
              by_contra h; push Not at h; exact hzx_eq (le_antisymm hzx h)
            have hji : j ≠ i := fun h ↦ by subst h; omega
            let w : ι → ℤ := fun k ↦ if k = j then z j else max (z k) (hE.conductor k) + 1
            have hwE : w ∈ E := hE.mem_of_conductor_le fun k ↦ by
              dsimp [w]; split_ifs with hkj
              · exact hkj ▸ hzc j hji
              · have := le_max_right (z k) (hE.conductor k); omega
            have hwne : ∀ k ≠ j, z k < w k := fun k hkj ↦ by
              simp only [w, hkj, ↓reduceIte]; have := le_max_left (z k) (hE.conductor k); omega
            obtain ⟨z₀, hz₀E, hz₀j, _, hz₀eq⟩ := hE.exists_gt_of_eq hzE hwE
              (fun h ↦ ne_of_lt (hwne i hji.symm) (congrFun h i)) (i := j) (by simp [w])
            let z' : ι → ℤ := z₀ ⊓ y
            have hz₀_other : ∀ k ≠ j, z₀ k = z k := fun k hkj ↦ by
              have hlt := hwne k hkj
              rw [hz₀eq k hkj (ne_of_lt hlt), min_eq_left (le_of_lt hlt)]
            have hz'i : z' i = hE.conductor i - 1 := by
              simp only [z', Pi.inf_apply, hz₀_other i hji.symm, hzi, y, ↓reduceIte]
              exact min_eq_left (by omega)
            have hz'c : ∀ k ≠ i, hE.conductor k ≤ z' k := fun k hki ↦ by
              simp only [z', Pi.inf_apply, y, hki, ↓reduceIte]
              by_cases hkj : k = j
              · subst hkj; exact le_min (le_trans (hzc k hki) (le_of_lt hz₀j)) (hxge k hki)
              · rw [hz₀_other k hkj]; exact le_min (hzc k hki) (hxge k hki)
            have hz'x : z' ≤ x := fun k ↦ by
              by_cases hki : k = i
              · rw [hki, hz'i, hxi_eq]
              · simp only [z', Pi.inf_apply, y, hki, ↓reduceIte]; exact min_le_right _ _
            have hzz' : ∀ k, z k ≤ z' k := fun k ↦ by
              by_cases hki : k = i
              · rw [hki, hz'i, hzi]
              · simp only [z', Pi.inf_apply, y, hki, ↓reduceIte]
                by_cases hkj : k = j
                · subst hkj; exact le_min (le_of_lt hz₀j) (le_of_lt hjlt)
                · rw [hz₀_other k hkj]; exact le_min le_rfl (hzx k)
            have hzz'j : z j < z' j := by
              simp only [z', Pi.inf_apply, y, hji, ↓reduceIte]; exact lt_min hz₀j hjlt
            have hsum_lt : (∑ k : ι, (x k - z' k).toNat) < d := by
              rw [← hd]
              refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
              · have := hzz' k; have := hz'x k; omega
              · have := hz'x j; omega
            exact ih _ hsum_lt z' (hE.inf_mem hz₀E hyE) hz'i hz'c hz'x rfl
      let zinit : ι → ℤ := β ⊓ y
      have hziniti : zinit i = hE.conductor i - 1 := by
        simp only [zinit, Pi.inf_apply, hβi', y, ↓reduceIte]; exact min_eq_left (by omega)
      exact hstep _ zinit (hE.inf_mem hβE hyE) hziniti
        (fun k hki ↦ by
          simp only [zinit, Pi.inf_apply, y, hki, ↓reduceIte]
          exact le_min (hβge k hki) (hxge k hki))
        (fun k ↦ by
          by_cases hki : k = i
          · rw [hki, hziniti, hxi_eq]
          · simp only [zinit, Pi.inf_apply, y, hki, ↓reduceIte]; exact min_le_right _ _)
        rfl
  have hle := hE.conductor_le_of_forall_mem hsub i
  simp only [Pi.sub_apply, basisVec_apply_self] at hle
  omega

/-- If every coordinate closed fiber of `α` in a good value set `E` is nonempty, then `α ∈ E`. -/
theorem IsGoodValueSet.mem_of_forall_coordClosedFiber_nonempty [Finite ι] [Nonempty ι]
    {E : Set (ι → ℤ)} {α : ι → ℤ} (hE : IsGoodValueSet E)
    (h : ∀ i : ι, (coordClosedFiber i E α).Nonempty) : α ∈ E := by
  have := Fintype.ofFinite ι
  choose f hf using h
  have hf' : ∀ i : ι, f i ∈ E ∧ f i i = α i ∧ ∀ j ≠ i, α j ≤ f i j :=
    fun i ↦ (mem_coordClosedFiber_iff.mp (hf i))
  let y : ι → ℤ := Finset.univ.inf' Finset.univ_nonempty f
  have hyE : y ∈ E := finset_inf'_mem_of_inf_closed
    (fun _ ha _ hb ↦ hE.inf_mem ha hb) Finset.univ_nonempty (fun i _ ↦ (hf' i).1)
  have hyeq : y = α := by
    ext j
    dsimp [y]
    rw [eval_finset_inf']
    apply le_antisymm
    · exact le_trans (Finset.inf'_le (fun i ↦ f i j) (Finset.mem_univ j)) (le_of_eq (hf' j).2.1)
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      by_cases hji : j = i
      · subst hji; exact le_of_eq (hf' j).2.1.symm
      · exact (hf' i).2.2 j hji
  exact hyeq ▸ hyE

/-- If all shifted coordinate closed fibers over a nonempty subset `J` are nonempty in a good
value set `E`, then the open fiber `openFiber J E α` is nonempty. -/
theorem IsGoodValueSet.openFiber_nonempty_of_forall_coordClosedFiber_nonempty
    [Fintype ι] [DecidableEq ι] {E : Set (ι → ℤ)} {J : Finset ι} {α : ι → ℤ}
    (hE : IsGoodValueSet E) (hJ : J.Nonempty)
    (h : ∀ i ∈ J, (coordClosedFiber i E (α + indicatorVec Jᶜ)).Nonempty) :
    (openFiber J E α).Nonempty := by
  let f : ι → (ι → ℤ) := fun i ↦
    if hi : i ∈ J then Classical.choose (h i hi) else 0
  have hf : ∀ i ∈ J, f i ∈ E ∧ f i i = (α + indicatorVec Jᶜ) i ∧
      ∀ j ≠ i, (α + indicatorVec Jᶜ) j ≤ f i j := by
    intro i hi
    have hmem : f i ∈ coordClosedFiber i E (α + indicatorVec Jᶜ) := by
      simp only [f, dite_eq_left, hi]
      exact Classical.choose_spec (h i hi)
    exact mem_coordClosedFiber_iff.mp hmem
  let y : ι → ℤ := J.inf' hJ f
  have hyE : y ∈ E := finset_inf'_mem_of_inf_closed
    (fun _ ha _ hb ↦ hE.inf_mem ha hb) hJ (fun i hi ↦ (hf i hi).1)
  refine ⟨y, hyE, ?_, ?_⟩
  · intro j hj
    dsimp [y]
    rw [eval_finset_inf']
    have hj' : j ∉ Jᶜ := by simp [hj]
    apply le_antisymm
    · have h1 := (hf j hj).2.1
      simp only [Pi.add_apply, indicatorVec_apply_of_notMem hj', add_zero] at h1
      exact le_trans (Finset.inf'_le (fun i ↦ f i j) hj) (le_of_eq h1)
    · refine Finset.le_inf' _ _ fun i hi ↦ ?_
      by_cases hji : j = i
      · subst hji
        have h1 := (hf j hi).2.1
        simp only [Pi.add_apply, indicatorVec_apply_of_notMem hj', add_zero] at h1
        exact le_of_eq h1.symm
      · have h1 := (hf i hi).2.2 j hji
        simp only [Pi.add_apply, indicatorVec_apply_of_notMem hj', add_zero] at h1
        exact h1
  · intro j hj
    dsimp [y]
    rw [eval_finset_inf']
    have hj' : j ∈ Jᶜ := by simp [hj]
    have hle : α j + 1 ≤ J.inf' hJ (fun i ↦ f i j) := by
      refine Finset.le_inf' _ _ fun i hi ↦ ?_
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      have h1 := (hf i hi).2.2 j hji
      simp only [Pi.add_apply, indicatorVec_apply_of_mem hj'] at h1
      exact h1
    exact Int.add_one_le_iff.mp hle

/-- If a coordinate closed fiber `coordClosedFiber i E α` of a good value set `E` is empty, then
there exists `β : ι → ℤ` agreeing with `α` at `i`, strictly below `α` at all other coordinates,
whose total fiber `fiber E β` is empty. -/
theorem IsGoodValueSet.exists_coord_eq_and_lt_and_fiber_eq_empty [Finite ι] {E : Set (ι → ℤ)}
    {α : ι → ℤ} (hE : IsGoodValueSet E) (i : ι) (h : coordClosedFiber i E α = ∅) :
    ∃ β : ι → ℤ, β i = α i ∧ (∀ j ≠ i, β j < α j) ∧ fiber E β = ∅ := by
  have := Fintype.ofFinite ι
  classical
  let L : ι → ℤ := fun j ↦ min (α j - 1) (hE.minElem j - 1)
  let B : Set (ι → ℤ) :=
    {β | β i = α i ∧ (∀ j ≠ i, L j ≤ β j ∧ β j ≤ α j - 1) ∧ coordOpenFiber i E β = ∅}
  let β₀ : ι → ℤ := fun j ↦ if j = i then α i else α j - 1
  have hβ₀B : β₀ ∈ B := by
    refine ⟨by simp [β₀], fun j hj ↦ ?_, ?_⟩
    · simp only [β₀, hj, ↓reduceIte, L]; exact ⟨min_le_left _ _, le_rfl⟩
    · ext x
      simp only [mem_coordOpenFiber_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxE, hxi, hxgt⟩
      have hmem : x ∈ coordClosedFiber i E α := mem_coordClosedFiber_iff.mpr
        ⟨hxE, by simpa [β₀] using hxi, fun j hj ↦ by
          have := hxgt j hj; simp only [β₀, hj, ↓reduceIte] at this; omega⟩
      exact h.subset hmem
  have hBfin : B.Finite := by
    have hbox : (Set.pi Set.univ fun j ↦ if j = i then {α i} else Set.Icc (L j) (α j - 1)).Finite :=
      Set.Finite.pi fun j ↦ by
        split_ifs
        · exact Set.finite_singleton _
        · exact Set.finite_Icc _ _
    refine hbox.subset fun β hβ j _ ↦ ?_
    dsimp only; split_ifs with hji
    · subst hji; exact hβ.1
    · exact hβ.2.1 j hji
  obtain ⟨β, hβB, hβmin⟩ := Set.exists_min_image B (fun γ ↦ ∑ j : ι, γ j) hBfin ⟨β₀, hβ₀B⟩
  refine ⟨β, hβB.1, fun j hj ↦ by have := (hβB.2.1 j hj).2; omega, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
  intro k hxk
  by_cases hki : k = i
  · subst hki; exact hβB.2.2.subset hxk
  · obtain ⟨hxE, hxk_eq, hxk_gt⟩ := mem_coordOpenFiber_iff.mp hxk
    have hm_le : hE.minElem k ≤ β k := hxk_eq ▸ hE.minElem_le hxE k
    let β' : ι → ℤ := β - basisVec k
    have hβ'i : β' i = α i := by simp [β', basisVec_apply_of_ne (Ne.symm hki), hβB.1]
    have hβ'box : ∀ j ≠ i, L j ≤ β' j ∧ β' j ≤ α j - 1 := fun j hj ↦ by
      by_cases hjk : j = k
      · subst hjk
        have hupper := (hβB.2.1 j hj).2
        simp only [β', Pi.sub_apply, basisVec_apply_self, L]
        exact ⟨le_trans (min_le_right _ _) (by omega), by omega⟩
      · simp only [β', Pi.sub_apply, basisVec_apply_of_ne hjk, sub_zero]; exact hβB.2.1 j hj
    have hsum_lt : ∑ j : ι, β' j < ∑ j : ι, β j := by
      have hbasis : ∑ j : ι, basisVec k j = 1 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ basisVec_apply_of_ne hjk)
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        exact basisVec_apply_self k
      have hdiff : ∑ j : ι, β' j = (∑ j : ι, β j) - 1 := by
        simp only [β', Pi.sub_apply, Finset.sum_sub_distrib, hbasis]
      omega
    have hnonempty : (coordOpenFiber i E β').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact not_lt_of_ge (hβmin β' ⟨hβ'i, hβ'box, hempty⟩) hsum_lt
    obtain ⟨y, hyE, hyi, hygt⟩ := hnonempty.imp fun y hy ↦ mem_coordOpenFiber_iff.mp hy
    have hyk_ge : β k ≤ y k := by
      have := hygt k hki; simp only [β', Pi.sub_apply, basisVec_apply_self] at this; omega
    have hyk_eq : y k = β k := by
      by_contra hne
      have hyk_gt : β k < y k := lt_of_le_of_ne hyk_ge (Ne.symm hne)
      have hy_in : y ∈ coordOpenFiber i E β := mem_coordOpenFiber_iff.mpr
        ⟨hyE, by simpa [hβ'i, hβB.1] using hyi, fun l hl ↦ by
          by_cases hlk : l = k
          · exact hlk ▸ hyk_gt
          · have := hygt l hl; simpa [β', basisVec_apply_of_ne hlk] using this⟩
      exact hβB.2.2.subset hy_in
    have hyi_eq : y i = β i := by rw [hyi, hβ'i, hβB.1]
    have hxy_i : y i < x i := hyi_eq.symm ▸ hxk_gt i (Ne.symm hki)
    obtain ⟨z, hzE, hzk, hzge, hzeq⟩ := hE.exists_gt_of_eq hxE hyE
      (fun h ↦ ne_of_lt hxy_i (congrFun h i).symm) (hxk_eq.trans hyk_eq.symm)
    have hz_in : z ∈ coordOpenFiber i E β := mem_coordOpenFiber_iff.mpr
      ⟨hzE, by rw [hzeq i (Ne.symm hki) (ne_of_gt hxy_i), min_eq_right (le_of_lt hxy_i), hyi_eq],
        fun l hl ↦ by
          by_cases hlk : l = k
          · exact hlk ▸ (hxk_eq ▸ hzk)
          · have hyl : β l < y l := by
              have := hygt l hl; simpa [β', basisVec_apply_of_ne hlk] using this
            exact lt_of_lt_of_le (lt_min (hxk_gt l hlk) hyl) (hzge l hlk)⟩
    exact hβB.2.2.subset hz_in

end Fibers

section Witnesses

/-- Concrete good semigroup `{(0, 0)} ∪ {x : Fin 2 → ℤ | 2 ≤ x 0 ∧ 2 ≤ x 1}`. -/
def twoBranchSemigroup : Set (Fin 2 → ℤ) :=
  {x | x = 0 ∨ ∀ i, 2 ≤ x i}

theorem mem_twoBranchSemigroup_iff {x : Fin 2 → ℤ} :
    x ∈ twoBranchSemigroup ↔ x = 0 ∨ ∀ i, 2 ≤ x i :=
  Iff.rfl

/-- `twoBranchSemigroup` is a good semigroup in `Fin 2 → ℤ`. -/
theorem isGoodSemigroup_twoBranchSemigroup : IsGoodSemigroup twoBranchSemigroup := by
  refine ⟨⟨⟨0, fun _ ↦ 2, fun _ ↦ zero_le_two, ?_, ?_⟩, ?_, ?_⟩, Or.inl rfl, ?_⟩
  · intro x hx; exact Or.inr hx
  · rintro x (rfl | hx) i
    · exact le_rfl
    · have := hx i; simp only [Pi.zero_apply]; omega
  · rintro a (rfl | ha) b (rfl | hb)
    · exact Or.inl (by ext i; simp)
    · left; ext i; have := hb i; simp only [Pi.inf_apply, Pi.zero_apply]; omega
    · left; ext i; have := ha i; simp only [Pi.inf_apply, Pi.zero_apply]; omega
    · exact Or.inr fun i ↦ le_min (ha i) (hb i)
  · rintro a (rfl | ha) b (rfl | hb) hne i hi
    · exact absurd rfl hne
    · exfalso; have := hb i; simp only [Pi.zero_apply] at hi; omega
    · exfalso; have := ha i; simp only [Pi.zero_apply] at hi; omega
    · refine ⟨fun j ↦ if j = i then a i + 1 else min (a j) (b j), Or.inr fun j ↦ ?_, ?_, ?_, ?_⟩
      · dsimp only; split_ifs
        · have := ha i; omega
        · exact le_min (ha j) (hb j)
      · simp
      · intro j hj; simp [hj]
      · intro j hj _; simp [hj]
  · rintro a (rfl | ha) b (rfl | hb)
    · exact Or.inl (add_zero 0)
    · exact Or.inr (by simpa using hb)
    · exact Or.inr (by simpa using ha)
    · exact Or.inr fun i ↦ by have := ha i; have := hb i; dsimp; omega

/-- `twoBranchSemigroup` is a good semigroup ideal over itself. -/
theorem isGoodSemigroupIdeal_twoBranchSemigroup :
    IsGoodSemigroupIdeal twoBranchSemigroup twoBranchSemigroup :=
  isGoodSemigroup_twoBranchSemigroup.isGoodSemigroupIdeal_self

/-- Concrete subset of `Fin 2 → ℤ` satisfying `(E_0)` and `(E_1)` but failing `(E_3)`. -/
def nonGoodSet : Set (Fin 2 → ℤ) :=
  {x | x = 0 ∨ x = basisVec 1 ∨ ∀ i, 2 ≤ x i}

theorem mem_nonGoodSet_iff {x : Fin 2 → ℤ} :
    x ∈ nonGoodSet ↔ x = 0 ∨ x = basisVec 1 ∨ ∀ i, 2 ≤ x i :=
  Iff.rfl

/-- `nonGoodSet` is not a good value set because property `(E_3)` fails at `(0, 0)` and `(0, 1)`. -/
theorem not_isGoodValueSet_nonGoodSet : ¬ IsGoodValueSet nonGoodSet := by
  intro h
  have h0 : (0 : Fin 2 → ℤ) ∈ nonGoodSet := Or.inl rfl
  have h1 : basisVec (1 : Fin 2) ∈ nonGoodSet := Or.inr (Or.inl rfl)
  have hne : (0 : Fin 2 → ℤ) ≠ basisVec 1 := by
    intro heq; have := congrFun heq 1; simp at this
  have h0eq : (0 : Fin 2 → ℤ) 0 = basisVec (1 : Fin 2) 0 := by simp
  obtain ⟨c, hc, hc0, _, hceq⟩ := h.exists_gt_of_eq h0 h1 hne h0eq
  have h1ne : (0 : Fin 2 → ℤ) 1 ≠ basisVec (1 : Fin 2) 1 := by simp
  have hc1 : c 1 = 0 := by
    have := hceq 1 (by decide) h1ne
    simpa using this
  rcases hc with rfl | rfl | hcge
  · simp at hc0
  · simp at hc1
  · have := hcge 1; omega

end Witnesses

end GoodSemigroup
