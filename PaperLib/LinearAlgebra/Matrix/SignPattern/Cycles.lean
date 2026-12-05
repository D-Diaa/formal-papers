module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import PaperLib.LinearAlgebra.Matrix.SignPattern.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Composite Cycles, Principal Minor Expansions, and Singularity of Sign Patterns

This module develops composite-cycle combinatorics of sign patterns (`CompositeCycle`, `IsSimple`,
`twoCycle`, `IsNeg2Cycle`, `IsPos2Cycle`, `disjUnion`, `ofSubmatrix`, `restrict`, and
`maxCompositeCycleLength`), composite-cycle expansions of principal minors and characteristic
polynomials, combinatorial characterizations of sign singularity, sign nonsingularity, and allowing
singularity, and zero-submatrix bounds on rank, zero-eigenvalue multiplicity, and cycle lengths.

## Main declarations

- `PaperLib.Matrix.SignPattern.CompositeCycle`, `length`, `empty`, `entryProdSign`,
  `cycleSign`, `IsSimple`, `twoCycle`, `IsNeg2Cycle`, `IsPos2Cycle`, `disjUnion`, `ofSubmatrix`,
  `restrict`, `toSubmatrix`, `entryProd_real_eq`, `perm_sign_mul_entryProd_real_eq`:
  composite-cycle objects, simple/`2`-cycle predicates, and real matrix product signs.
- `PaperLib.Matrix.SignPattern.maxCompositeCycleLength`: maximum composite cycle length `m(P)`.
- `PaperLib.Matrix.SignPattern.principalMinor_eq_sum_compositeCycle`,
  `PaperLib.Matrix.SignPattern.principalMinorSum_eq_sum_compositeCycle`,
  `PaperLib.Matrix.SignPattern.det_eq_sum_compositeCycle`,
  `PaperLib.Matrix.SignPattern.principalMinorSum_eq_zero_of_maxCompositeCycleLength_lt`,
  `PaperLib.Matrix.SignPattern.X_pow_sub_maxCompositeCycleLength_dvd_charpoly`,
  `PaperLib.Matrix.SignPattern.sub_maxCompositeCycleLength_le_zero_rootMultiplicity`:
  principal minor and characteristic polynomial expansions.
- `PaperLib.Matrix.SignPattern.isSignSingular_iff_maxCompositeCycleLength_lt`,
  `PaperLib.Matrix.SignPattern.isSignNonsingular_iff_compositeCycle`,
  `PaperLib.Matrix.SignPattern.allowsSingularity_iff_compositeCycle`,
  `PaperLib.Matrix.SignPattern.det_pos_or_neg_of_isSignNonsingular`,
  `exists_compositeCycle_opposite_sign_of_allowsSingularity_not_isSignSingular` (in
  `PaperLib.Matrix.SignPattern`): combinatorial singularity characterizations and signed
  determinant corollaries.
- `PaperLib.Matrix.SignPattern.rank_le_of_submatrix_eq_zero`,
  `PaperLib.Matrix.SignPattern.sub_le_zero_rootMultiplicity_of_submatrix_eq_zero`,
  `PaperLib.Matrix.SignPattern.compositeCycle_length_le_of_submatrix_eq_zero`,
  `PaperLib.Matrix.SignPattern.maxCompositeCycleLength_le_of_submatrix_eq_zero`:
  rank, zero-eigenvalue multiplicity, and cycle-length bounds from zero submatrices.

## References

- Richard A. Brualdi and Bryan L. Shader, *Matrices of Sign-Solvable Linear Systems*, Cambridge
  University Press, 1995, `doi:10.1017/cbo9780511574733`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
-/

public section

open Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

namespace SignPattern

/-! ### Composite cycles and basic API -/

section CompositeCycle

variable {ι : Type*} {P : SignPattern ι}

/-- A composite cycle (cycle cover on a subset) in a sign pattern `P`, consisting of a finite
vertex subset `support`, a permutation `perm` of `support`, and the condition that every edge
`v ↦ perm v` has nonzero entry in `P`. -/
@[ext]
structure CompositeCycle (P : SignPattern ι) where
  /-- The finite subset of vertices spanned by the composite cycle. -/
  support : Finset ι
  /-- The permutation on `support` whose orbits form the constituent simple cycles. -/
  perm : Equiv.Perm support
  /-- Every directed edge `(v, perm v)` has a nonzero entry in `P`. -/
  nonzero : ∀ v : support, P v.1 (perm v).1 ≠ 0

namespace CompositeCycle

/-- Extensionality for `CompositeCycle` avoiding heterogeneous equality on `perm`. -/
theorem ext_val {Γ₁ Γ₂ : CompositeCycle P} (hsupp : Γ₁.support = Γ₂.support)
    (hperm : ∀ (v : ι) (hv : v ∈ Γ₁.support),
      (Γ₁.perm ⟨v, hv⟩).1 = (Γ₂.perm ⟨v, hsupp ▸ hv⟩).1) : Γ₁ = Γ₂ := by
  rcases Γ₁ with ⟨s₁, p₁, hn₁⟩; rcases Γ₂ with ⟨s₂, p₂, hn₂⟩
  dsimp only at hsupp hperm; subst hsupp; congr 1; ext v; exact hperm v.1 v.2

instance [DecidableEq ι] : DecidableEq (CompositeCycle P) := fun Γ₁ Γ₂ ↦
  decidable_of_iff
    (∃ h : Γ₁.support = Γ₂.support,
      ∀ v : Γ₁.support, (Γ₁.perm v).1 = (Γ₂.perm ⟨v.1, h ▸ v.2⟩).1)
    ⟨fun ⟨h, hp⟩ ↦ ext_val h fun v hv ↦ hp ⟨v, hv⟩, fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩⟩

instance [Fintype ι] [DecidableEq ι] : Fintype (CompositeCycle P) :=
  Fintype.ofEquiv {p : Σ α : Finset ι, Equiv.Perm α // ∀ v : p.1, P v.1 (p.2 v).1 ≠ 0}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩, invFun := fun Γ ↦ ⟨⟨Γ.support, Γ.perm⟩, Γ.nonzero⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The length of a composite cycle `Γ`, defined as the cardinality of its support. -/
def length (Γ : CompositeCycle P) : ℕ := Γ.support.card

theorem length_def (Γ : CompositeCycle P) : Γ.length = Γ.support.card := by rfl

theorem length_le_card [Fintype ι] (Γ : CompositeCycle P) : Γ.length ≤ Fintype.card ι :=
  Finset.card_le_univ Γ.support

/-- The empty composite cycle on `∅` with the identity permutation. -/
@[expose]
def empty (P : SignPattern ι) : CompositeCycle P where
  support := ∅
  perm := 1
  nonzero v := (Finset.notMem_empty v.1 v.2).elim

instance : Inhabited (CompositeCycle P) := ⟨empty P⟩

@[simp, grind =] theorem empty_support (P : SignPattern ι) : (empty P).support = ∅ := by rfl

@[simp, grind =] theorem empty_length (P : SignPattern ι) : (empty P).length = 0 := by rfl

theorem length_eq_zero_iff {Γ : CompositeCycle P} : Γ.length = 0 ↔ Γ = empty P :=
  ⟨fun h ↦ let hs := Finset.card_eq_zero.mp h
    ext_val hs fun v hv ↦ (Finset.notMem_empty v (hs ▸ hv)).elim,
   fun h ↦ h ▸ empty_length P⟩

theorem support_eq_empty_iff {Γ : CompositeCycle P} : Γ.support = ∅ ↔ Γ = empty P :=
  Finset.card_eq_zero.symm.trans length_eq_zero_iff

/-- The product of the sign entries `P v (Γ.perm v)` over all vertices in `Γ.support`. -/
@[expose]
def entryProdSign (Γ : CompositeCycle P) : SignType := ∏ v : Γ.support, P v.1 (Γ.perm v).1

theorem entryProdSign_def (Γ : CompositeCycle P) :
    Γ.entryProdSign = ∏ v : Γ.support, P v.1 (Γ.perm v).1 := by rfl

theorem entryProdSign_ne_zero (Γ : CompositeCycle P) : Γ.entryProdSign ≠ 0 :=
  (entryProdSign_def Γ ▸ Finset.prod_ne_zero_iff).mpr fun v _ ↦ Γ.nonzero v

theorem entryProdSign_eq_one_or_neg_one (Γ : CompositeCycle P) :
    Γ.entryProdSign = 1 ∨ Γ.entryProdSign = -1 := by
  rcases SignType.trichotomy Γ.entryProdSign with h | h | h
  · exact Or.inr h
  · exact (Γ.entryProdSign_ne_zero h).elim
  · exact Or.inl h

@[simp, grind =]
theorem entryProdSign_empty (P : SignPattern ι) : (empty P).entryProdSign = 1 := by
  have hEmpty : IsEmpty (empty P).support := ⟨fun v ↦ Finset.notMem_empty v.1 v.2⟩
  rw [entryProdSign_def, Fintype.prod_empty]

/-- The cycle sign `sgn(Γ) = ε(Γ.perm) * ∏ v ∈ Γ.support, P v (Γ.perm v)` of `Γ`. -/
def cycleSign [DecidableEq ι] (Γ : CompositeCycle P) : SignType :=
  SignType.sign (Equiv.Perm.sign Γ.perm : ℤ) * Γ.entryProdSign

theorem cycleSign_def [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.cycleSign = SignType.sign (Equiv.Perm.sign Γ.perm : ℤ) * Γ.entryProdSign := by rfl

theorem cycleSign_ne_zero [DecidableEq ι] (Γ : CompositeCycle P) : Γ.cycleSign ≠ 0 :=
  cycleSign_def Γ ▸ mul_ne_zero (sign_ne_zero.mpr (Units.ne_zero _)) Γ.entryProdSign_ne_zero

theorem cycleSign_eq_one_or_neg_one [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.cycleSign = 1 ∨ Γ.cycleSign = -1 := by
  rcases SignType.trichotomy Γ.cycleSign with h | h | h
  · exact Or.inr h
  · exact (Γ.cycleSign_ne_zero h).elim
  · exact Or.inl h

@[simp, grind =]
theorem cycleSign_empty [DecidableEq ι] (P : SignPattern ι) : (empty P).cycleSign = 1 := by
  have hsub : Subsingleton (empty P).support := ⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
  rw [cycleSign_def, entryProdSign_empty, mul_one, Subsingleton.elim (empty P).perm 1,
    Equiv.Perm.sign_one, Units.val_one, sign_one]

theorem coe_cycleSign_int [DecidableEq ι] (Γ : CompositeCycle P) :
    (Γ.cycleSign : ℤ) = (Equiv.Perm.sign Γ.perm : ℤ) * (Γ.entryProdSign : ℤ) := by
  rw [cycleSign_def, SignType.coe_mul]; congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign Γ.perm) with h | h <;> simp [h]

theorem coe_cycleSign_real [DecidableEq ι] (Γ : CompositeCycle P) :
    (Γ.cycleSign : ℝ) = ((Equiv.Perm.sign Γ.perm : ℤ) : ℝ) * (Γ.entryProdSign : ℝ) := by
  rw [← SignType.intCast_cast Γ.cycleSign, Γ.coe_cycleSign_int]; push_cast; rfl

/-- A composite cycle `Γ` is simple if its support is nonempty and `Γ.perm` acts as a single
cycle on all of `Γ.support` (`IsCycleOn Set.univ`), which includes length-`1` loops and agrees with
`Γ.perm.IsCycle ∧ Γ.perm.support = Finset.univ` for `2 ≤ Γ.length`. -/
@[expose]
def IsSimple (Γ : CompositeCycle P) : Prop := Γ.support.Nonempty ∧ Γ.perm.IsCycleOn Set.univ

theorem isSimple_def (Γ : CompositeCycle P) :
    Γ.IsSimple ↔ Γ.support.Nonempty ∧ Γ.perm.IsCycleOn Set.univ := Iff.rfl

@[grind =]
theorem isSimple_iff (Γ : CompositeCycle P) :
    Γ.IsSimple ↔ Γ.support.Nonempty ∧ ∀ x y : Γ.support, Γ.perm.SameCycle x y := by
  rw [isSimple_def, Equiv.Perm.IsCycleOn]
  have hbij : Set.BijOn Γ.perm Set.univ Set.univ :=
    ⟨fun _ _ ↦ Set.mem_univ _, Γ.perm.injective.injOn,
      fun y _ ↦ ⟨Γ.perm.symm y, Set.mem_univ _, Γ.perm.apply_symm_apply y⟩⟩
  simp [hbij]

theorem not_isSimple_empty (P : SignPattern ι) : ¬ (empty P).IsSimple := by
  rw [isSimple_def]; simp

/-- Every composite cycle of length `1` (a loop) is simple. -/
theorem isSimple_of_length_eq_one {Γ : CompositeCycle P} (h : Γ.length = 1) : Γ.IsSimple :=
  have hsub : Subsingleton Γ.support := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [Fintype.card_coe, ← length_def, h])
  ⟨Finset.card_pos.mp (by rw [← length_def, h]; exact zero_lt_one),
    Equiv.Perm.isCycleOn_of_subsingleton Γ.perm Set.univ⟩

/-- For `2 ≤ Γ.length`, `Γ.IsSimple` holds iff `Γ.perm` is a cycle with full support on
`Γ.support`. -/
theorem isSimple_iff_isCycle_and_support_eq_univ [DecidableEq ι] {Γ : CompositeCycle P}
    (h2 : 2 ≤ Γ.length) : Γ.IsSimple ↔ Γ.perm.IsCycle ∧ Γ.perm.support = Finset.univ := by
  have hnt : Nontrivial Γ.support := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_coe, ← length_def]; omega)
  have hne : Γ.support.Nonempty := Finset.card_pos.mp (by rw [← length_def]; omega)
  rw [isSimple_def]; constructor
  · rintro ⟨_, hcyc⟩
    have hsupp : Γ.perm.support = Finset.univ := by
      ext x; simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      exact hcyc.apply_ne Set.nontrivial_univ (Set.mem_univ x)
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨⟨⟨x₀, hx₀⟩, hcyc.apply_ne Set.nontrivial_univ (Set.mem_univ _),
      fun y _ ↦ hcyc.2 (Set.mem_univ _) (Set.mem_univ _)⟩, hsupp⟩
  · rintro ⟨hcyc, hsupp⟩
    refine ⟨hne, ⟨fun _ _ ↦ Set.mem_univ _, Γ.perm.injective.injOn,
      fun y _ ↦ ⟨Γ.perm.symm y, Set.mem_univ _, Γ.perm.apply_symm_apply y⟩⟩, fun x _ y _ ↦ ?_⟩
    exact hcyc.sameCycle (Equiv.Perm.mem_support.mp (hsupp.symm ▸ Finset.mem_univ x))
      (Equiv.Perm.mem_support.mp (hsupp.symm ▸ Finset.mem_univ y))

/-- For a simple composite cycle `Γ`, `Equiv.Perm.sign Γ.perm = (-1) ^ (Γ.length - 1)`. -/
theorem IsSimple.perm_sign [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple) :
    Equiv.Perm.sign Γ.perm = (-1 : ℤˣ) ^ (Γ.length - 1) := by
  have hpos : 1 ≤ Γ.length := Finset.Nonempty.card_pos h.1
  rcases eq_or_lt_of_le hpos with h1 | h2
  · have hsub : Subsingleton Γ.support := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_coe, ← length_def, ← h1])
    simp [Subsingleton.elim Γ.perm 1, ← h1]
  · obtain ⟨hcyc, hsupp⟩ := (isSimple_iff_isCycle_and_support_eq_univ h2).mp h
    rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, Finset.card_univ, Fintype.card_coe, ← length_def]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    rw [hm, Nat.add_sub_cancel, pow_add, pow_one]; simp

/-- The cycle sign of a simple composite cycle `Γ` equals `(-1) ^ (Γ.length - 1) * Γ.entryProdSign`.
-/
theorem cycleSign_of_isSimple [DecidableEq ι] {Γ : CompositeCycle P} (h : Γ.IsSimple) :
    Γ.cycleSign = (-1 : SignType) ^ (Γ.length - 1) * Γ.entryProdSign := by
  rw [cycleSign_def, h.perm_sign]; congr 1; simp [sign_pow]

/-- Construct a simple `2`-cycle `(u, v)` from distinct vertices `u ≠ v` with `P u v ≠ 0` and
`P v u ≠ 0`. -/
def twoCycle [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0) :
    CompositeCycle P where
  support := {u, v}
  perm := Equiv.swap ⟨u, Finset.mem_insert_self u {v}⟩
    ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  nonzero x := by
    by_cases hxu : x.1 = u
    · rw [show x = ⟨u, Finset.mem_insert_self u {v}⟩ from Subtype.ext hxu, Equiv.swap_apply_left]
      exact hpuv
    · have hxv := Finset.mem_singleton.mp ((Finset.mem_insert.mp x.2).resolve_left hxu)
      have _ := huv
      rw [show x = ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ from
        Subtype.ext hxv, Equiv.swap_apply_right]; exact hpvu

@[simp, grind =] theorem twoCycle_support [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).support = {u, v} := by rfl

@[simp, grind =] theorem twoCycle_length [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).length = 2 := by
  rw [length_def, twoCycle_support, Finset.card_pair huv]

theorem twoCycle_isSimple [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).IsSimple := by
  rw [isSimple_iff_isCycle_and_support_eq_univ (by simp [twoCycle_length huv])]
  have hne : (⟨u, Finset.mem_insert_self u {v}⟩ : ({u, v} : Finset ι)) ≠
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩ :=
    fun h ↦ huv (congrArg Subtype.val h)
  refine ⟨Equiv.Perm.isCycle_swap hne, ?_⟩
  change (Equiv.swap (⟨u, _⟩ : ({u, v} : Finset ι)) ⟨v, _⟩).support = Finset.univ
  rw [Equiv.Perm.support_swap hne]; ext ⟨x, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Finset.mem_univ, iff_true]
  exact Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp

@[simp, grind =]
theorem twoCycle_entryProdSign [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).entryProdSign = P.edgeSign u v := by
  rw [entryProdSign_def, edgeSign_apply]
  let au : (twoCycle huv hpuv hpvu).support := ⟨u, Finset.mem_insert_self u {v}⟩
  let av : (twoCycle huv hpuv hpvu).support :=
    ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
  have hsub : (Finset.univ : Finset (twoCycle huv hpuv hpvu).support) = {au, av} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, au, av]
    have hx' : x ∈ ({u, v} : Finset ι) := hx
    exact (Finset.mem_insert.mp hx').elim (fun h ↦ Or.inl (Subtype.ext h))
      fun h ↦ Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  have hne : au ≠ av := fun h ↦ huv (congrArg Subtype.val h)
  change (Finset.univ : Finset (twoCycle huv hpuv hpvu).support).prod
    (fun x ↦ P x.1 ((twoCycle huv hpuv hpvu).perm x).1) = P u v * P v u
  rw [hsub, Finset.prod_pair hne]
  have h1 : ((twoCycle huv hpuv hpvu).perm au).1 = v :=
    congrArg Subtype.val (Equiv.swap_apply_left au av)
  have h2 : ((twoCycle huv hpuv hpvu).perm av).1 = u :=
    congrArg Subtype.val (Equiv.swap_apply_right au av)
  rw [h1, h2]

@[simp, grind =]
theorem twoCycle_cycleSign [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).cycleSign = -(P.edgeSign u v) := by
  rw [cycleSign_of_isSimple (twoCycle_isSimple huv hpuv hpvu), twoCycle_length,
    twoCycle_entryProdSign]; simp

/-- A composite cycle is a negative `2`-cycle if it is simple of length `2` and has sign `-1`. -/
@[expose]
def IsNeg2Cycle [DecidableEq ι] (Γ : CompositeCycle P) : Prop :=
  Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = -1

theorem isNeg2Cycle_def [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsNeg2Cycle ↔ Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = -1 := Iff.rfl

@[grind =] theorem isNeg2Cycle_iff [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsNeg2Cycle ↔ Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = -1 := Iff.rfl

/-- A composite cycle is a positive `2`-cycle if it is simple of length `2` and has sign `1`. -/
@[expose]
def IsPos2Cycle [DecidableEq ι] (Γ : CompositeCycle P) : Prop :=
  Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = 1

theorem isPos2Cycle_def [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsPos2Cycle ↔ Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = 1 := Iff.rfl

@[grind =] theorem isPos2Cycle_iff [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsPos2Cycle ↔ Γ.IsSimple ∧ Γ.length = 2 ∧ Γ.cycleSign = 1 := Iff.rfl

theorem twoCycle_isNeg2Cycle_iff [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).IsNeg2Cycle ↔ P.edgeSign u v = 1 := by
  rw [isNeg2Cycle_iff, twoCycle_length, twoCycle_cycleSign]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using congrArg Neg.neg h,
    fun h ↦ ⟨twoCycle_isSimple huv hpuv hpvu, rfl, by rw [h]⟩⟩

theorem twoCycle_isPos2Cycle_iff [DecidableEq ι] {u v : ι} (huv : u ≠ v) (hpuv : P u v ≠ 0)
    (hpvu : P v u ≠ 0) : (twoCycle huv hpuv hpvu).IsPos2Cycle ↔ P.edgeSign u v = -1 := by
  rw [isPos2Cycle_iff, twoCycle_length, twoCycle_cycleSign]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using congrArg Neg.neg h,
    fun h ↦ ⟨twoCycle_isSimple huv hpuv hpvu, rfl, by rw [h]; simp⟩⟩

private lemma eq_twoCycle_of_isSimple_of_length_eq_two [DecidableEq ι] {Γ : CompositeCycle P}
    (hsimp : Γ.IsSimple) (hlen : Γ.length = 2) :
    ∃ (u v : ι) (huv : u ≠ v) (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0),
      Γ = twoCycle huv hpuv hpvu := by
  obtain ⟨u, v, huv, hsupp⟩ := Finset.card_eq_two.mp (Γ.length_def ▸ hlen)
  have hu : u ∈ Γ.support := hsupp ▸ Finset.mem_insert_self u {v}
  have hv : v ∈ Γ.support := hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hnt : Set.Nontrivial (Set.univ : Set Γ.support) :=
    ⟨⟨u, hu⟩, Set.mem_univ _, ⟨v, hv⟩, Set.mem_univ _, fun h ↦ huv (congrArg Subtype.val h)⟩
  have hperm_u : (Γ.perm ⟨u, hu⟩).1 = v := (Finset.mem_insert.mp
    (hsupp ▸ (Γ.perm ⟨u, hu⟩).2)).elim (fun h ↦
      ((Γ.isSimple_def.mp hsimp).2.apply_ne hnt (Set.mem_univ _) (Subtype.ext h)).elim)
      Finset.mem_singleton.mp
  have hperm_v : (Γ.perm ⟨v, hv⟩).1 = u := (Finset.mem_insert.mp
    (hsupp ▸ (Γ.perm ⟨v, hv⟩).2)).elim id fun h ↦ ((Γ.isSimple_def.mp hsimp).2.apply_ne hnt
      (Set.mem_univ _) (Subtype.ext (Finset.mem_singleton.mp h))).elim
  have hpuv : P u v ≠ 0 := by simpa [hperm_u] using Γ.nonzero ⟨u, hu⟩
  have hpvu : P v u ≠ 0 := by simpa [hperm_v] using Γ.nonzero ⟨v, hv⟩
  refine ⟨u, v, huv, hpuv, hpvu, ext_val hsupp fun w hw ↦ ?_⟩
  rcases Finset.mem_insert.mp (hsupp ▸ hw) with hwu | hwv
  · subst hwu; rw [show (⟨w, hw⟩ : Γ.support) = ⟨w, hu⟩ from rfl, hperm_u]
    exact congrArg Subtype.val (Equiv.swap_apply_left
      (⟨w, Finset.mem_insert_self w {v}⟩ : ({w, v} : Finset ι))
      ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩).symm
  · obtain rfl := Finset.mem_singleton.mp hwv
    rw [show (⟨w, hw⟩ : Γ.support) = ⟨w, hv⟩ from rfl, hperm_v]
    exact congrArg Subtype.val (Equiv.swap_apply_right
      (⟨u, Finset.mem_insert_self u {w}⟩ : ({u, w} : Finset ι))
      ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩).symm

/-- A composite cycle is a negative `2`-cycle if and only if it equals `twoCycle huv hpuv hpvu`
for some edge `(u, v)` with `P.edgeSign u v = 1`. -/
theorem isNeg2Cycle_iff_exists_twoCycle [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsNeg2Cycle ↔ ∃ (u v : ι) (huv : u ≠ v) (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0),
      Γ = twoCycle huv hpuv hpvu ∧ P.edgeSign u v = 1 :=
  ⟨fun ⟨hs, hl, hsg⟩ ↦
    let ⟨u, v, huv, hp1, hp2, h⟩ := eq_twoCycle_of_isSimple_of_length_eq_two hs hl
    ⟨u, v, huv, hp1, hp2, h, (twoCycle_isNeg2Cycle_iff huv hp1 hp2).mp (h ▸ ⟨hs, hl, hsg⟩)⟩,
   fun ⟨_, _, huv, hp1, hp2, h, he⟩ ↦ h ▸ (twoCycle_isNeg2Cycle_iff huv hp1 hp2).mpr he⟩

/-- A composite cycle is a positive `2`-cycle if and only if it equals `twoCycle huv hpuv hpvu`
for some edge `(u, v)` with `P.edgeSign u v = -1`. -/
theorem isPos2Cycle_iff_exists_twoCycle [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.IsPos2Cycle ↔ ∃ (u v : ι) (huv : u ≠ v) (hpuv : P u v ≠ 0) (hpvu : P v u ≠ 0),
      Γ = twoCycle huv hpuv hpvu ∧ P.edgeSign u v = -1 :=
  ⟨fun ⟨hs, hl, hsg⟩ ↦
    let ⟨u, v, huv, hp1, hp2, h⟩ := eq_twoCycle_of_isSimple_of_length_eq_two hs hl
    ⟨u, v, huv, hp1, hp2, h, (twoCycle_isPos2Cycle_iff huv hp1 hp2).mp (h ▸ ⟨hs, hl, hsg⟩)⟩,
   fun ⟨_, _, huv, hp1, hp2, h, he⟩ ↦ h ▸ (twoCycle_isPos2Cycle_iff huv hp1 hp2).mpr he⟩

/-- Disjoint union of two vertex-disjoint composite cycles `Γ₁` and `Γ₂`. -/
@[expose]
def disjUnion [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) : CompositeCycle P where
  support := Γ₁.support.disjUnion Γ₂.support hdisj
  perm :=
    { toFun := fun v ↦ if hv : v.1 ∈ Γ₁.support then
          ⟨(Γ₁.perm ⟨v.1, hv⟩).1, Finset.mem_disjUnion.mpr (Or.inl (Γ₁.perm ⟨v.1, hv⟩).2)⟩
        else let hv2 := (Finset.mem_disjUnion.mp v.2).resolve_left hv
          ⟨(Γ₂.perm ⟨v.1, hv2⟩).1, Finset.mem_disjUnion.mpr (Or.inr (Γ₂.perm ⟨v.1, hv2⟩).2)⟩
      invFun := fun v ↦ if hv : v.1 ∈ Γ₁.support then
          ⟨(Γ₁.perm.symm ⟨v.1, hv⟩).1,
            Finset.mem_disjUnion.mpr (Or.inl (Γ₁.perm.symm ⟨v.1, hv⟩).2)⟩
        else let hv2 := (Finset.mem_disjUnion.mp v.2).resolve_left hv
          ⟨(Γ₂.perm.symm ⟨v.1, hv2⟩).1,
            Finset.mem_disjUnion.mpr (Or.inr (Γ₂.perm.symm ⟨v.1, hv2⟩).2)⟩
      left_inv := fun v ↦ Subtype.ext (by
        by_cases hv : v.1 ∈ Γ₁.support
        · simp [hv, (Γ₁.perm ⟨v.1, hv⟩).2]
        · simp [hv, Finset.disjoint_right.mp hdisj
            (Γ₂.perm ⟨v.1, (Finset.mem_disjUnion.mp v.2).resolve_left hv⟩).2])
      right_inv := fun v ↦ Subtype.ext (by
        by_cases hv : v.1 ∈ Γ₁.support
        · simp [hv, (Γ₁.perm.symm ⟨v.1, hv⟩).2]
        · simp [hv, Finset.disjoint_right.mp hdisj
            (Γ₂.perm.symm ⟨v.1, (Finset.mem_disjUnion.mp v.2).resolve_left hv⟩).2]) }
  nonzero v := by
    by_cases hv : v.1 ∈ Γ₁.support
    · simpa [hv] using Γ₁.nonzero ⟨v.1, hv⟩
    · simpa [hv] using Γ₂.nonzero ⟨v.1, (Finset.mem_disjUnion.mp v.2).resolve_left hv⟩

@[simp, grind =] theorem disjUnion_support [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).support = Γ₁.support.disjUnion Γ₂.support hdisj := by rfl

@[simp, grind =] theorem disjUnion_length [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).length = Γ₁.length + Γ₂.length := by
  rw [length_def, disjUnion_support, Finset.card_disjUnion, length_def, length_def]

theorem disjUnion_perm_val_left [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) {v : ι} (hv : v ∈ (Γ₁.disjUnion Γ₂ hdisj).support)
    (hv1 : v ∈ Γ₁.support) :
    ((Γ₁.disjUnion Γ₂ hdisj).perm ⟨v, hv⟩).1 = (Γ₁.perm ⟨v, hv1⟩).1 := by
  have hv' : v ∈ Γ₁.support.disjUnion Γ₂.support hdisj := hv
  change (if h : v ∈ Γ₁.support then
    (⟨(Γ₁.perm ⟨v, h⟩).1, Finset.mem_disjUnion.mpr (Or.inl (Γ₁.perm ⟨v, h⟩).2)⟩ :
      ↥(Γ₁.support.disjUnion Γ₂.support hdisj))
    else let hv2 := (Finset.mem_disjUnion.mp hv').resolve_left h
    ⟨(Γ₂.perm ⟨v, hv2⟩).1, Finset.mem_disjUnion.mpr (Or.inr (Γ₂.perm ⟨v, hv2⟩).2)⟩).1 =
    (Γ₁.perm ⟨v, hv1⟩).1
  split_ifs; rfl

theorem disjUnion_perm_val_right [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) {v : ι} (hv : v ∈ (Γ₁.disjUnion Γ₂ hdisj).support)
    (hv2 : v ∈ Γ₂.support) :
    ((Γ₁.disjUnion Γ₂ hdisj).perm ⟨v, hv⟩).1 = (Γ₂.perm ⟨v, hv2⟩).1 := by
  have hv' : v ∈ Γ₁.support.disjUnion Γ₂.support hdisj := hv
  change (if h : v ∈ Γ₁.support then
    (⟨(Γ₁.perm ⟨v, h⟩).1, Finset.mem_disjUnion.mpr (Or.inl (Γ₁.perm ⟨v, h⟩).2)⟩ :
      ↥(Γ₁.support.disjUnion Γ₂.support hdisj))
    else let hv2' := (Finset.mem_disjUnion.mp hv').resolve_left h
    ⟨(Γ₂.perm ⟨v, hv2'⟩).1, Finset.mem_disjUnion.mpr (Or.inr (Γ₂.perm ⟨v, hv2'⟩).2)⟩).1 =
    (Γ₂.perm ⟨v, hv2⟩).1
  split_ifs with h
  · exact (Finset.disjoint_left.mp hdisj h hv2).elim
  · rfl

@[simp, grind =]
theorem disjUnion_entryProdSign [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).entryProdSign = Γ₁.entryProdSign * Γ₂.entryProdSign := by
  rw [entryProdSign_def, entryProdSign_def, entryProdSign_def]
  let f (Γ : CompositeCycle P) (x : ι) : SignType :=
    if hx : x ∈ Γ.support then P x (Γ.perm ⟨x, hx⟩).1 else 1
  have hprod (Γ : CompositeCycle P) :
      (∏ v : Γ.support, P v.1 (Γ.perm v).1) = ∏ x ∈ Γ.support, f Γ x := by
    rw [← Finset.prod_attach Γ.support (f Γ)]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [f, v.2]
  rw [hprod, hprod, hprod, disjUnion_support, Finset.prod_disjUnion hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hmem : x ∈ (Γ₁.disjUnion Γ₂ hdisj).support := by
      rw [disjUnion_support]; exact Finset.mem_disjUnion.mpr (Or.inl hx)
    simp only [f]; split_ifs; rw [disjUnion_perm_val_left Γ₁ Γ₂ hdisj hmem hx]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hmem : x ∈ (Γ₁.disjUnion Γ₂ hdisj).support := by
      rw [disjUnion_support]; exact Finset.mem_disjUnion.mpr (Or.inr hx)
    simp only [f]; split_ifs; rw [disjUnion_perm_val_right Γ₁ Γ₂ hdisj hmem hx]

@[simp, grind =]
theorem disjUnion_cycleSign [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    (Γ₁.disjUnion Γ₂ hdisj).cycleSign = Γ₁.cycleSign * Γ₂.cycleSign := by
  rw [cycleSign_def, cycleSign_def, cycleSign_def, disjUnion_entryProdSign]
  let e : ↥Γ₁.support ⊕ ↥Γ₂.support ≃ ↥(Γ₁.support.disjUnion Γ₂.support hdisj) :=
    { toFun := fun
        | .inl x => ⟨x.1, Finset.mem_disjUnion.mpr (Or.inl x.2)⟩
        | .inr y => ⟨y.1, Finset.mem_disjUnion.mpr (Or.inr y.2)⟩
      invFun := fun z ↦ if hz : z.1 ∈ Γ₁.support then .inl ⟨z.1, hz⟩
        else .inr ⟨z.1, (Finset.mem_disjUnion.mp z.2).resolve_left hz⟩
      left_inv := fun
        | .inl x => by simp [x.2]
        | .inr y => by simp [Finset.disjoint_right.mp hdisj y.2]
      right_inv := fun z ↦ Subtype.ext (by by_cases hz : z.1 ∈ Γ₁.support <;> simp [hz]) }
  have hperm : (Γ₁.disjUnion Γ₂ hdisj).perm =
      e.permCongr (Equiv.Perm.sumCongr Γ₁.perm Γ₂.perm) := by
    ext ⟨v, hv⟩
    have hv' : v ∈ Γ₁.support.disjUnion Γ₂.support hdisj := hv
    change ((Γ₁.disjUnion Γ₂ hdisj).perm ⟨v, hv⟩).1 =
      (e.permCongr (Equiv.Perm.sumCongr Γ₁.perm Γ₂.perm) ⟨v, hv'⟩).1
    rw [Equiv.permCongr_apply]
    rcases Finset.mem_disjUnion.mp hv' with hv1 | hv2
    · rw [disjUnion_perm_val_left Γ₁ Γ₂ hdisj hv hv1,
        show e.symm ⟨v, hv'⟩ = .inl ⟨v, hv1⟩ by simp [e, hv1],
        Equiv.Perm.sumCongr_apply, Sum.map_inl]; rfl
    · rw [disjUnion_perm_val_right Γ₁ Γ₂ hdisj hv hv2,
        show e.symm ⟨v, hv'⟩ = .inr ⟨v, hv2⟩ by simp [e, Finset.disjoint_right.mp hdisj hv2],
        Equiv.Perm.sumCongr_apply, Sum.map_inr]; rfl
  have hsign : Equiv.Perm.sign (Γ₁.disjUnion Γ₂ hdisj).perm =
      Equiv.Perm.sign Γ₁.perm * Equiv.Perm.sign Γ₂.perm := by
    rw [hperm]; exact (Equiv.Perm.sign_permCongr e _).trans (Equiv.Perm.sign_sumCongr _ _)
  rw [hsign, Units.val_mul, sign_mul]; ac_rfl

theorem disjUnion_comm [DecidableEq ι] (Γ₁ Γ₂ : CompositeCycle P)
    (hdisj : Disjoint Γ₁.support Γ₂.support) :
    Γ₁.disjUnion Γ₂ hdisj = Γ₂.disjUnion Γ₁ hdisj.symm := by
  refine ext_val (Finset.disjUnion_comm Γ₁.support Γ₂.support hdisj) fun v hv ↦ ?_
  have hv' : v ∈ Γ₁.support.disjUnion Γ₂.support hdisj := hv
  rcases Finset.mem_disjUnion.mp hv' with hv1 | hv2
  · rw [disjUnion_perm_val_left Γ₁ Γ₂ hdisj hv hv1, disjUnion_perm_val_right Γ₂ Γ₁ _ _ hv1]
  · rw [disjUnion_perm_val_right Γ₁ Γ₂ hdisj hv hv2, disjUnion_perm_val_left Γ₂ Γ₁ _ _ hv2]

@[simp]
theorem disjUnion_empty_left [DecidableEq ι] (Γ : CompositeCycle P) :
    (empty P).disjUnion Γ (Finset.disjoint_empty_left Γ.support) = Γ := by
  refine ext_val (Finset.empty_disjUnion Γ.support) fun v hv ↦ ?_
  have hv' : v ∈ (empty P).support.disjUnion Γ.support (Finset.disjoint_empty_left Γ.support) := hv
  exact disjUnion_perm_val_right (empty P) Γ _ hv
    ((Finset.mem_disjUnion.mp hv').resolve_left (Finset.notMem_empty v))

@[simp]
theorem disjUnion_empty_right [DecidableEq ι] (Γ : CompositeCycle P) :
    Γ.disjUnion (empty P) (Finset.disjoint_empty_right Γ.support) = Γ := by
  refine ext_val (Finset.disjUnion_empty Γ.support) fun v hv ↦ ?_
  have hv' : v ∈ Γ.support.disjUnion (empty P).support (Finset.disjoint_empty_right Γ.support) := hv
  exact disjUnion_perm_val_left Γ (empty P) _ hv
    ((Finset.mem_disjUnion.mp hv').resolve_right (Finset.notMem_empty v))

/-- Lift a composite cycle in a principal submatrix `P.submatrix e e` along `e : κ ↪ ι`. -/
@[expose]
noncomputable def ofSubmatrix {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    CompositeCycle P where
  support := Γ.support.map e
  perm := (Γ.support.equivMap e).permCongr Γ.perm
  nonzero v := by
    rcases v with ⟨x, hx⟩; obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    have hinv : (Γ.support.equivMap e).symm ⟨e u, hx⟩ = ⟨u, hu⟩ :=
      (Γ.support.equivMap e).symm_apply_eq.mpr rfl
    rw [Equiv.permCongr_apply, hinv]; exact Γ.nonzero ⟨u, hu⟩

@[simp, grind =] theorem ofSubmatrix_support {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) : (ofSubmatrix e Γ).support = Γ.support.map e := by rfl

@[simp, grind =] theorem ofSubmatrix_length {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) : (ofSubmatrix e Γ).length = Γ.length := by
  rw [length_def, ofSubmatrix_support, Finset.card_map, length_def]

@[simp, grind =]
theorem ofSubmatrix_entryProdSign {κ : Type*} (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).entryProdSign = Γ.entryProdSign := by
  rw [entryProdSign_def, entryProdSign_def]
  let φ := Γ.support.equivMap e
  refine (Fintype.prod_equiv φ (fun u ↦ P (e u.1) (e (Γ.perm u).1))
    (fun v ↦ P v.1 ((ofSubmatrix e Γ).perm v).1) fun u ↦ ?_).symm
  have hp : (ofSubmatrix e Γ).perm (φ u) = φ (Γ.perm u) := by
    change (φ.permCongr Γ.perm) (φ u) = φ (Γ.perm u)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [hp]; rfl

@[simp, grind =]
theorem ofSubmatrix_cycleSign [DecidableEq ι] {κ : Type*} [DecidableEq κ] (e : κ ↪ ι)
    (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).cycleSign = Γ.cycleSign := by
  rw [cycleSign_def, cycleSign_def, ofSubmatrix_entryProdSign]
  have hsign : Equiv.Perm.sign (ofSubmatrix e Γ).perm = Equiv.Perm.sign Γ.perm := by
    dsimp [ofSubmatrix]; exact Equiv.Perm.sign_permCongr _ _
  rw [hsign]

@[grind =]
theorem ofSubmatrix_isSimple {κ : Type*} (e : κ ↪ ι) (Γ : CompositeCycle (P.submatrix e e)) :
    (ofSubmatrix e Γ).IsSimple ↔ Γ.IsSimple := by
  rw [isSimple_iff, isSimple_iff]
  refine and_congr (by rw [ofSubmatrix_support, Finset.map_nonempty]) ?_
  let φ := Γ.support.equivMap e
  have hpow (k : ℤ) (x : Γ.support) :
      ((ofSubmatrix e Γ).perm ^ k) (φ x) = φ ((Γ.perm ^ k) x) := by
    change ((φ.permCongrHom Γ.perm) ^ k) (φ x) = φ ((Γ.perm ^ k) x)
    rw [← map_zpow (Equiv.permCongrHom φ) Γ.perm k]
    change (φ.permCongr (Γ.perm ^ k)) (φ x) = φ ((Γ.perm ^ k) x)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · intro h x y; obtain ⟨k, hk⟩ := h (φ x) (φ y)
    exact ⟨k, φ.injective ((hpow k x).symm.trans hk)⟩
  · intro h x y
    let x' : ↥(Γ.support.map e) := x; let y' : ↥(Γ.support.map e) := y
    obtain ⟨k, hk⟩ := h (φ.symm x') (φ.symm y')
    refine ⟨k, ?_⟩
    have hx : x' = φ (φ.symm x') := (Equiv.apply_symm_apply φ x').symm
    have hy : y' = φ (φ.symm y') := (Equiv.apply_symm_apply φ y').symm
    change ((ofSubmatrix e Γ).perm ^ k) x' = y'
    rw [hx, hpow k (φ.symm x'), hk, ← hy]

/-- Two-sided invariance of a `Γ.perm`-forward-invariant subset `s`. -/
theorem perm_mem_iff_of_subset (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) (v : Γ.support) :
    (Γ.perm v).1 ∈ s ↔ v.1 ∈ s := by
  classical
  let T : Finset Γ.support := Finset.univ.filter fun u : Γ.support ↦ u.1 ∈ s
  have himg : T.image Γ.perm = T := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs x (Finset.mem_filter.mp hx).2⟩)
    (by rw [Finset.card_image_of_injective T Γ.perm.injective])
  refine ⟨fun hperm ↦ ?_, hs v⟩
  have hmem : Γ.perm v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm⟩
  rw [← himg] at hmem
  obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hmem
  rw [← Γ.perm.injective hu_eq]; exact (Finset.mem_filter.mp hu).2

/-- Restrict `Γ` to a `Γ.perm`-invariant subset `s`, giving a composite cycle on `Γ.support ∩ s`.
-/
@[expose]
def restrict [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) : CompositeCycle P :=
  let e : {v : Γ.support // v.1 ∈ s} ≃ ↥(Γ.support ∩ s) :=
    { toFun := fun v ↦ ⟨v.1.1, Finset.mem_inter.mpr ⟨v.1.2, v.2⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, (Finset.mem_inter.mp v.2).1⟩, (Finset.mem_inter.mp v.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { support := Γ.support ∩ s
    perm := e.permCongr (Γ.perm.subtypePerm (perm_mem_iff_of_subset Γ s hs))
    nonzero := fun v ↦ by
      simpa [e, Equiv.permCongr_apply] using Γ.nonzero ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ }

@[simp, grind =] theorem restrict_support [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) :
    (Γ.restrict s hs).support = Γ.support ∩ s := by rfl

@[simp, grind =] theorem restrict_length [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) :
    (Γ.restrict s hs).length = (Γ.support ∩ s).card := by rfl

theorem restrict_support_subset [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) :
    (Γ.restrict s hs).support ⊆ s := Finset.inter_subset_right

theorem restrict_perm_val [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) {v : ι}
    (hv : v ∈ (Γ.restrict s hs).support) :
    ((Γ.restrict s hs).perm ⟨v, hv⟩).1 =
      (Γ.perm ⟨v, (Finset.mem_inter.mp ((restrict_support Γ s hs) ▸ hv)).1⟩).1 := by
  rfl

theorem perm_mem_sdiff_of_subset [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) (v : Γ.support) (hv : v.1 ∈ Γ.support \ s) :
    (Γ.perm v).1 ∈ Γ.support \ s :=
  Finset.mem_sdiff.mpr ⟨(Γ.perm v).2, fun hmem ↦ (Finset.mem_sdiff.mp hv).2
    ((perm_mem_iff_of_subset Γ s hs v).mp hmem)⟩

theorem disjUnion_restrict_sdiff [DecidableEq ι] (Γ : CompositeCycle P) (s : Finset ι)
    (hs : ∀ v : Γ.support, v.1 ∈ s → (Γ.perm v).1 ∈ s) :
    (Γ.restrict s hs).disjUnion (Γ.restrict (Γ.support \ s) (perm_mem_sdiff_of_subset Γ s hs))
      (Finset.disjoint_iff_inter_eq_empty.mpr (by ext x; simp)) = Γ := by
  refine ext_val (by ext x; simp) fun v hv ↦ ?_
  have hvΓ : v ∈ Γ.support := by
    rw [disjUnion_support, Finset.mem_disjUnion] at hv
    rcases hv with h | h <;> exact (Finset.mem_inter.mp h).1
  by_cases hvs : v ∈ s
  · have hvi : v ∈ (Γ.restrict s hs).support := Finset.mem_inter.mpr ⟨hvΓ, hvs⟩
    rw [disjUnion_perm_val_left _ _ _ hv hvi, restrict_perm_val]
  · have hvr : v ∈ (Γ.restrict (Γ.support \ s) (perm_mem_sdiff_of_subset Γ s hs)).support :=
      Finset.mem_inter.mpr ⟨hvΓ, Finset.mem_sdiff.mpr ⟨hvΓ, hvs⟩⟩
    rw [disjUnion_perm_val_right _ _ _ hv hvr, restrict_perm_val]

/-- Pull back a composite cycle `Γ` whose support lies in `s` to
`CompositeCycle (P.submatrix (Subtype.val : s → ι) Subtype.val)`. -/
def toSubmatrix (Γ : CompositeCycle P) (s : Finset ι)
    (hs : Γ.support ⊆ s) : CompositeCycle (P.submatrix (Subtype.val : s → ι) Subtype.val) :=
  let emb : Γ.support ↪ s :=
    ⟨fun v ↦ ⟨v.1, hs v.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → ι) h)⟩
  let supSub : Finset s := Finset.univ.map emb
  let φ : ↥Γ.support ≃ ↥supSub :=
    { toFun := fun v ↦ ⟨emb v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      invFun := fun u ↦ ⟨u.1.1, by
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp u.2; exact (congrArg (Subtype.val : s → ι) hv) ▸ v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { support := supSub, perm := φ.permCongr Γ.perm
    nonzero := fun u ↦ by
      have h1 : (φ.permCongr Γ.perm u).1.1 = (Γ.perm (φ.symm u)).1 := by
        rw [Equiv.permCongr_apply]; rfl
      rw [Matrix.submatrix_apply, h1]; exact Γ.nonzero (φ.symm u) }

@[simp]
theorem ofSubmatrix_toSubmatrix (Γ : CompositeCycle P) (s : Finset ι)
    (hs : Γ.support ⊆ s) :
    ofSubmatrix ⟨Subtype.val, Subtype.val_injective⟩ (Γ.toSubmatrix s hs) = Γ := by
  let e : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hsupp : (ofSubmatrix e (Γ.toSubmatrix s hs)).support = Γ.support := by
    ext x
    simp only [ofSubmatrix_support, toSubmatrix, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and, e]
    refine ⟨?_, fun hx ↦ ⟨⟨x, hs hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
    rintro ⟨a, ⟨b, rfl⟩, rfl⟩; exact b.2
  refine ext_val hsupp fun v hv ↦ ?_
  have hvΓ : v ∈ Γ.support := hsupp ▸ hv
  let x : (Γ.toSubmatrix s hs).support :=
    ⟨⟨v, hs hvΓ⟩, Finset.mem_map.mpr ⟨⟨v, hvΓ⟩, Finset.mem_univ _, rfl⟩⟩
  let φ := (Γ.toSubmatrix s hs).support.equivMap e
  have hp : (ofSubmatrix e (Γ.toSubmatrix s hs)).perm (φ x) = φ ((Γ.toSubmatrix s hs).perm x) := by
    change (φ.permCongr (Γ.toSubmatrix s hs).perm) (φ x) = φ ((Γ.toSubmatrix s hs).perm x)
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact congrArg (fun z : ↥((Γ.toSubmatrix s hs).support.map e) ↦ z.1) hp

/-- Entry product of `B ∈ P.qualitativeClass` along `Γ` equals `Γ.entryProdSign` times the product
of absolute entry weights. -/
theorem entryProd_real_eq {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) (Γ : CompositeCycle P) :
    ∏ v : Γ.support, B v.1 (Γ.perm v).1 =
      (Γ.entryProdSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
  have hpoint (v : Γ.support) :
      B v.1 (Γ.perm v).1 = (P v.1 (Γ.perm v).1 : ℝ) * |B v.1 (Γ.perm v).1| := by
    rw [← hB v.1 (Γ.perm v).1, sign_mul_abs]
  rw [Finset.prod_congr rfl (fun v _ ↦ hpoint v), Finset.prod_mul_distrib]
  congr 1
  exact (map_prod (SignType.castHom (α := ℝ)) (fun v : Γ.support ↦ P v.1 (Γ.perm v).1)
    Finset.univ).symm

/-- Signed entry product of `B ∈ P.qualitativeClass` along `Γ` equals `Γ.cycleSign` times the
product of absolute entry weights. -/
theorem perm_sign_mul_entryProd_real_eq [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) (Γ : CompositeCycle P) :
    ((Equiv.Perm.sign Γ.perm : ℤ) : ℝ) * ∏ v : Γ.support, B v.1 (Γ.perm v).1 =
      (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
  rw [entryProd_real_eq hB Γ, ← mul_assoc, ← coe_cycleSign_real]

theorem prod_abs_pos_of_mem_qualitativeClass {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass)
    (Γ : CompositeCycle P) : 0 < ∏ v : Γ.support, |B v.1 (Γ.perm v).1| :=
  Finset.prod_pos fun v _ ↦ abs_pos.mpr fun hzero ↦
    Γ.nonzero v (by have hs := hB v.1 (Γ.perm v).1; rw [hzero, sign_zero] at hs; exact hs.symm)

end CompositeCycle

end CompositeCycle

/-! ### Maximum composite cycle length -/

section MaxLength

variable {ι : Type*}

/-- The maximum composite cycle length `m(P)` of a sign pattern `P` on a finite index type. -/
noncomputable def maxCompositeCycleLength (P : SignPattern ι) : ℕ :=
  sSup {k | ∃ Γ : CompositeCycle P, Γ.length = k}

theorem maxCompositeCycleLength_def (P : SignPattern ι) :
    P.maxCompositeCycleLength = sSup {k | ∃ Γ : CompositeCycle P, Γ.length = k} := by rfl

private lemma nonempty_compositeCycle_length_set (P : SignPattern ι) :
    {k | ∃ Γ : CompositeCycle P, Γ.length = k}.Nonempty :=
  ⟨0, CompositeCycle.empty P, CompositeCycle.empty_length P⟩

private lemma bddAbove_compositeCycle_length_set [Finite ι] (P : SignPattern ι) :
    BddAbove {k | ∃ Γ : CompositeCycle P, Γ.length = k} := by
  cases nonempty_fintype ι
  exact ⟨Fintype.card ι, fun _ ⟨Γ, h⟩ ↦ h ▸ Γ.length_le_card⟩

/-- There exists a composite cycle in `P` attaining `P.maxCompositeCycleLength`. -/
theorem exists_compositeCycle_length_eq_maxCompositeCycleLength [Finite ι] (P : SignPattern ι) :
    ∃ Γ : CompositeCycle P, Γ.length = P.maxCompositeCycleLength :=
  Nat.sSup_mem (nonempty_compositeCycle_length_set P) (bddAbove_compositeCycle_length_set P)

/-- Every composite cycle in `P` has length at most `P.maxCompositeCycleLength`. -/
theorem length_le_maxCompositeCycleLength [Finite ι] {P : SignPattern ι} (Γ : CompositeCycle P) :
    Γ.length ≤ P.maxCompositeCycleLength :=
  le_csSup (bddAbove_compositeCycle_length_set P) ⟨Γ, rfl⟩

/-- The maximum composite cycle length of `P` is at most `Fintype.card ι`. -/
theorem maxCompositeCycleLength_le_card [Fintype ι] (P : SignPattern ι) :
    P.maxCompositeCycleLength ≤ Fintype.card ι :=
  let ⟨Γ, hΓ⟩ := P.exists_compositeCycle_length_eq_maxCompositeCycleLength
  hΓ ▸ Γ.length_le_card

/-- `P` admits a spanning composite cycle iff `P.maxCompositeCycleLength = Fintype.card ι`. -/
theorem exists_compositeCycle_length_eq_card_iff [Fintype ι] (P : SignPattern ι) :
    (∃ Γ : CompositeCycle P, Γ.length = Fintype.card ι) ↔
      P.maxCompositeCycleLength = Fintype.card ι :=
  ⟨fun ⟨Γ, hΓ⟩ ↦ le_antisymm P.maxCompositeCycleLength_le_card
     (hΓ ▸ length_le_maxCompositeCycleLength Γ),
   fun h ↦ let ⟨Γ, hΓ⟩ := P.exists_compositeCycle_length_eq_maxCompositeCycleLength
     ⟨Γ, hΓ.trans h⟩⟩

end MaxLength

/-! ### Principal minor and characteristic polynomial expansions -/

section PrincipalMinorCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Composite-cycle expansion of an individual principal minor `B.principalMinor α` for any real
matrix `B ∈ P.qualitativeClass`. -/
theorem principalMinor_eq_sum_compositeCycle {P : SignPattern ι} {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) (α : Finset ι) :
    B.principalMinor α =
      ∑ Γ ∈ (Finset.univ : Finset (CompositeCycle P)) with Γ.support = α,
        (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
  rw [Matrix.principalMinor_def, ← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm α ↦ ∀ v : α, P v.1 (σ v).1 ≠ 0)]
  have hzero :
      (∑ σ ∈ Finset.univ with ¬ ∀ v : α, P v.1 (σ v).1 ≠ 0,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ v : α, B v.1 (σ v).1) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v : α, P v.1 (σ v).1 = 0 := by simpa [Finset.mem_filter] using hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (sign_eq_zero_iff.mp ((hB v.1 (σ v).1).trans hv)),
      mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun σ hσ ↦ ⟨α, σ, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ eq_of_heq (CompositeCycle.ext_iff.mp h).2)
    (fun Γ hΓ ↦ by
      have hsup : Γ.support = α := (Finset.mem_filter.mp hΓ).2
      rcases Γ with ⟨s, p, hn⟩; dsimp only at hsup; subst hsup
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩)
    (fun σ hσ ↦ CompositeCycle.perm_sign_mul_entryProd_real_eq hB
      ⟨α, σ, (Finset.mem_filter.mp hσ).2⟩)

/-- Composite-cycle expansion of `B.principalMinorSum k` for `B ∈ P.qualitativeClass`. -/
theorem principalMinorSum_eq_sum_compositeCycle {P : SignPattern ι} {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) (k : ℕ) :
    B.principalMinorSum k =
      ∑ Γ ∈ (Finset.univ : Finset (CompositeCycle P)) with Γ.length = k,
        (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
  rw [Matrix.principalMinorSum_def]
  simp_rw [principalMinor_eq_sum_compositeCycle hB]
  have hfilt : ∀ α ∈ Finset.univ.powersetCard k,
      ((Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.support = α) =
        ((Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = k).filter
          fun Γ ↦ Γ.support = α := fun α hα ↦ by
    ext Γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨by rw [CompositeCycle.length_def, h, (Finset.mem_powersetCard.mp hα).2], h⟩,
      fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl fun α hα ↦ by rw [hfilt α hα]]
  exact Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = k)
    (t := Finset.univ.powersetCard k) (g := fun Γ : CompositeCycle P ↦ Γ.support)
    (fun Γ hΓ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hΓ).2⟩)
    (fun Γ : CompositeCycle P ↦ (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|)

/-- Composite-cycle expansion of `B.det` for `B ∈ P.qualitativeClass`. -/
theorem det_eq_sum_compositeCycle {P : SignPattern ι} {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) :
    B.det =
      ∑ Γ ∈ (Finset.univ : Finset (CompositeCycle P)) with Γ.length = Fintype.card ι,
        (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
  rw [← Matrix.principalMinorSum_card B, principalMinorSum_eq_sum_compositeCycle hB]

/-- Every principal minor sum `B.principalMinorSum k` with `k > P.maxCompositeCycleLength`
vanishes for all `B ∈ P.qualitativeClass`. -/
theorem principalMinorSum_eq_zero_of_maxCompositeCycleLength_lt {P : SignPattern ι}
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) {k : ℕ}
    (hk : P.maxCompositeCycleLength < k) : B.principalMinorSum k = 0 := by
  rw [principalMinorSum_eq_sum_compositeCycle hB k]
  refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
  have hle := length_le_maxCompositeCycleLength Γ
  have heq : Γ.length = k := (Finset.mem_filter.mp hΓ).2
  omega

/-- Characteristic polynomial expansion of a real matrix `A` in terms of `principalMinorSum`. -/
theorem charpoly_eq_sum_principalMinorSum (A : Matrix ι ι ℝ) :
    A.charpoly =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        Polynomial.C ((-1 : ℝ) ^ k * A.principalMinorSum k) *
          Polynomial.X ^ (Fintype.card ι - k) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow A.charpoly, A.charpoly_natDegree_eq_dim]
  rw [← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [Nat.succ_sub_one, Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Truncated characteristic polynomial expansion up to `P.maxCompositeCycleLength` for
`B ∈ P.qualitativeClass`. -/
theorem charpoly_eq_sum_principalMinorSum_le_maxCompositeCycleLength {P : SignPattern ι}
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) :
    B.charpoly =
      ∑ k ∈ Finset.range (P.maxCompositeCycleLength + 1),
        Polynomial.C ((-1 : ℝ) ^ k * B.principalMinorSum k) *
          Polynomial.X ^ (Fintype.card ι - k) := by
  rw [charpoly_eq_sum_principalMinorSum B]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ P.maxCompositeCycleLength_le_card))
    fun k hk hnot ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk hnot
  rw [principalMinorSum_eq_zero_of_maxCompositeCycleLength_lt hB hnot, mul_zero,
    Polynomial.C_0, zero_mul]

/-- Every coefficient of `B.charpoly` below degree `Fintype.card ι - P.maxCompositeCycleLength`
vanishes for `B ∈ P.qualitativeClass`. -/
theorem coeff_charpoly_eq_zero_of_lt_sub_maxCompositeCycleLength {P : SignPattern ι}
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) {j : ℕ}
    (hj : j < Fintype.card ι - P.maxCompositeCycleLength) : B.charpoly.coeff j = 0 := by
  set k := Fintype.card ι - j
  have hk_le : k ≤ Fintype.card ι := Nat.sub_le _ _
  have hsub : Fintype.card ι - k = j := Nat.sub_sub_self (le_trans hj.le (Nat.sub_le _ _))
  have hlt : P.maxCompositeCycleLength < k := by omega
  rw [← hsub, Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum B hk_le,
    principalMinorSum_eq_zero_of_maxCompositeCycleLength_lt hB hlt, mul_zero]

/-- `X ^ (Fintype.card ι - P.maxCompositeCycleLength)` divides `B.charpoly` for every
`B ∈ P.qualitativeClass`. -/
theorem X_pow_sub_maxCompositeCycleLength_dvd_charpoly {P : SignPattern ι} {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) :
    Polynomial.X ^ (Fintype.card ι - P.maxCompositeCycleLength) ∣ B.charpoly :=
  Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦
    coeff_charpoly_eq_zero_of_lt_sub_maxCompositeCycleLength hB hd

/-- The algebraic multiplicity of `0` as an eigenvalue of `B ∈ P.qualitativeClass` is at least
`Fintype.card ι - P.maxCompositeCycleLength`. -/
theorem sub_maxCompositeCycleLength_le_zero_rootMultiplicity {P : SignPattern ι}
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) :
    Fintype.card ι - P.maxCompositeCycleLength ≤ B.charpoly.rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff B.charpoly_monic.ne_zero]
  simpa using X_pow_sub_maxCompositeCycleLength_dvd_charpoly hB

end PrincipalMinorCharpoly

/-! ### Singularity characterizations and signed determinant corollaries -/

section SingularityCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_signType_cast_eq_one {s : SignType} (hs : s ≠ 0) : |(s : ℝ)| = 1 := by
  cases s with | zero => exact (hs rfl).elim | pos => simp | neg => simp

/-- Given a spanning composite cycle `Γ₀` of length `Fintype.card ι` in `P`, there exists a
realization `B ∈ P.qualitativeClass` whose determinant has strict sign `Γ₀.cycleSign`. -/
theorem exists_mem_qualitativeClass_sign_det_eq {P : SignPattern ι} (Γ₀ : CompositeCycle P)
    (hΓ₀ : Γ₀.length = Fintype.card ι) :
    ∃ B ∈ P.qualitativeClass, SignType.sign B.det = Γ₀.cycleSign := by
  let n := Fintype.card ι
  let t : ℝ := (Fintype.card (CompositeCycle P) + 2 : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_one : 1 ≤ t := by simp [t]; linarith
  have hsupp₀ : Γ₀.support = Finset.univ := Finset.eq_univ_of_card _ hΓ₀
  let next₀ : ι → ι := fun u ↦ (Γ₀.perm ⟨u, hsupp₀ ▸ Finset.mem_univ u⟩).1
  let B : Matrix ι ι ℝ := Matrix.of fun u v ↦
    if v = next₀ u then t * (P u v : ℝ) else (P u v : ℝ)
  have hB : B ∈ P.qualitativeClass := fun u v ↦ by
    dsimp [B]; split_ifs
    · rw [sign_mul, sign_pos ht_pos, one_mul]; cases P u v <;> simp
    · cases P u v <;> simp
  refine ⟨B, hB, ?_⟩
  have hterm₀ :
      (Γ₀.cycleSign : ℝ) * ∏ v : Γ₀.support, |B v.1 (Γ₀.perm v).1| =
        (Γ₀.cycleSign : ℝ) * t ^ n := by
    congr 1
    have hfac (v : Γ₀.support) : |B v.1 (Γ₀.perm v).1| = t := by
      have hnv : (Γ₀.perm v).1 = next₀ v.1 := rfl
      dsimp [B]; rw [ite_eq_left hnv, abs_mul, abs_of_pos ht_pos,
        abs_signType_cast_eq_one (Γ₀.nonzero v), mul_one]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← CompositeCycle.length_def, hΓ₀]; rfl
  let S := (Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = n
  have hmem₀ : Γ₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ₀⟩
  have hdet : B.det = (Γ₀.cycleSign : ℝ) * t ^ n +
      ∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
    rw [det_eq_sum_compositeCycle hB]; change ∑ Γ ∈ S, _ = _
    rw [← Finset.add_sum_erase S _ hmem₀, hterm₀]
  have hbound :
      abs (∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) <
        t ^ n := by
    by_cases hS : (S.erase Γ₀).Nonempty
    · obtain ⟨Γ₁, hΓ₁⟩ := hS
      have hΓ₁_ne : Γ₁ ≠ Γ₀ := (Finset.mem_erase.mp hΓ₁).1
      have hΓ₁_len : Γ₁.length = n := (Finset.mem_filter.mp (Finset.mem_erase.mp hΓ₁).2).2
      have hn_pos : 1 ≤ n := by
        by_contra hn0; have hn' : n = 0 := by omega
        exact hΓ₁_ne ((CompositeCycle.length_eq_zero_iff.mp (hΓ₁_len.trans hn')).trans
          (CompositeCycle.length_eq_zero_iff.mp (hΓ₀.trans hn')).symm)
      have hterm_bound : ∀ Γ ∈ S.erase Γ₀,
          abs ((Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) ≤ t ^ (n - 1) := by
        intro Γ hΓ
        have hΓ_ne : Γ ≠ Γ₀ := (Finset.mem_erase.mp hΓ).1
        have hΓ_len : Γ.length = n := (Finset.mem_filter.mp (Finset.mem_erase.mp hΓ).2).2
        have hsupp : Γ.support = Finset.univ := Finset.eq_univ_of_card _ hΓ_len
        have hdiff : ∃ v₀ : Γ.support, (Γ.perm v₀).1 ≠ next₀ v₀.1 := by
          by_contra hsame; push Not at hsame
          exact hΓ_ne (CompositeCycle.ext_val (hsupp.trans hsupp₀.symm) fun u hu ↦ by
            simpa [next₀] using hsame ⟨u, hu⟩)
        obtain ⟨v₀, hv₀⟩ := hdiff
        rw [abs_mul, abs_signType_cast_eq_one Γ.cycleSign_ne_zero, one_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hv₀_val : |B v₀.1 (Γ.perm v₀).1| = 1 := by
          dsimp [B]; rw [ite_eq_right hv₀, abs_signType_cast_eq_one (Γ.nonzero v₀)]
        rw [hv₀_val, one_mul]
        have hle_t : ∀ v : Γ.support, |B v.1 (Γ.perm v).1| ≤ t := fun v ↦ by
          dsimp [B]; split_ifs
          · rw [abs_mul, abs_of_pos ht_pos, abs_signType_cast_eq_one (Γ.nonzero v), mul_one]
          · rw [abs_signType_cast_eq_one (Γ.nonzero v)]; exact ht_one
        calc ∏ v ∈ Finset.univ.erase v₀, |B v.1 (Γ.perm v).1|
            ≤ ∏ _ ∈ Finset.univ.erase v₀, t :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun v _ ↦ hle_t v)
          _ = t ^ (n - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
                Finset.card_univ, Fintype.card_coe, ← CompositeCycle.length_def, hΓ_len]
      calc abs (∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|)
          ≤ ∑ Γ ∈ S.erase Γ₀,
              abs ((Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ S.erase Γ₀, t ^ (n - 1) := Finset.sum_le_sum hterm_bound
        _ = ((S.erase Γ₀).card : ℝ) * t ^ (n - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < t * t ^ (n - 1) := mul_lt_mul_of_pos_right (by
            have hcard : ((S.erase Γ₀).card : ℝ) ≤ Fintype.card (CompositeCycle P) := by
              exact_mod_cast Finset.card_le_univ (S.erase Γ₀)
            linarith) (pow_pos ht_pos _)
        _ = t ^ n := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_pos
            rw [hm, Nat.add_sub_cancel, pow_succ']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, abs_zero]
      exact pow_pos ht_pos n
  rcases abs_lt.mp hbound with ⟨hlo, hhi⟩
  rcases Γ₀.cycleSign_eq_one_or_neg_one with hsign | hsign
  · rw [hsign]; refine sign_pos ?_; rw [hdet, hsign, SignType.coe_one, one_mul]; linarith
  · rw [hsign]; refine sign_neg ?_; rw [hdet, hsign, SignType.coe_neg_one, neg_one_mul]; linarith

private lemma sign_det_eq_of_forall_cycleSign_eq {P : SignPattern ι} {Γ₀ : CompositeCycle P}
    (hΓ₀ : Γ₀.length = Fintype.card ι)
    (hsame : ∀ Γ : CompositeCycle P, Γ.length = Fintype.card ι → Γ.cycleSign = Γ₀.cycleSign)
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) :
    SignType.sign B.det = Γ₀.cycleSign := by
  rw [det_eq_sum_compositeCycle hB]
  let S := (Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = Fintype.card ι
  have hSne : S.Nonempty := ⟨Γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ₀⟩⟩
  refine sign_sum hSne Γ₀.cycleSign fun Γ hΓ ↦ ?_
  rw [sign_mul, sign_pos (Γ.prod_abs_pos_of_mem_qualitativeClass hB), mul_one,
    hsame Γ (Finset.mem_filter.mp hΓ).2]
  cases Γ₀.cycleSign <;> simp

/-- A sign pattern `P` is sign-singular if and only if it admits no composite cycle of full length
`Fintype.card ι`. -/
theorem isSignSingular_iff_isEmpty_compositeCycle (P : SignPattern ι) :
    P.IsSignSingular ↔ ∀ Γ : CompositeCycle P, Γ.length ≠ Fintype.card ι := by
  rw [isSignSingular_iff]
  refine ⟨fun hsing Γ hlen ↦ ?_, fun hno B hB ↦ ?_⟩
  · obtain ⟨B, hB, hdet⟩ := exists_mem_qualitativeClass_sign_det_eq Γ hlen
    rw [hsing B hB, sign_zero] at hdet; exact Γ.cycleSign_ne_zero hdet.symm
  · rw [det_eq_sum_compositeCycle hB]
    exact Finset.sum_eq_zero fun Γ hΓ ↦ (hno Γ (Finset.mem_filter.mp hΓ).2).elim

/-- **Theorem (`thm:la-sp-cyc-charpoly`(3))**: `P` is sign-singular if and only if
`P.maxCompositeCycleLength < Fintype.card ι`. -/
theorem isSignSingular_iff_maxCompositeCycleLength_lt (P : SignPattern ι) :
    P.IsSignSingular ↔ P.maxCompositeCycleLength < Fintype.card ι := by
  rw [isSignSingular_iff_isEmpty_compositeCycle]
  have hlt : P.maxCompositeCycleLength < Fintype.card ι ↔
      P.maxCompositeCycleLength ≠ Fintype.card ι :=
    ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne P.maxCompositeCycleLength_le_card hne⟩
  rw [hlt, ne_eq, ← P.exists_compositeCycle_length_eq_card_iff]; push Not; rfl

/-- **Theorem (`thm:la-sp-cyc-charpoly`(3))**: `P` is sign-nonsingular if and only if `P`
admits a composite cycle of length `Fintype.card ι` and all such cycles share the same sign. -/
theorem isSignNonsingular_iff_compositeCycle (P : SignPattern ι) :
    P.IsSignNonsingular ↔
      (∃ Γ : CompositeCycle P, Γ.length = Fintype.card ι) ∧
      ∀ Γ₁ Γ₂ : CompositeCycle P, Γ₁.length = Fintype.card ι → Γ₂.length = Fintype.card ι →
        Γ₁.cycleSign = Γ₂.cycleSign := by
  rw [isSignNonsingular_iff]; constructor
  · intro hns
    have hnot_sing : ¬ P.IsSignSingular := fun hsing ↦
      let ⟨B, hB⟩ := P.qualitativeClass_nonempty; hns B hB ((isSignSingular_iff P).mp hsing B hB)
    have hlt := (isSignSingular_iff_isEmpty_compositeCycle P).not.mp hnot_sing
    push Not at hlt
    refine ⟨hlt, fun Γ₁ Γ₂ h₁ h₂ ↦ ?_⟩
    by_contra hne
    obtain ⟨B₁, hB₁, hd₁⟩ := exists_mem_qualitativeClass_sign_det_eq Γ₁ h₁
    obtain ⟨B₂, hB₂, hd₂⟩ := exists_mem_qualitativeClass_sign_det_eq Γ₂ h₂
    have hex_zero : ∃ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • B₁ + t • B₂).det = 0 := by
      let f : ℝ → ℝ := fun t ↦ ((1 - t) • B₁ + t • B₂).det
      have hcont : Continuous f := Continuous.matrix_det
        ((Continuous.smul (continuous_const.sub continuous_id) continuous_const).add
          (Continuous.smul continuous_id continuous_const))
      rcases Γ₁.cycleSign_eq_one_or_neg_one with h1 | h1 <;>
        rcases Γ₂.cycleSign_eq_one_or_neg_one with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · have hf1 : f 1 < 0 := by
          dsimp [f]; simp only [sub_self, zero_smul, one_smul, zero_add]
          exact sign_eq_neg_one_iff.mp (hd₂.trans h2)
        have hf0 : 0 < f 0 := by
          dsimp [f]; simp only [sub_zero, one_smul, zero_smul, add_zero]
          exact sign_eq_one_iff.mp (hd₁.trans h1)
        exact intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨hf1.le, hf0.le⟩
      · have hf0 : f 0 < 0 := by
          dsimp [f]; simp only [sub_zero, one_smul, zero_smul, add_zero]
          exact sign_eq_neg_one_iff.mp (hd₁.trans h1)
        have hf1 : 0 < f 1 := by
          dsimp [f]; simp only [sub_self, zero_smul, one_smul, zero_add]
          exact sign_eq_one_iff.mp (hd₂.trans h2)
        exact intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hf0.le, hf1.le⟩
      · exact (hne (h1.trans h2.symm)).elim
    obtain ⟨t, ht, hdet0⟩ := hex_zero
    exact hns _ (P.convex_qualitativeClass hB₁ hB₂ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)) hdet0
  · rintro ⟨⟨Γ₀, hΓ₀⟩, hsame⟩ B hB hdet0
    have hsum := sign_det_eq_of_forall_cycleSign_eq hΓ₀ (fun Γ hΓ ↦ hsame Γ Γ₀ hΓ hΓ₀) hB
    rw [hdet0, sign_zero] at hsum; exact Γ₀.cycleSign_ne_zero hsum.symm

/-- **Theorem (`thm:la-sp-cyc-charpoly`(3))**: `P` allows singularity if and only if either
`P` admits no composite cycle of length `Fintype.card ι` or `P` admits two composite cycles of
length `Fintype.card ι` with opposite signs `1` and `-1`. -/
theorem allowsSingularity_iff_compositeCycle (P : SignPattern ι) :
    P.AllowsSingularity ↔
      (∀ Γ : CompositeCycle P, Γ.length ≠ Fintype.card ι) ∨
      ∃ Γ₁ Γ₂ : CompositeCycle P,
        Γ₁.length = Fintype.card ι ∧ Γ₂.length = Fintype.card ι ∧
        Γ₁.cycleSign = 1 ∧ Γ₂.cycleSign = -1 := by
  rw [← not_iff_not, ← P.isSignNonsingular_iff_not_allowsSingularity,
    isSignNonsingular_iff_compositeCycle]
  constructor
  · rintro ⟨⟨Γ₀, hΓ₀⟩, hsame⟩; push Not
    refine ⟨⟨Γ₀, hΓ₀⟩, fun Γ₁ Γ₂ h₁ h₂ h1 h2 ↦ ?_⟩
    have heq := hsame Γ₁ Γ₂ h₁ h₂; rw [h1, h2] at heq; exact absurd heq (by decide)
  · intro h; push Not at h; obtain ⟨⟨Γ₀, hΓ₀⟩, hnosign⟩ := h
    refine ⟨⟨Γ₀, hΓ₀⟩, fun Γ₁ Γ₂ h₁ h₂ ↦ ?_⟩
    rcases Γ₁.cycleSign_eq_one_or_neg_one with c1 | c1 <;>
      rcases Γ₂.cycleSign_eq_one_or_neg_one with c2 | c2
    · exact c1.trans c2.symm
    · exact (hnosign Γ₁ Γ₂ h₁ h₂ c1 c2).elim
    · exact (hnosign Γ₂ Γ₁ h₂ h₁ c2 c1).elim
    · exact c1.trans c2.symm

/-- If `P` is sign-nonsingular, then either every matrix in `Q(P)` has strictly positive
determinant or every matrix in `Q(P)` has strictly negative determinant. -/
theorem det_pos_or_neg_of_isSignNonsingular {P : SignPattern ι} (hns : P.IsSignNonsingular) :
    (∀ B ∈ P.qualitativeClass, 0 < B.det) ∨ (∀ B ∈ P.qualitativeClass, B.det < 0) := by
  obtain ⟨⟨Γ₀, hΓ₀⟩, hsame⟩ := (isSignNonsingular_iff_compositeCycle P).mp hns
  have hall (B : Matrix ι ι ℝ) (hB : B ∈ P.qualitativeClass) :=
    sign_det_eq_of_forall_cycleSign_eq hΓ₀ (fun Γ hΓ ↦ hsame Γ Γ₀ hΓ hΓ₀) hB
  rcases Γ₀.cycleSign_eq_one_or_neg_one with hc | hc
  · exact Or.inl fun B hB ↦ sign_eq_one_iff.mp ((hall B hB).trans hc)
  · exact Or.inr fun B hB ↦ sign_eq_neg_one_iff.mp ((hall B hB).trans hc)

/-- If `P` allows singularity yet is not sign-singular, then `P` admits two composite cycles of
length `Fintype.card ι` with signs `1` and `-1`. -/
theorem exists_compositeCycle_opposite_sign_of_allowsSingularity_not_isSignSingular
    {P : SignPattern ι} (ha : P.AllowsSingularity) (hns : ¬ P.IsSignSingular) :
    ∃ Γ₁ Γ₂ : CompositeCycle P,
      Γ₁.length = Fintype.card ι ∧ Γ₂.length = Fintype.card ι ∧
      Γ₁.cycleSign = 1 ∧ Γ₂.cycleSign = -1 := by
  have h1 := (allowsSingularity_iff_compositeCycle P).mp ha
  have h2 := (isSignSingular_iff_isEmpty_compositeCycle P).not.mp hns
  push Not at h2
  rcases h1 with hempty | hex
  · obtain ⟨Γ, hΓ⟩ := h2; exact (hempty Γ hΓ).elim
  · exact hex

end SingularityCharacterizations

/-! ### Zero-submatrix rank, multiplicity, and cycle-length bounds -/

section ZeroSubmatrixBounds

variable {ι : Type*} [Fintype ι]

private lemma card_sub_filter_le_card_compl [DecidableEq ι] {m : ℕ} (f : Fin m ↪ ι)
    (s : Finset ι) :
    m - (Finset.univ.filter fun u : Fin m ↦ f u ∈ s).card ≤ Fintype.card ι - s.card := by
  have hsub : (Finset.univ.filter fun u : Fin m ↦ f u ∉ s).map f ⊆ sᶜ := fun x hx ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_compl] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun u : Fin m ↦ f u ∈ s)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  change (Finset.univ.filter fun u ↦ f u ∈ s).card +
    (Finset.univ.filter fun u ↦ f u ∉ s).card = m at hsplit
  omega

/-- **Theorem (`thm:la-sp-cyc-charpoly`(4), rank bound)**: if `P` vanishes on `α × β`, then
every `B ∈ P.qualitativeClass` satisfies `B.rank ≤ 2 * Fintype.card ι - α.card - β.card`. -/
theorem rank_le_of_submatrix_eq_zero {P : SignPattern ι} {α β : Finset ι}
    (hzero : ∀ i ∈ α, ∀ j ∈ β, P i j = 0) {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) :
    B.rank ≤ 2 * Fintype.card ι - α.card - β.card := by
  classical
  set n := Fintype.card ι; set k := 2 * n - α.card - β.card
  by_cases hkn : n ≤ k
  · exact (B.rank_le_card_height).trans hkn
  · have hBzero : ∀ i ∈ α, ∀ j ∈ β, B i j = 0 := fun i hi j hj ↦
      sign_eq_zero_iff.mp ((hB i j).trans (hzero i hi j hj))
    rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]; intro r c
    let I : Finset (Fin (k + 1)) := Finset.univ.filter fun u ↦ r u ∈ α
    let J : Finset (Fin (k + 1)) := Finset.univ.filter fun v ↦ c v ∈ β
    have hI : k + 1 - I.card ≤ n - α.card := by
      simpa [I] using card_sub_filter_le_card_compl r α
    have hJ : k + 1 - J.card ≤ n - β.card := by
      simpa [J] using card_sub_filter_le_card_compl c β
    have hα : α.card ≤ n := Finset.card_le_univ α
    have hβ : β.card ≤ n := Finset.card_le_univ β
    have hI_le : I.card ≤ k + 1 := by simpa using Finset.card_le_univ I
    have hJ_le : J.card ≤ k + 1 := by simpa using Finset.card_le_univ J
    have hgt : Fintype.card (Fin (k + 1)) < I.card + J.card := by rw [Fintype.card_fin]; omega
    exact Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt (B.submatrix r c) I J hgt
      fun u hu v hv ↦ hBzero (r u) (Finset.mem_filter.mp hu).2 (c v) (Finset.mem_filter.mp hv).2

/-- **Theorem (`thm:la-sp-cyc-charpoly`(4), zero-eigenvalue multiplicity bound)**: if `P`
vanishes on `α × β`, then `0` is an eigenvalue of `B ∈ P.qualitativeClass` with algebraic
multiplicity at least `α.card + β.card - Fintype.card ι`. -/
theorem sub_le_zero_rootMultiplicity_of_submatrix_eq_zero [DecidableEq ι] {P : SignPattern ι}
    {α β : Finset ι} (hzero : ∀ i ∈ α, ∀ j ∈ β, P i j = 0) {B : Matrix ι ι ℝ}
    (hB : B ∈ P.qualitativeClass) :
    α.card + β.card - Fintype.card ι ≤ B.charpoly.rootMultiplicity 0 := by
  have hrank := rank_le_of_submatrix_eq_zero hzero hB
  have hrn : B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Fintype.card ι := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rwa [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  have hker : Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤ B.charpoly.rootMultiplicity 0 := by
    rw [← Module.End.eigenspace_zero, ← Matrix.charpoly_mulVecLin B]
    exact LinearMap.finrank_eigenspace_le B.mulVecLin 0
  have hα : α.card ≤ Fintype.card ι := Finset.card_le_univ α
  have hβ : β.card ≤ Fintype.card ι := Finset.card_le_univ β
  omega

/-- **Theorem (`thm:la-sp-cyc-charpoly`(4), composite-cycle bound)**: if `P` vanishes on
`α × β`, every composite cycle in `P` has length at most `2 * Fintype.card ι - α.card - β.card`.
-/
theorem compositeCycle_length_le_of_submatrix_eq_zero {P : SignPattern ι} {α β : Finset ι}
    (hzero : ∀ i ∈ α, ∀ j ∈ β, P i j = 0) (Γ : CompositeCycle P) :
    Γ.length ≤ 2 * Fintype.card ι - α.card - β.card := by
  classical
  have hsplit : Γ.length = (Γ.support ∩ α).card + (Γ.support \ α).card := by
    rw [CompositeCycle.length_def, Finset.card_inter_add_card_sdiff]
  have hsdiff : (Γ.support \ α).card ≤ Fintype.card ι - α.card := by
    rw [← Finset.card_compl]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  let T : Finset Γ.support := Finset.univ.filter fun v : Γ.support ↦ v.1 ∈ α
  have hT_card : T.card = (Γ.support ∩ α).card :=
    Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_inter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_inter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx).2⟩, rfl⟩)
  have hT_sub : T.image (fun v : Γ.support ↦ (Γ.perm v).1) ⊆ βᶜ := fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mpr fun hyβ ↦
      Γ.nonzero v (hzero v.1 (Finset.mem_filter.mp hv).2 (Γ.perm v).1 hyβ)
  have hinter : (Γ.support ∩ α).card ≤ Fintype.card ι - β.card := by
    rw [← hT_card, ← Finset.card_image_of_injective T (Subtype.val_injective.comp Γ.perm.injective),
      ← Finset.card_compl]
    exact Finset.card_le_card hT_sub
  have hα : α.card ≤ Fintype.card ι := Finset.card_le_univ α
  have hβ : β.card ≤ Fintype.card ι := Finset.card_le_univ β
  omega

/-- **Theorem (`thm:la-sp-cyc-charpoly`(4), maximum cycle-length bound)**: if `P` vanishes on
`α × β`, then `P.maxCompositeCycleLength ≤ 2 * Fintype.card ι - α.card - β.card`. -/
theorem maxCompositeCycleLength_le_of_submatrix_eq_zero {P : SignPattern ι} {α β : Finset ι}
    (hzero : ∀ i ∈ α, ∀ j ∈ β, P i j = 0) :
    P.maxCompositeCycleLength ≤ 2 * Fintype.card ι - α.card - β.card :=
  let ⟨Γ, hΓ⟩ := P.exists_compositeCycle_length_eq_maxCompositeCycleLength
  hΓ ▸ compositeCycle_length_le_of_submatrix_eq_zero hzero Γ

end ZeroSubmatrixBounds

end SignPattern

end PaperLib.Matrix
