module

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod

/-!
# Additive Cellular Automata over `ZMod n`

This module develops the one-dimensional additive cellular automata `addCA n` on `ℤ → ZMod n` and
`oneSidedAddCA n` on `ℕ → ZMod n` induced by the right-neighbor sum rule `a + b` modulo `n`,
including binomial iterate formulas, impulse seeds, column period multiplication in space-time
diagrams, the Blanchard–Maass topological conjugacy with the one-sided full shift, and the Chinese
remainder product decomposition for coprime moduli.

## Main declarations

* `Dynamics.addLocalRule`, `Dynamics.addCA`, `Dynamics.oneSidedAddCA`: the additive local rule
  `(a, b) ↦ a + b` on `ZMod n` and the induced two-sided and one-sided additive cellular automata,
  with sliding-block bridges, continuity, shift commutation, and right-half projection identities.
* `Dynamics.addCA_iterate_apply`, `Dynamics.oneSidedAddCA_iterate_apply`: Pascal-triangle binomial
  formulas for iterates of `addCA n` and `oneSidedAddCA n`.
* `Dynamics.twoSidedSeed`, `Dynamics.oneSidedSeed`: impulse seed configurations `...000.1000...`
  and `1000...`, with right-half fixedness and positive/zero coordinate iterate identities.
* `Dynamics.addCAColumn`, `Dynamics.addCAColumnPeriodSum`,
  `Dynamics.spaceTimeColumn_addCA_sub_one_add`,
  `Dynamics.spaceTimeColumn_addCA_sub_one_add_mul_period`,
  `Dynamics.periodic_addCAColumn_of_periodic_sub_one`,
  `Dynamics.addOrderOf_addCAColumnPeriodSum_dvd`, `Dynamics.hasLeastPeriod_addCAColumn_sub_one`:
  space-time column sums and the exact least-period multiplication formula moving one column left.
* `Dynamics.oneSidedAddCAToShift`, `Dynamics.shiftToOneSidedAddCA`,
  `Dynamics.oneSidedAddCAShiftHomeomorph`,
  `Dynamics.isTopologicalConjugacy_oneSidedAddCAShiftHomeomorph`,
  `Dynamics.isTopologicallyConjugate_oneSidedAddCA_oneSidedShift`: the Blanchard–Maass topological
  conjugacy between `(ℕ → ZMod n, oneSidedAddCA n)` and `(ℕ → ZMod n, oneSidedShift)` for every
  `n : ℕ`.
* `Dynamics.addCACRTHomeomorph`, `Dynamics.isTopologicalConjugacy_addCACRTHomeomorph`,
  `Dynamics.isTopologicallyConjugate_addCA_mul_of_coprime`: Chinese remainder topological conjugacy
  between `addCA (m * n)` and `Prod.map (addCA m) (addCA n)` whenever `m.Coprime n`.
* Concrete non-vacuity and separation witnesses on `ZMod 2` and `ZMod 6`.
-/

@[expose] public section

namespace Dynamics

/-! ### Additive local rule and two-sided / one-sided additive cellular automata -/

section AdditiveCA

/-- The binary local rule `(a, b) ↦ a + b` on `ZMod n`. -/
def addLocalRule (n : ℕ) (a b : ZMod n) : ZMod n := a + b

/-- Definitional expansion of `addLocalRule`. -/
theorem addLocalRule_def (n : ℕ) : addLocalRule n = fun a b : ZMod n ↦ a + b := rfl

/-- Pointwise evaluation of `addLocalRule`. -/
@[simp, grind =]
theorem addLocalRule_apply (n : ℕ) (a b : ZMod n) : addLocalRule n a b = a + b := rfl

/-- Two-sided additive cellular automaton on `ℤ → ZMod n`, acting by
`i ↦ x i + x (i + 1)`. -/
def addCA (n : ℕ) : (ℤ → ZMod n) → (ℤ → ZMod n) :=
  memorylessTwoSidedCA (addLocalRule n)

/-- Definitional expansion of `addCA`. -/
theorem addCA_def (n : ℕ) : addCA n = memorylessTwoSidedCA (addLocalRule n) := rfl

/-- Pointwise evaluation of `addCA n` at site `i : ℤ`. -/
@[simp, grind =]
theorem addCA_apply (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) :
    addCA n x i = x i + x (i + 1) := rfl

/-- Identification of `addCA n` with a global sliding-block code on `{0, 1} : Finset ℤ`. -/
theorem addCA_eq_slidingBlockCode (n : ℕ) (x : ℤ → ZMod n) :
    addCA n x =
      SymbolicDynamics.FullShift.slidingBlockCode ({0, 1} : Finset ℤ)
        (fun w ↦ w ⟨0, by simp⟩ + w ⟨1, by simp⟩) x :=
  memorylessTwoSidedCA_eq_slidingBlockCode (addLocalRule n) x

/-- Continuity of `addCA n` for the product topology on `ℤ → ZMod n`. -/
@[fun_prop]
theorem continuous_addCA (n : ℕ) : Continuous (addCA n) :=
  continuous_memorylessTwoSidedCA (addLocalRule n)

/-- `addCA n` commutes with `Dynamics.twoSidedShift (ZMod n)`. -/
theorem addCA_twoSidedShift (n : ℕ) (x : ℤ → ZMod n) :
    addCA n (twoSidedShift (ZMod n) x) = twoSidedShift (ZMod n) (addCA n x) :=
  memorylessTwoSidedCA_twoSidedShift (addLocalRule n) x

/-- `addCA n` is semiconjugate from `twoSidedShift (ZMod n)` to itself. -/
theorem semiconj_addCA_twoSidedShift (n : ℕ) :
    Function.Semiconj (addCA n) (twoSidedShift (ZMod n)) (twoSidedShift (ZMod n)) :=
  semiconj_memorylessTwoSidedCA_twoSidedShift (addLocalRule n)

/-- Every iterate of `addCA n` commutes with `Dynamics.twoSidedShift (ZMod n)`. -/
theorem addCA_iterate_twoSidedShift (n k : ℕ) (x : ℤ → ZMod n) :
    (addCA n)^[k] (twoSidedShift (ZMod n) x) = twoSidedShift (ZMod n) ((addCA n)^[k] x) :=
  memorylessTwoSidedCA_iterate_twoSidedShift (addLocalRule n) k x

/-- One-sided additive cellular automaton on `ℕ → ZMod n`, acting by
`i ↦ x i + x (i + 1)`. -/
def oneSidedAddCA (n : ℕ) : (ℕ → ZMod n) → (ℕ → ZMod n) :=
  memorylessOneSidedCA (addLocalRule n)

/-- Definitional expansion of `oneSidedAddCA`. -/
theorem oneSidedAddCA_def (n : ℕ) :
    oneSidedAddCA n = memorylessOneSidedCA (addLocalRule n) := rfl

/-- Pointwise evaluation of `oneSidedAddCA n` at site `i : ℕ`. -/
@[simp, grind =]
theorem oneSidedAddCA_apply (n : ℕ) (x : ℕ → ZMod n) (i : ℕ) :
    oneSidedAddCA n x i = x i + x (i + 1) := rfl

/-- Identification of `oneSidedAddCA n` with a global sliding-block code on
`{0, 1} : Finset ℕ`. -/
theorem oneSidedAddCA_eq_slidingBlockCode (n : ℕ) (x : ℕ → ZMod n) :
    oneSidedAddCA n x =
      SymbolicDynamics.FullShift.slidingBlockCode ({0, 1} : Finset ℕ)
        (fun w ↦ w ⟨0, by simp⟩ + w ⟨1, by simp⟩) x :=
  memorylessOneSidedCA_eq_slidingBlockCode (addLocalRule n) x

/-- Continuity of `oneSidedAddCA n` for the product topology on `ℕ → ZMod n`. -/
@[fun_prop]
theorem continuous_oneSidedAddCA (n : ℕ) : Continuous (oneSidedAddCA n) :=
  continuous_memorylessOneSidedCA (addLocalRule n)

/-- `oneSidedAddCA n` commutes with `Dynamics.oneSidedShift`. -/
theorem oneSidedAddCA_oneSidedShift (n : ℕ) (x : ℕ → ZMod n) :
    oneSidedAddCA n (oneSidedShift x) = oneSidedShift (oneSidedAddCA n x) :=
  memorylessOneSidedCA_oneSidedShift (addLocalRule n) x

/-- Projecting `addCA n` to the right half yields `oneSidedAddCA n`. -/
theorem rightHalf_addCA (n : ℕ) (x : ℤ → ZMod n) :
    rightHalf (addCA n x) = oneSidedAddCA n (rightHalf x) :=
  rightHalf_memorylessTwoSidedCA (addLocalRule n) x

/-- Every iterate of `addCA n` projects along `rightHalf` to the matching iterate of
`oneSidedAddCA n`. -/
theorem rightHalf_addCA_iterate (n k : ℕ) (x : ℤ → ZMod n) :
    rightHalf ((addCA n)^[k] x) = (oneSidedAddCA n)^[k] (rightHalf x) :=
  rightHalf_memorylessTwoSidedCA_iterate (addLocalRule n) k x

end AdditiveCA

/-! ### Binomial iteration formulas and impulse seeds -/

section BinomialAndSeeds

/-- Pascal-triangle binomial expansion for iterates of `addCA n`:
`((addCA n)^[k] x) i = ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + r)`. -/
theorem addCA_iterate_apply (n k : ℕ) (x : ℤ → ZMod n) (i : ℤ) :
    (addCA n)^[k] x i =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + (r : ℤ)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', addCA_apply, ih i, ih (i + 1)]
    have hsplit1 :
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + (r : ℤ)) =
          x i +
            ∑ r ∈ Finset.range k, (k.choose (r + 1) : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit2 :
        ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + 1 + (r : ℤ)) =
          (∑ r ∈ Finset.range k, (k.choose r : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ))) +
            x (i + ((k + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hidx : i + 1 + (r : ℤ) = i + ((r + 1 : ℕ) : ℤ) := by omega
        rw [hidx]
      · have hidx : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by omega
        simp [hidx]
    have hsplit_rhs :
        ∑ r ∈ Finset.range (k + 1 + 1), ((k + 1).choose r : ZMod n) * x (i + (r : ℤ)) =
          x i +
            (∑ r ∈ Finset.range k,
              ((k + 1).choose (r + 1) : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ))) +
            x (i + ((k + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit1, hsplit2, hsplit_rhs]
    have hmid :
        (∑ r ∈ Finset.range k, (k.choose (r + 1) : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ))) +
          (∑ r ∈ Finset.range k, (k.choose r : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ))) =
          ∑ r ∈ Finset.range k,
            ((k + 1).choose (r + 1) : ZMod n) * x (i + ((r + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← add_mul, Nat.choose_succ_succ k r, Nat.cast_add, add_comm]
      rw [Nat.cast_add]
    rw [← hmid]
    ring

/-- Pascal-triangle binomial expansion for iterates of `oneSidedAddCA n`:
`((oneSidedAddCA n)^[k] x) i = ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + r)`. -/
theorem oneSidedAddCA_iterate_apply (n k : ℕ) (x : ℕ → ZMod n) (i : ℕ) :
    (oneSidedAddCA n)^[k] x i =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x (i + r) := by
  let y : ℤ → ZMod n := joinHalves (fun _ ↦ 0) x
  have hproj := congrFun (rightHalf_addCA_iterate n k y) i
  rw [rightHalf_joinHalves] at hproj
  rw [← hproj, rightHalf_apply, addCA_iterate_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hidx : (i : ℤ) + (r : ℤ) = ((i + r : ℕ) : ℤ) := by omega
  rw [hidx]
  simp only [y, joinHalves_natCast]

/-- The two-sided impulse seed `...000.1000...` on `ℤ → ZMod n`, equal to `1` at `0` and `0`
elsewhere. -/
def twoSidedSeed (n : ℕ) : ℤ → ZMod n :=
  fun i ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `twoSidedSeed`. -/
theorem twoSidedSeed_def (n : ℕ) :
    twoSidedSeed n = fun i : ℤ ↦ if i = 0 then 1 else 0 := rfl

/-- Evaluation of `twoSidedSeed n` at `0 : ℤ`. -/
@[simp, grind =]
theorem twoSidedSeed_zero (n : ℕ) : twoSidedSeed n 0 = 1 := rfl

/-- Evaluation of `twoSidedSeed n` at any nonzero coordinate `i ≠ 0`. -/
@[simp, grind =]
theorem twoSidedSeed_of_ne_zero (n : ℕ) {i : ℤ} (hi : i ≠ 0) : twoSidedSeed n i = 0 :=
  ite_eq_right hi

/-- The one-sided impulse seed `1000...` on `ℕ → ZMod n`, equal to `1` at `0` and `0` elsewhere. -/
def oneSidedSeed (n : ℕ) : ℕ → ZMod n :=
  fun i ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `oneSidedSeed`. -/
theorem oneSidedSeed_def (n : ℕ) :
    oneSidedSeed n = fun i : ℕ ↦ if i = 0 then 1 else 0 := rfl

/-- Evaluation of `oneSidedSeed n` at `0 : ℕ`. -/
@[simp, grind =]
theorem oneSidedSeed_zero (n : ℕ) : oneSidedSeed n 0 = 1 := rfl

/-- Evaluation of `oneSidedSeed n` at any nonzero coordinate `i ≠ 0`. -/
@[simp, grind =]
theorem oneSidedSeed_of_ne_zero (n : ℕ) {i : ℕ} (hi : i ≠ 0) : oneSidedSeed n i = 0 :=
  ite_eq_right hi

/-- The right half of `twoSidedSeed n` is `oneSidedSeed n`. -/
@[simp]
theorem rightHalf_twoSidedSeed (n : ℕ) : rightHalf (twoSidedSeed n) = oneSidedSeed n := by
  funext k
  cases k with
  | zero => simp
  | succ k =>
    rw [rightHalf_apply, twoSidedSeed_of_ne_zero n (by omega), oneSidedSeed_of_ne_zero n (by omega)]

/-- The one-sided impulse seed `oneSidedSeed n` is fixed by `oneSidedAddCA n`. -/
@[simp]
theorem oneSidedAddCA_oneSidedSeed (n : ℕ) :
    oneSidedAddCA n (oneSidedSeed n) = oneSidedSeed n := by
  funext k
  cases k with
  | zero => simp
  | succ k =>
    rw [oneSidedAddCA_apply, oneSidedSeed_of_ne_zero n (by omega),
      oneSidedSeed_of_ne_zero n (by omega), add_zero]

/-- Every forward iterate of `oneSidedAddCA n` fixes `oneSidedSeed n`. -/
@[simp]
theorem oneSidedAddCA_iterate_oneSidedSeed (n k : ℕ) :
    (oneSidedAddCA n)^[k] (oneSidedSeed n) = oneSidedSeed n :=
  Function.IsFixedPt.iterate (oneSidedAddCA_oneSidedSeed n) k

/-- Every strictly positive coordinate of every iterate `(addCA n)^[k] (twoSidedSeed n)` vanishes.
-/
theorem addCA_iterate_twoSidedSeed_of_pos (n k : ℕ) {i : ℤ} (hi : 0 < i) :
    (addCA n)^[k] (twoSidedSeed n) i = 0 := by
  have hproj := congrFun (rightHalf_addCA_iterate n k (twoSidedSeed n)) i.toNat
  rw [rightHalf_twoSidedSeed, oneSidedAddCA_iterate_oneSidedSeed, rightHalf_apply,
    Int.toNat_of_nonneg (le_of_lt hi)] at hproj
  rw [hproj, oneSidedSeed_of_ne_zero n (by omega)]

/-- The `0`-th coordinate of every iterate `(addCA n)^[k] (twoSidedSeed n)` equals `1`. -/
theorem addCA_iterate_twoSidedSeed_zero (n k : ℕ) :
    (addCA n)^[k] (twoSidedSeed n) 0 = 1 := by
  have hproj := congrFun (rightHalf_addCA_iterate n k (twoSidedSeed n)) 0
  rw [rightHalf_twoSidedSeed, oneSidedAddCA_iterate_oneSidedSeed, rightHalf_apply,
    Nat.cast_zero, oneSidedSeed_zero] at hproj
  exact hproj

end BinomialAndSeeds

/-! ### Space-time column sums and column period multiplication -/

section ColumnPeriodMultiplication

/-- The `i`-th space-time column of `addCA n` with seed `x : ℤ → ZMod n`. -/
def addCAColumn (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) : ℕ → ZMod n :=
  spaceTimeColumn (addCA n) x i

/-- Definitional expansion of `addCAColumn`. -/
theorem addCAColumn_def (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) :
    addCAColumn n x i = spaceTimeColumn (addCA n) x i := rfl

/-- Pointwise evaluation of `addCAColumn`. -/
@[simp, grind =]
theorem addCAColumn_apply (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) (j : ℕ) :
    addCAColumn n x i j = ((addCA n)^[j] x) i := rfl

/-- Identification of `addCAColumn n x i` with `spaceTimeColumn (addCA n) x i`. -/
theorem addCAColumn_eq_spaceTimeColumn (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) :
    addCAColumn n x i = spaceTimeColumn (addCA n) x i := rfl

/-- The sum of the first `m` entries of column `i` in the space-time diagram of `addCA n` with
seed `x`. -/
def addCAColumnPeriodSum (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) (m : ℕ) : ZMod n :=
  ∑ j ∈ Finset.range m, spaceTimeColumn (addCA n) x i j

/-- Definitional expansion of `addCAColumnPeriodSum`. -/
theorem addCAColumnPeriodSum_def (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) (m : ℕ) :
    addCAColumnPeriodSum n x i m =
      ∑ j ∈ Finset.range m, spaceTimeColumn (addCA n) x i j := rfl

/-- Evaluation of `addCAColumnPeriodSum` as a finite sum over `Finset.range m`. -/
@[simp, grind =]
theorem addCAColumnPeriodSum_apply (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) (m : ℕ) :
    addCAColumnPeriodSum n x i m =
      ∑ j ∈ Finset.range m, ((addCA n)^[j] x) i := rfl

/-- Telescoping column identity for `addCA n`: advancing time by `t` in column `i - 1` adds the
sum of `t` consecutive entries of column `i`. -/
theorem spaceTimeColumn_addCA_sub_one_add (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) (j t : ℕ) :
    spaceTimeColumn (addCA n) x (i - 1) (j + t) =
      spaceTimeColumn (addCA n) x (i - 1) j +
        ∑ r ∈ Finset.range t, spaceTimeColumn (addCA n) x i (j + r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, spaceTimeColumn_apply, Function.iterate_succ_apply', addCA_apply,
      sub_add_cancel, ← spaceTimeColumn_apply (addCA n) x (i - 1) (j + t),
      ← spaceTimeColumn_apply (addCA n) x i (j + t), ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_periodic_shift {A : Type*} [AddCancelCommMonoid A] {c : ℕ → A} {m : ℕ}
    (hper : Function.Periodic c m) (j : ℕ) :
    ∑ r ∈ Finset.range m, c (j + r) = ∑ r ∈ Finset.range m, c r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 :
        ∑ r ∈ Finset.range (m + 1), c (j + r) =
          c j + ∑ r ∈ Finset.range m, c (j + 1 + r) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ congrArg c (by omega)
    have h2 :
        ∑ r ∈ Finset.range (m + 1), c (j + r) =
          (∑ r ∈ Finset.range m, c (j + r)) + c (j + m) :=
      Finset.sum_range_succ (fun r ↦ c (j + r)) m
    have heq :
        c j + ∑ r ∈ Finset.range m, c (j + 1 + r) =
          c j + ∑ r ∈ Finset.range m, c (j + r) := by
      calc c j + ∑ r ∈ Finset.range m, c (j + 1 + r)
          = (∑ r ∈ Finset.range m, c (j + r)) + c (j + m) := h1.symm.trans h2
        _ = (∑ r ∈ Finset.range m, c (j + r)) + c j := by rw [hper j]
        _ = c j + ∑ r ∈ Finset.range m, c (j + r) := add_comm _ _
    exact add_left_cancel heq

/-- If column `i` is `m`-periodic, then advancing time by `q * m` in column `i - 1` adds
`q • addCAColumnPeriodSum n x i m`. -/
theorem spaceTimeColumn_addCA_sub_one_add_mul_period (n : ℕ) (x : ℤ → ZMod n) (i : ℤ)
    {m : ℕ} (hper : Function.Periodic (spaceTimeColumn (addCA n) x i) m) (j q : ℕ) :
    spaceTimeColumn (addCA n) x (i - 1) (j + q * m) =
      spaceTimeColumn (addCA n) x (i - 1) j + q • addCAColumnPeriodSum n x i m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : j + (q + 1) * m = (j + q * m) + m := by ring
    rw [hidx, spaceTimeColumn_addCA_sub_one_add, ih, sum_range_periodic_shift hper (j + q * m),
      ← addCAColumnPeriodSum_def, add_assoc, succ_nsmul]

/-- Any period `k` of column `i - 1` is automatically a period of column `i`. -/
theorem periodic_addCAColumn_of_periodic_sub_one (n : ℕ) (x : ℤ → ZMod n) (i : ℤ) {k : ℕ}
    (hper : Function.Periodic (spaceTimeColumn (addCA n) x (i - 1)) k) :
    Function.Periodic (spaceTimeColumn (addCA n) x i) k := by
  intro j
  have h1 : spaceTimeColumn (addCA n) x (i - 1) (j + 1) =
      spaceTimeColumn (addCA n) x (i - 1) j + spaceTimeColumn (addCA n) x i j := by
    simpa only [Finset.sum_range_one, add_zero] using
      spaceTimeColumn_addCA_sub_one_add n x i j 1
  have h2 : spaceTimeColumn (addCA n) x (i - 1) (j + k + 1) =
      spaceTimeColumn (addCA n) x (i - 1) (j + k) + spaceTimeColumn (addCA n) x i (j + k) := by
    simpa only [Finset.sum_range_one, add_zero] using
      spaceTimeColumn_addCA_sub_one_add n x i (j + k) 1
  have hshift : spaceTimeColumn (addCA n) x (i - 1) (j + k + 1) =
      spaceTimeColumn (addCA n) x (i - 1) (j + 1) := by
    have hadd : j + k + 1 = j + 1 + k := by omega
    rw [hadd, hper (j + 1)]
  rw [hshift, hper j] at h2
  exact add_left_cancel (h2.symm.trans h1)

/-- The additive order of any column period sum `addCAColumnPeriodSum n x i m` divides `n`. -/
theorem addOrderOf_addCAColumnPeriodSum_dvd (n : ℕ) (x : ℤ → ZMod n)
    (i : ℤ) (m : ℕ) :
    addOrderOf (addCAColumnPeriodSum n x i m) ∣ n := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Exact column least-period multiplication theorem: for `[NeZero n]`, if column `i` has exact
least positive period `m`, then column `i - 1` has exact least positive period
`m * addOrderOf (addCAColumnPeriodSum n x i m)`. -/
theorem hasLeastPeriod_addCAColumn_sub_one (n : ℕ) [NeZero n] (x : ℤ → ZMod n) (i : ℤ)
    {m : ℕ} (hm : HasLeastPeriod (spaceTimeColumn (addCA n) x i) m) :
    HasLeastPeriod (spaceTimeColumn (addCA n) x (i - 1))
      (m * addOrderOf (addCAColumnPeriodSum n x i m)) := by
  set d := addOrderOf (addCAColumnPeriodSum n x i m)
  have hd_pos : 0 < d := by
    have hdvd : d ∣ n := addOrderOf_addCAColumnPeriodSum_dvd n x i m
    exact Nat.pos_of_dvd_of_pos hdvd (NeZero.pos n)
  have hper_dm : Function.Periodic (spaceTimeColumn (addCA n) x (i - 1)) (m * d) := by
    intro j
    rw [mul_comm, spaceTimeColumn_addCA_sub_one_add_mul_period n x i hm.periodic j d,
      addOrderOf_nsmul_eq_zero, add_zero]
  refine ⟨Nat.mul_pos hm.pos hd_pos, hper_dm, fun k hk hperk ↦ ?_⟩
  have hper_i : Function.Periodic (spaceTimeColumn (addCA n) x i) k :=
    periodic_addCAColumn_of_periodic_sub_one n x i hperk
  obtain ⟨q, rfl⟩ := hm.dvd_of_periodic hper_i
  have hstep := spaceTimeColumn_addCA_sub_one_add_mul_period n x i hm.periodic 0 q
  have h0 : spaceTimeColumn (addCA n) x (i - 1) (0 + q * m) =
      spaceTimeColumn (addCA n) x (i - 1) 0 := by
    rw [mul_comm]
    exact hperk 0
  rw [h0] at hstep
  have hq0 : q • addCAColumnPeriodSum n x i m = 0 :=
    add_left_cancel (hstep.symm.trans (add_zero _).symm)
  have hd_dvd_q : d ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hq0
  have hq_pos : 0 < q := by
    by_contra hq0'
    have hq_eq : q = 0 := by omega
    rw [hq_eq, mul_zero] at hk
    omega
  exact Nat.mul_le_mul_left m (Nat.le_of_dvd hq_pos hd_dvd_q)

end ColumnPeriodMultiplication

/-! ### Blanchard–Maass topological conjugacy with the one-sided shift -/

section BlanchardMaassConjugacy

/-- The Blanchard–Maass forward map `(ℕ → ZMod n) → (ℕ → ZMod n)`, recording the `0`-th space-time
column `k ↦ ((oneSidedAddCA n)^[k] x) 0`. -/
def oneSidedAddCAToShift (n : ℕ) (x : ℕ → ZMod n) (k : ℕ) : ZMod n :=
  (oneSidedAddCA n)^[k] x 0

/-- Definitional expansion of `oneSidedAddCAToShift`. -/
theorem oneSidedAddCAToShift_def (n : ℕ) (x : ℕ → ZMod n) :
    oneSidedAddCAToShift n x = fun k ↦ (oneSidedAddCA n)^[k] x 0 := rfl

/-- Pointwise evaluation of `oneSidedAddCAToShift`. -/
@[simp, grind =]
theorem oneSidedAddCAToShift_apply (n : ℕ) (x : ℕ → ZMod n) (k : ℕ) :
    oneSidedAddCAToShift n x k = (oneSidedAddCA n)^[k] x 0 := rfl

/-- Pointwise binomial formula for `oneSidedAddCAToShift n x k`. -/
theorem oneSidedAddCAToShift_eq_sum (n : ℕ) (x : ℕ → ZMod n) (k : ℕ) :
    oneSidedAddCAToShift n x k =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ZMod n) * x r := by
  simpa only [oneSidedAddCAToShift_apply, zero_add] using
    oneSidedAddCA_iterate_apply n k x 0

/-- Explicit inverse of `oneSidedAddCAToShift n`, given by the alternating binomial transform
`k ↦ ∑ r ∈ Finset.range (k + 1), (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * y r`. -/
def shiftToOneSidedAddCA (n : ℕ) (y : ℕ → ZMod n) (k : ℕ) : ZMod n :=
  ∑ r ∈ Finset.range (k + 1), (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * y r

/-- Definitional expansion of `shiftToOneSidedAddCA`. -/
theorem shiftToOneSidedAddCA_def (n : ℕ) (y : ℕ → ZMod n) :
    shiftToOneSidedAddCA n y =
      fun k ↦ ∑ r ∈ Finset.range (k + 1),
        (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * y r := rfl

/-- Pointwise evaluation of `shiftToOneSidedAddCA`. -/
@[simp, grind =]
theorem shiftToOneSidedAddCA_apply (n : ℕ) (y : ℕ → ZMod n) (k : ℕ) :
    shiftToOneSidedAddCA n y k =
      ∑ r ∈ Finset.range (k + 1), (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * y r := rfl

private lemma alternating_binomial_orthogonality (n : ℕ) {k j : ℕ} (hjk : j ≤ k) :
    ∑ r ∈ Finset.Icc j k,
        (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n) =
      if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h
    simp
  · rw [ite_eq_right h]
    have hlt : j < k := lt_of_le_of_ne hjk h
    have hsub_pos : 0 < k - j := Nat.sub_pos_of_lt hlt
    have hrew :
        ∑ r ∈ Finset.Icc j k,
            (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n) =
          (k.choose j : ZMod n) *
            ∑ t ∈ Finset.range (k - j + 1),
              (-1 : ZMod n) ^ (k - j - t) * ((k - j).choose t : ZMod n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - j) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_Icc] at hr₁ hr₂
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨j + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hchoose : k.choose r * r.choose j = k.choose j * (k - j).choose (r - j) :=
          Nat.choose_mul (n := k) (k := r) (s := j) hr.1
        have hsub2 : k - j - (r - j) = k - r := by omega
        rw [hsub2]
        have hcast : (k.choose r : ZMod n) * (r.choose j : ZMod n) =
            (k.choose j : ZMod n) * ((k - j).choose (r - j) : ZMod n) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
        calc (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n)
            = (-1 : ZMod n) ^ (k - r) * ((k.choose r : ZMod n) * (r.choose j : ZMod n)) := by ring
          _ = (-1 : ZMod n) ^ (k - r) *
                ((k.choose j : ZMod n) * ((k - j).choose (r - j) : ZMod n)) := by rw [hcast]
          _ = (k.choose j : ZMod n) *
                ((-1 : ZMod n) ^ (k - r) * ((k - j).choose (r - j) : ZMod n)) := by ring
    rw [hrew]
    have hbin :
        ∑ t ∈ Finset.range (k - j + 1),
            (-1 : ZMod n) ^ (k - j - t) * ((k - j).choose t : ZMod n) = 0 := by
      have hpow := add_pow (1 : ZMod n) (-1 : ZMod n) (k - j)
      rw [add_neg_cancel, zero_pow (Nat.ne_of_gt hsub_pos)] at hpow
      rw [hpow]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_pow, one_mul, mul_comm]
    rw [hbin, mul_zero]

private lemma alternating_binomial_orthogonality_right (n : ℕ) {k j : ℕ} (hjk : j ≤ k) :
    ∑ r ∈ Finset.Icc j k,
        (k.choose r : ZMod n) * (-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n) =
      if j = k then 1 else 0 := by
  have h1 := alternating_binomial_orthogonality n hjk
  by_cases h : j = k
  · subst h; simp
  · rw [ite_eq_right h] at h1 ⊢
    have hneg :
        ∑ r ∈ Finset.Icc j k,
            (k.choose r : ZMod n) * (-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n) =
          (-1 : ZMod n) ^ (k - j) *
            ∑ r ∈ Finset.Icc j k,
              (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hpow_eq : (-1 : ZMod n) ^ (k - j) * (-1 : ZMod n) ^ (k - r) =
          (-1 : ZMod n) ^ (r - j) := by
        rw [← pow_add]
        have hexp : (k - j) + (k - r) = (r - j) + 2 * (k - r) := by omega
        rw [hexp, pow_add, pow_mul]
        norm_num
      calc (k.choose r : ZMod n) * (-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n)
          = (-1 : ZMod n) ^ (r - j) * ((k.choose r : ZMod n) * (r.choose j : ZMod n)) := by ring
        _ = ((-1 : ZMod n) ^ (k - j) * (-1 : ZMod n) ^ (k - r)) *
              ((k.choose r : ZMod n) * (r.choose j : ZMod n)) := by rw [hpow_eq]
        _ = (-1 : ZMod n) ^ (k - j) *
              ((-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n)) := by ring
    rw [hneg, h1, mul_zero]

/-- Left-inverse identity `shiftToOneSidedAddCA n (oneSidedAddCAToShift n x) = x`. -/
theorem shiftToOneSidedAddCA_oneSidedAddCAToShift (n : ℕ) (x : ℕ → ZMod n) :
    shiftToOneSidedAddCA n (oneSidedAddCAToShift n x) = x := by
  funext k
  rw [shiftToOneSidedAddCA_apply]
  simp_rw [oneSidedAddCAToShift_eq_sum, Finset.mul_sum]
  have hswap :
      ∑ r ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) *
              ((r.choose j : ZMod n) * x j) =
        ∑ j ∈ Finset.range (k + 1),
          (∑ r ∈ Finset.Icc j k,
            (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n)) * x j := by
    have h1 :
        ∑ r ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.range (r + 1),
              (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) *
                ((r.choose j : ZMod n) * x j) =
          ∑ r ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.range (k + 1),
              if j ≤ r then
                (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) *
                  ((r.choose j : ZMod n) * x j)
              else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun r _ ↦ by ring
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hswap]
  have hcollapse :
      ∑ j ∈ Finset.range (k + 1),
          (∑ r ∈ Finset.Icc j k,
            (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * (r.choose j : ZMod n)) * x j =
        ∑ j ∈ Finset.range (k + 1), (if j = k then 1 else 0) * x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [alternating_binomial_orthogonality n (by omega)]
  rw [hcollapse]
  simp

/-- Right-inverse identity `oneSidedAddCAToShift n (shiftToOneSidedAddCA n y) = y`. -/
theorem oneSidedAddCAToShift_shiftToOneSidedAddCA (n : ℕ) (y : ℕ → ZMod n) :
    oneSidedAddCAToShift n (shiftToOneSidedAddCA n y) = y := by
  funext k
  rw [oneSidedAddCAToShift_eq_sum]
  simp_rw [shiftToOneSidedAddCA_apply, Finset.mul_sum]
  have hswap :
      ∑ r ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (r + 1),
            (k.choose r : ZMod n) *
              ((-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n) * y j) =
        ∑ j ∈ Finset.range (k + 1),
          (∑ r ∈ Finset.Icc j k,
            (k.choose r : ZMod n) * (-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n)) * y j := by
    have h1 :
        ∑ r ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.range (r + 1),
              (k.choose r : ZMod n) *
                ((-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n) * y j) =
          ∑ r ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.range (k + 1),
              if j ≤ r then
                (k.choose r : ZMod n) *
                  ((-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n) * y j)
              else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun r _ ↦ by ring
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hswap]
  have hcollapse :
      ∑ j ∈ Finset.range (k + 1),
          (∑ r ∈ Finset.Icc j k,
            (k.choose r : ZMod n) * (-1 : ZMod n) ^ (r - j) * (r.choose j : ZMod n)) * y j =
        ∑ j ∈ Finset.range (k + 1), (if j = k then 1 else 0) * y j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [alternating_binomial_orthogonality_right n (by omega)]
  rw [hcollapse]
  simp

/-- Continuity of `oneSidedAddCAToShift n` for the product topology on `ℕ → ZMod n`. -/
@[fun_prop]
theorem continuous_oneSidedAddCAToShift (n : ℕ) : Continuous (oneSidedAddCAToShift n) := by
  refine continuous_pi fun k ↦ ?_
  exact (continuous_apply 0).comp ((continuous_oneSidedAddCA n).iterate k)

/-- Continuity of `shiftToOneSidedAddCA n` for the product topology on `ℕ → ZMod n`. -/
@[fun_prop]
theorem continuous_shiftToOneSidedAddCA (n : ℕ) : Continuous (shiftToOneSidedAddCA n) := by
  refine continuous_pi fun k ↦ ?_
  let f : (Fin (k + 1) → ZMod n) → ZMod n :=
    fun w ↦ ∑ r : Fin (k + 1), (-1 : ZMod n) ^ (k - r.1) * (k.choose r.1 : ZMod n) * w r
  have hf : Continuous f := continuous_of_discreteTopology
  have hproj : Continuous (fun y : ℕ → ZMod n ↦ fun r : Fin (k + 1) ↦ y r.1) :=
    continuous_pi fun r ↦ continuous_apply r.1
  refine (hf.comp hproj).congr fun y ↦ ?_
  exact Fin.sum_univ_eq_sum_range
    (fun r ↦ (-1 : ZMod n) ^ (k - r) * (k.choose r : ZMod n) * y r) (k + 1)

/-- Explicit Blanchard–Maass homeomorphism `(ℕ → ZMod n) ≃ₜ (ℕ → ZMod n)` conjugating
`oneSidedAddCA n` to `oneSidedShift`. -/
def oneSidedAddCAShiftHomeomorph (n : ℕ) : (ℕ → ZMod n) ≃ₜ (ℕ → ZMod n) where
  toFun := oneSidedAddCAToShift n
  invFun := shiftToOneSidedAddCA n
  left_inv := shiftToOneSidedAddCA_oneSidedAddCAToShift n
  right_inv := oneSidedAddCAToShift_shiftToOneSidedAddCA n
  continuous_toFun := continuous_oneSidedAddCAToShift n
  continuous_invFun := continuous_shiftToOneSidedAddCA n

/-- Forward evaluation of `oneSidedAddCAShiftHomeomorph n`. -/
@[simp, grind =]
theorem oneSidedAddCAShiftHomeomorph_apply (n : ℕ) (x : ℕ → ZMod n) :
    oneSidedAddCAShiftHomeomorph n x = oneSidedAddCAToShift n x := rfl

/-- Inverse evaluation of `oneSidedAddCAShiftHomeomorph n`. -/
@[simp, grind =]
theorem oneSidedAddCAShiftHomeomorph_symm_apply (n : ℕ) (y : ℕ → ZMod n) :
    (oneSidedAddCAShiftHomeomorph n).symm y = shiftToOneSidedAddCA n y := rfl

/-- `oneSidedAddCAShiftHomeomorph n` is a topological conjugacy from `oneSidedAddCA n` to
`oneSidedShift`. -/
theorem isTopologicalConjugacy_oneSidedAddCAShiftHomeomorph (n : ℕ) :
    (oneSidedAddCAShiftHomeomorph n).IsTopologicalConjugacy
      (oneSidedAddCA n) (oneSidedShift (A := ZMod n)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  funext k
  simp only [oneSidedAddCAShiftHomeomorph_apply, oneSidedAddCAToShift_apply,
    oneSidedShift_apply, ← Function.iterate_succ_apply]

/-- **Blanchard–Maass conjugacy**: for every `n : ℕ`, `(ℕ → ZMod n, oneSidedAddCA n)` is
topologically conjugate to `(ℕ → ZMod n, oneSidedShift)`. -/
theorem isTopologicallyConjugate_oneSidedAddCA_oneSidedShift (n : ℕ) :
    IsTopologicallyConjugate (oneSidedAddCA n) (oneSidedShift (A := ZMod n)) :=
  isTopologicallyConjugate_iff.mpr
    ⟨oneSidedAddCAShiftHomeomorph n, isTopologicalConjugacy_oneSidedAddCAShiftHomeomorph n⟩

end BlanchardMaassConjugacy

/-! ### Chinese remainder topological conjugacy for coprime moduli -/

section CRTConjugacy

/-- Explicit Chinese remainder homeomorphism
`(ℤ → ZMod (m * n)) ≃ₜ (ℤ → ZMod m) × (ℤ → ZMod n)` induced coordinatewise by
`ZMod.chineseRemainder hmn`. -/
def addCACRTHomeomorph {m n : ℕ} (hmn : m.Coprime n) :
    (ℤ → ZMod (m * n)) ≃ₜ (ℤ → ZMod m) × (ℤ → ZMod n) where
  toFun x := (fun i ↦ (ZMod.chineseRemainder hmn (x i)).1,
    fun i ↦ (ZMod.chineseRemainder hmn (x i)).2)
  invFun p := fun i ↦ (ZMod.chineseRemainder hmn).symm (p.1 i, p.2 i)
  left_inv x := by
    funext i
    simp
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp
    · simp
  continuous_toFun :=
    (continuous_pi fun i ↦
      (continuous_of_discreteTopology (f := fun a : ZMod (m * n) ↦
        (ZMod.chineseRemainder hmn a).1)).comp (continuous_apply i)).prodMk
      (continuous_pi fun i ↦
        (continuous_of_discreteTopology (f := fun a : ZMod (m * n) ↦
          (ZMod.chineseRemainder hmn a).2)).comp (continuous_apply i))
  continuous_invFun :=
    continuous_pi fun i ↦
      (continuous_of_discreteTopology (f := fun q : ZMod m × ZMod n ↦
        (ZMod.chineseRemainder hmn).symm q)).comp
        (((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd))

/-- Forward evaluation of `addCACRTHomeomorph hmn`. -/
@[simp, grind =]
theorem addCACRTHomeomorph_apply {m n : ℕ} (hmn : m.Coprime n) (x : ℤ → ZMod (m * n)) :
    addCACRTHomeomorph hmn x =
      (fun i ↦ (ZMod.chineseRemainder hmn (x i)).1,
        fun i ↦ (ZMod.chineseRemainder hmn (x i)).2) := rfl

/-- Inverse evaluation of `addCACRTHomeomorph hmn`. -/
@[simp, grind =]
theorem addCACRTHomeomorph_symm_apply {m n : ℕ} (hmn : m.Coprime n)
    (p : (ℤ → ZMod m) × (ℤ → ZMod n)) (i : ℤ) :
    (addCACRTHomeomorph hmn).symm p i =
      (ZMod.chineseRemainder hmn).symm (p.1 i, p.2 i) := rfl

/-- `addCACRTHomeomorph hmn` is a topological conjugacy from `addCA (m * n)` to
`Prod.map (addCA m) (addCA n)`. -/
theorem isTopologicalConjugacy_addCACRTHomeomorph {m n : ℕ} (hmn : m.Coprime n) :
    (addCACRTHomeomorph hmn).IsTopologicalConjugacy
      (addCA (m * n)) (Prod.map (addCA m) (addCA n)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [addCACRTHomeomorph_apply, addCA_apply, Prod.map_apply, map_add, Prod.fst_add]
  · simp only [addCACRTHomeomorph_apply, addCA_apply, Prod.map_apply, map_add, Prod.snd_add]

/-- **CRT product conjugacy**: for coprime `m, n : ℕ`, `(ℤ → ZMod (m * n), addCA (m * n))` is
topologically conjugate to the product system
`((ℤ → ZMod m) × (ℤ → ZMod n), Prod.map (addCA m) (addCA n))`. -/
theorem isTopologicallyConjugate_addCA_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    IsTopologicallyConjugate (addCA (m * n)) (Prod.map (addCA m) (addCA n)) :=
  isTopologicallyConjugate_iff.mpr
    ⟨addCACRTHomeomorph hmn, isTopologicalConjugacy_addCACRTHomeomorph hmn⟩

end CRTConjugacy

/-! ### Concrete non-vacuity and separation witnesses on `ZMod 2` and `ZMod 6` -/

section Witnesses

/-- On `ZMod 2`, for `twoSidedSeed 2`, columns `0`, `-1`, and `-2` have exact least positive periods
`1`, `2`, and `4`, respectively. -/
theorem hasLeastPeriod_twoSidedSeed_zmod2_columns :
    HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) 0) 1 ∧
      HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-1)) 2 ∧
      HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-2)) 4 := by
  have hcol0 : HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) 0) 1 := by
    refine ⟨by omega, fun j ↦ ?_, fun k hk _ ↦ hk⟩
    simp only [spaceTimeColumn_apply, addCA_iterate_twoSidedSeed_zero]
  have hsum0 : addCAColumnPeriodSum 2 (twoSidedSeed 2) 0 1 = 1 := by
    simp [addCAColumnPeriodSum_apply, addCA_iterate_twoSidedSeed_zero]
  have hord0 : addOrderOf (addCAColumnPeriodSum 2 (twoSidedSeed 2) 0 1) = 2 := by
    rw [hsum0, ZMod.addOrderOf_one]
  have hcol_m1 : HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-1)) 2 := by
    have h := hasLeastPeriod_addCAColumn_sub_one 2 (twoSidedSeed 2) 0 hcol0
    simpa only [zero_sub, hord0, one_mul] using h
  have hsum_m1 : addCAColumnPeriodSum 2 (twoSidedSeed 2) (-1) 2 = 1 := by
    rw [addCAColumnPeriodSum_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (addCA 2)^[0] (twoSidedSeed 2) (-1) = 0 := by simp
    have h1 : (addCA 2)^[1] (twoSidedSeed 2) (-1) = 1 := by simp [addCA_apply]
    rw [h0, h1, zero_add]
  have hord_m1 : addOrderOf (addCAColumnPeriodSum 2 (twoSidedSeed 2) (-1) 2) = 2 := by
    rw [hsum_m1, ZMod.addOrderOf_one]
  have hcol_m2 : HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-2)) 4 := by
    have h := hasLeastPeriod_addCAColumn_sub_one 2 (twoSidedSeed 2) (-1) hcol_m1
    have hidx : (-1 : ℤ) - 1 = -2 := by omega
    rw [hidx, hord_m1] at h
    exact h
  exact ⟨hcol0, hcol_m1, hcol_m2⟩

/-- On `ZMod 2`, for `twoSidedSeed 2`, column `-3` has exact least positive period `4`, equal to
that of column `-2`: the period-multiplication factor `addOrderOf (addCAColumnPeriodSum ...)` is
`1` when the period sum vanishes. -/
theorem hasLeastPeriod_twoSidedSeed_zmod2_neg_three :
    addCAColumnPeriodSum 2 (twoSidedSeed 2) (-2) 4 = 0 ∧
      HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-3)) 4 := by
  have hcol_m2 : HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-2)) 4 :=
    hasLeastPeriod_twoSidedSeed_zmod2_columns.2.2
  have hval : ∀ k : ℕ, (addCA 2)^[k] (twoSidedSeed 2) (-2) = (k.choose 2 : ZMod 2) := by
    intro k
    rw [addCA_iterate_apply]
    by_cases hk : 2 < k + 1
    · rw [Finset.sum_eq_single 2]
      · simp
      · intro r _ hr
        have hne : (-2 : ℤ) + (r : ℤ) ≠ 0 := by omega
        rw [twoSidedSeed_of_ne_zero 2 hne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hle : k < 2 := by omega
      rw [Nat.choose_eq_zero_of_lt hle, Nat.cast_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hne : (-2 : ℤ) + (r : ℤ) ≠ 0 := by omega
      rw [twoSidedSeed_of_ne_zero 2 hne, mul_zero]
  have hsum : addCAColumnPeriodSum 2 (twoSidedSeed 2) (-2) 4 = 0 := by
    rw [addCAColumnPeriodSum_apply]
    simp_rw [hval]
    decide
  have hord : addOrderOf (addCAColumnPeriodSum 2 (twoSidedSeed 2) (-2) 4) = 1 := by
    rw [hsum, addOrderOf_zero]
  have hcol_m3 : HasLeastPeriod (spaceTimeColumn (addCA 2) (twoSidedSeed 2) (-3)) 4 := by
    have h := hasLeastPeriod_addCAColumn_sub_one 2 (twoSidedSeed 2) (-2) hcol_m2
    have hidx : (-2 : ℤ) - 1 = -3 := by omega
    rw [hidx, hord, mul_one] at h
    exact h
  exact ⟨hsum, hcol_m3⟩

/-- On `ZMod 6`, `addCA 6` splits topologically as `Prod.map (addCA 2) (addCA 3)` via CRT, and for
`x = fun i ↦ if i = 0 then (2 : ZMod 6) else 0`, column `0` has period `1` while column `-1` has
exact least positive period `3` (a proper nontrivial divisor of `6`). -/
theorem addCA_zmod6_crt_and_proper_period_factor :
    IsTopologicallyConjugate (addCA 6) (Prod.map (addCA 2) (addCA 3)) ∧
      let x : ℤ → ZMod 6 := fun i ↦ if i = 0 then 2 else 0
      HasLeastPeriod (spaceTimeColumn (addCA 6) x 0) 1 ∧
        HasLeastPeriod (spaceTimeColumn (addCA 6) x (-1)) 3 := by
  refine ⟨isTopologicallyConjugate_addCA_mul_of_coprime (by decide : Nat.Coprime 2 3), ?_⟩
  intro x
  have hx0 : ∀ k : ℕ, (addCA 6)^[k] x 0 = 2 := by
    intro k
    rw [addCA_iterate_apply, Finset.sum_range_succ']
    have hrest :
        ∑ r ∈ Finset.range k, (k.choose (r + 1) : ZMod 6) * x (0 + ((r + 1 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (0 : ℤ) + ((r + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [show x (0 + ((r + 1 : ℕ) : ℤ)) = 0 from ite_eq_right hne, mul_zero]
    rw [hrest, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
    rfl
  have hcol0 : HasLeastPeriod (spaceTimeColumn (addCA 6) x 0) 1 :=
    ⟨by omega, fun j ↦ by simp only [spaceTimeColumn_apply, hx0], fun k hk _ ↦ hk⟩
  have hsum0 : addCAColumnPeriodSum 6 x 0 1 = 2 := by
    simp [addCAColumnPeriodSum_apply, hx0]
  have hord0 : addOrderOf (addCAColumnPeriodSum 6 x 0 1) = 3 := by
    rw [hsum0]
    have hcoe : (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) := rfl
    rw [hcoe, ZMod.addOrderOf_coe 2 (by decide)]
    decide
  have hcol_m1 : HasLeastPeriod (spaceTimeColumn (addCA 6) x (-1)) 3 := by
    have h := hasLeastPeriod_addCAColumn_sub_one 6 x 0 hcol0
    simpa only [zero_sub, hord0, one_mul] using h
  exact ⟨hcol0, hcol_m1⟩

end Witnesses

end Dynamics
