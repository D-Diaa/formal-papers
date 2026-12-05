module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fourier--Motzkin Elimination: Single-Step Projection, Back-Substitution, and Growth Bounds

Single-step and multi-step Fourier--Motzkin elimination for finite linear inequality systems over
variable index type `V` and linearly ordered field `K`, covering single-step and global projection
correctness, reverse-order back-substitution, and doubly exponential growth bounds.

## Main definitions

- `PaperLib.Optimization.FourierMotzkin.LinearInequality`,
  `PaperLib.Optimization.FourierMotzkin.LinearInequality.Holds`,
  `PaperLib.Optimization.FourierMotzkin.solutionSet`,
  `PaperLib.Optimization.FourierMotzkin.ImpliedBy`,
  `PaperLib.Optimization.FourierMotzkin.Irredundant`.
- `PaperLib.Optimization.FourierMotzkin.posRows`,
  `PaperLib.Optimization.FourierMotzkin.negRows`,
  `PaperLib.Optimization.FourierMotzkin.zeroRows`,
  `PaperLib.Optimization.FourierMotzkin.upperBound`,
  `PaperLib.Optimization.FourierMotzkin.lowerBound`,
  `PaperLib.Optimization.FourierMotzkin.combinePair`,
  `PaperLib.Optimization.FourierMotzkin.elimVar`,
  `PaperLib.Optimization.FourierMotzkin.dropCoords`,
  `PaperLib.Optimization.FourierMotzkin.elimList`,
  `PaperLib.Optimization.FourierMotzkin.InStageInterval`,
  `PaperLib.Optimization.FourierMotzkin.backSubstituteFrom`.

## Main results

- `PaperLib.Optimization.FourierMotzkin.update_mem_solutionSet_iff`,
  `PaperLib.Optimization.FourierMotzkin.mem_solutionSet_elimVar_iff`,
  `PaperLib.Optimization.FourierMotzkin.image_dropCoords_singleton_elimVar`.
- `PaperLib.Optimization.FourierMotzkin.mem_solutionSet_elimList_iff`,
  `PaperLib.Optimization.FourierMotzkin.image_dropCoords_elimList`,
  `PaperLib.Optimization.FourierMotzkin.nonempty_solutionSet_iff_forall_bound_nonneg`,
  `PaperLib.Optimization.FourierMotzkin.mem_solutionSet_iff_forall_inStageInterval`,
  `PaperLib.Optimization.FourierMotzkin.exists_backSubstitution_of_nonempty`.
- `PaperLib.Optimization.FourierMotzkin.length_elimVar_le`,
  `PaperLib.Optimization.FourierMotzkin.length_elimList_mul_pow_le`,
  `PaperLib.Optimization.FourierMotzkin.length_elimList_le_field`.

## References

- G. B. Dantzig and B. C. Eaves, "Fourier-Motzkin elimination and its dual",
  J. Combin. Theory Ser. A 14 (1973), 288--297, DOI:10.1016/0097-3165(73)90004-6.
- H. P. Williams, "Fourier-Motzkin elimination extension to integer programming problems",
  J. Combin. Theory Ser. A 21 (1976), 118--123, DOI:10.1016/0097-3165(76)90055-8.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI:10.1007/978-3-319-11008-0.
-/

public section

namespace PaperLib.Optimization.FourierMotzkin

/-! ### 1. Linear Inequalities, Solution Sets, Implication, and Irredundancy -/

/-- A linear inequality $\langle a, y \rangle \le b$ over variable index type `V` and scalar
type `K`, consisting of `coeffs : V → K` and `bound : K`. -/
@[ext]
structure LinearInequality (V K : Type*) where
  /-- The coefficient vector $a \in K^V$. -/
  coeffs : V → K
  /-- The right-hand side scalar bound $b \in K$. -/
  bound : K

namespace LinearInequality

@[simp] theorem coeffs_mk {V K : Type*} (a : V → K) (b : K) :
    (LinearInequality.mk a b).coeffs = a := by rfl

@[simp] theorem bound_mk {V K : Type*} (a : V → K) (b : K) :
    (LinearInequality.mk a b).bound = b := by rfl

@[simp] theorem eta {V K : Type*} (q : LinearInequality V K) :
    LinearInequality.mk q.coeffs q.bound = q := by rfl

/-- Satisfaction of `q` by `y : V → K`, holding when $\sum_{v \in V} q_v y_v \le b$. -/
def Holds {V K : Type*} [Fintype V] [Semiring K] [PartialOrder K]
    (q : LinearInequality V K) (y : V → K) : Prop :=
  ∑ v : V, q.coeffs v * y v ≤ q.bound

/-- Definitional unfolding of `LinearInequality.Holds`. -/
theorem holds_def {V K : Type*} [Fintype V] [Semiring K] [PartialOrder K]
    (q : LinearInequality V K) (y : V → K) :
    q.Holds y = (∑ v : V, q.coeffs v * y v ≤ q.bound) := by rfl

@[simp, grind =] theorem holds_iff {V K : Type*} [Fintype V] [Semiring K] [PartialOrder K]
    (q : LinearInequality V K) (y : V → K) :
    q.Holds y ↔ ∑ v : V, q.coeffs v * y v ≤ q.bound := by rfl

end LinearInequality

section SystemDefs

variable {V K : Type*} [Fintype V] [Semiring K] [PartialOrder K]

/-- The polyhedral solution set $P(S) = \{y \in K^V : \forall q \in S,\; q.\mathrm{Holds}\; y\}$. -/
def solutionSet (S : List (LinearInequality V K)) : Set (V → K) :=
  {y | ∀ q ∈ S, q.Holds y}

/-- Definitional unfolding of `solutionSet`. -/
theorem solutionSet_def (S : List (LinearInequality V K)) :
    solutionSet S = {y | ∀ q ∈ S, q.Holds y} := by rfl

@[grind =] theorem mem_solutionSet_iff {S : List (LinearInequality V K)} {y : V → K} :
    y ∈ solutionSet S ↔ ∀ q ∈ S, q.Holds y := by rfl

@[simp] theorem solutionSet_nil :
    solutionSet ([] : List (LinearInequality V K)) = Set.univ := by
  ext y; simp [mem_solutionSet_iff]

@[simp] theorem solutionSet_cons (q : LinearInequality V K) (S : List (LinearInequality V K)) :
    solutionSet (q :: S) = {y | q.Holds y} ∩ solutionSet S := by
  ext y; simp [mem_solutionSet_iff]

/-- Semantic implication: `q.ImpliedBy S` holds when every `y ∈ solutionSet S` satisfies `q`. -/
def ImpliedBy (q : LinearInequality V K) (S : List (LinearInequality V K)) : Prop :=
  ∀ y ∈ solutionSet S, q.Holds y

/-- Definitional unfolding of `ImpliedBy`. -/
theorem impliedBy_def (q : LinearInequality V K) (S : List (LinearInequality V K)) :
    ImpliedBy q S = (∀ y ∈ solutionSet S, q.Holds y) := by rfl

@[grind =] theorem impliedBy_iff
    {q : LinearInequality V K} {S : List (LinearInequality V K)} :
    ImpliedBy q S ↔ ∀ y ∈ solutionSet S, q.Holds y := by rfl

/-- Irredundancy of `S`: no entry `S[i]` is implied by the remaining entries `S.eraseIdx i`. -/
def Irredundant (S : List (LinearInequality V K)) : Prop :=
  ∀ i : Fin S.length, ¬ ImpliedBy S[i] (S.eraseIdx i)

/-- Definitional unfolding of `Irredundant`. -/
theorem irredundant_def (S : List (LinearInequality V K)) :
    Irredundant S = (∀ i : Fin S.length, ¬ ImpliedBy S[i] (S.eraseIdx i)) := by rfl

@[grind =] theorem irredundant_iff {S : List (LinearInequality V K)} :
    Irredundant S ↔ ∀ i : Fin S.length, ¬ ImpliedBy S[i] (S.eraseIdx i) := by rfl

theorem irredundant_nil :
    Irredundant ([] : List (LinearInequality V K)) := fun i ↦ Fin.elim0 i

end SystemDefs

/-! ### 2. Row Partitions, Normalized Bounds, Pair Combination, and Single-Step Elimination -/

section RowPartition

variable {V K : Type*} [Zero K] [LinearOrder K]

/-- Sublist of inequalities in `S` with strictly positive `s`-coefficient ($I^+(S, s)$). -/
def posRows (S : List (LinearInequality V K)) (s : V) : List (LinearInequality V K) :=
  S.filter fun q ↦ decide (0 < q.coeffs s)

/-- Definitional unfolding of `posRows`. -/
theorem posRows_def (S : List (LinearInequality V K)) (s : V) :
    posRows S s = S.filter fun q ↦ decide (0 < q.coeffs s) := by rfl

@[simp, grind =] theorem mem_posRows_iff {S : List (LinearInequality V K)} {s : V}
    {q : LinearInequality V K} : q ∈ posRows S s ↔ q ∈ S ∧ 0 < q.coeffs s := by simp [posRows]

/-- Sublist of inequalities in `S` with strictly negative `s`-coefficient ($I^-(S, s)$). -/
def negRows (S : List (LinearInequality V K)) (s : V) : List (LinearInequality V K) :=
  S.filter fun q ↦ decide (q.coeffs s < 0)

/-- Definitional unfolding of `negRows`. -/
theorem negRows_def (S : List (LinearInequality V K)) (s : V) :
    negRows S s = S.filter fun q ↦ decide (q.coeffs s < 0) := by rfl

@[simp, grind =] theorem mem_negRows_iff {S : List (LinearInequality V K)} {s : V}
    {q : LinearInequality V K} : q ∈ negRows S s ↔ q ∈ S ∧ q.coeffs s < 0 := by simp [negRows]

/-- Sublist of inequalities in `S` with zero `s`-coefficient ($I^0(S, s)$). -/
def zeroRows (S : List (LinearInequality V K)) (s : V) : List (LinearInequality V K) :=
  S.filter fun q ↦ decide (q.coeffs s = 0)

/-- Definitional unfolding of `zeroRows`. -/
theorem zeroRows_def (S : List (LinearInequality V K)) (s : V) :
    zeroRows S s = S.filter fun q ↦ decide (q.coeffs s = 0) := by rfl

@[simp, grind =] theorem mem_zeroRows_iff {S : List (LinearInequality V K)} {s : V}
    {q : LinearInequality V K} : q ∈ zeroRows S s ↔ q ∈ S ∧ q.coeffs s = 0 := by simp [zeroRows]

/-- Row-count partition identity $|I^+(S, s)| + |I^-(S, s)| + |I^0(S, s)| = |S|$. -/
theorem length_posRows_add_negRows_add_zeroRows
    (S : List (LinearInequality V K)) (s : V) :
    (posRows S s).length + (negRows S s).length + (zeroRows S s).length = S.length := by
  induction S with
  | nil => simp [posRows, negRows, zeroRows]
  | cons q S ih =>
    simp only [posRows, negRows, zeroRows] at ih ⊢
    rcases lt_trichotomy (q.coeffs s) 0 with hneg | hzero | hpos
    · simp [hneg, hneg.not_gt, hneg.ne]; omega
    · simp [hzero]; omega
    · simp [hpos, hpos.not_gt, hpos.ne']; omega

end RowPartition

section EliminationOps

variable {V K : Type*} [DecidableEq V] [Field K] [LinearOrder K]

/-- Normalized upper bound $U_q(y) = \frac{1}{|q_s|}\bigl(b - \sum_{v \neq s} q_v y_v\bigr)$. -/
def upperBound [Fintype V] (q : LinearInequality V K) (s : V) (y : V → K) : K :=
  (1 / |q.coeffs s|) * (q.bound - ∑ v ∈ Finset.univ.erase s, q.coeffs v * y v)

/-- Definitional unfolding of `upperBound`. -/
theorem upperBound_def [Fintype V] (q : LinearInequality V K) (s : V) (y : V → K) :
    upperBound q s y =
      (1 / |q.coeffs s|) * (q.bound - ∑ v ∈ Finset.univ.erase s, q.coeffs v * y v) := by rfl

/-- Normalized lower bound $L_q(y) = \frac{1}{|q_s|}\bigl(\sum_{v \neq s} q_v y_v - b\bigr)$. -/
def lowerBound [Fintype V] (q : LinearInequality V K) (s : V) (y : V → K) : K :=
  (1 / |q.coeffs s|) * ((∑ v ∈ Finset.univ.erase s, q.coeffs v * y v) - q.bound)

/-- Definitional unfolding of `lowerBound`. -/
theorem lowerBound_def [Fintype V] (q : LinearInequality V K) (s : V) (y : V → K) :
    lowerBound q s y =
      (1 / |q.coeffs s|) * ((∑ v ∈ Finset.univ.erase s, q.coeffs v * y v) - q.bound) := by rfl

/-- Fourier--Motzkin pair combination of `q₁` and `q₂` eliminating `s`. -/
def combinePair (q₁ q₂ : LinearInequality V K) (s : V) : LinearInequality V K where
  coeffs v := if v = s then 0 else
    (1 / |q₁.coeffs s|) * q₁.coeffs v + (1 / |q₂.coeffs s|) * q₂.coeffs v
  bound := (1 / |q₁.coeffs s|) * q₁.bound + (1 / |q₂.coeffs s|) * q₂.bound

/-- Definitional unfolding of `combinePair`. -/
theorem combinePair_def (q₁ q₂ : LinearInequality V K) (s : V) :
    combinePair q₁ q₂ s =
      { coeffs := fun v ↦ if v = s then 0 else
          (1 / |q₁.coeffs s|) * q₁.coeffs v + (1 / |q₂.coeffs s|) * q₂.coeffs v
        bound := (1 / |q₁.coeffs s|) * q₁.bound + (1 / |q₂.coeffs s|) * q₂.bound } := by rfl

@[simp] theorem combinePair_coeffs_self (q₁ q₂ : LinearInequality V K) (s : V) :
    (combinePair q₁ q₂ s).coeffs s = 0 := by simp [combinePair]

@[simp] theorem combinePair_coeffs_of_ne (q₁ q₂ : LinearInequality V K) {s v : V} (hv : v ≠ s) :
    (combinePair q₁ q₂ s).coeffs v =
      (1 / |q₁.coeffs s|) * q₁.coeffs v + (1 / |q₂.coeffs s|) * q₂.coeffs v := by
  simp [combinePair, hv]

@[simp] theorem combinePair_bound (q₁ q₂ : LinearInequality V K) (s : V) :
    (combinePair q₁ q₂ s).bound =
      (1 / |q₁.coeffs s|) * q₁.bound + (1 / |q₂.coeffs s|) * q₂.bound := by rfl

/-- Single-step Fourier--Motzkin elimination of `s` from `S`: retains `zeroRows S s` and appends
`combinePair q₁ q₂ s` for every `(q₁, q₂) ∈ posRows S s × negRows S s`. -/
def elimVar (S : List (LinearInequality V K)) (s : V) : List (LinearInequality V K) :=
  zeroRows S s ++ (posRows S s).flatMap fun q₁ ↦
    (negRows S s).map fun q₂ ↦ combinePair q₁ q₂ s

/-- Definitional unfolding of `elimVar`. -/
theorem elimVar_def (S : List (LinearInequality V K)) (s : V) :
    elimVar S s = zeroRows S s ++ (posRows S s).flatMap fun q₁ ↦
      (negRows S s).map fun q₂ ↦ combinePair q₁ q₂ s := by rfl

@[grind =] theorem mem_elimVar_iff {S : List (LinearInequality V K)} {s : V}
    {q : LinearInequality V K} :
    q ∈ elimVar S s ↔
      q ∈ zeroRows S s ∨
        ∃ q₁ ∈ posRows S s, ∃ q₂ ∈ negRows S s, combinePair q₁ q₂ s = q := by
  simp [elimVar]

/-- Output row count $|\mathrm{elim}(S, s)| = |I^+(S, s)| \cdot |I^-(S, s)| + |I^0(S, s)|$. -/
theorem elimVar_length (S : List (LinearInequality V K)) (s : V) :
    (elimVar S s).length =
      (posRows S s).length * (negRows S s).length + (zeroRows S s).length := by
  simp [elimVar, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, add_comm]

/-- Eliminating `s` zeroes out the `s`-coefficient in every row of `elimVar S s`. -/
theorem coeffs_eq_zero_of_mem_elimVar {S : List (LinearInequality V K)} {s : V}
    {q : LinearInequality V K} (hq : q ∈ elimVar S s) : q.coeffs s = 0 := by
  rw [mem_elimVar_iff] at hq
  rcases hq with hz | ⟨q₁, _, q₂, _, rfl⟩
  · exact (mem_zeroRows_iff.mp hz).2
  · exact combinePair_coeffs_self q₁ q₂ s

/-- Eliminating `s` preserves any variable `v` whose coefficient already vanishes across `S`. -/
theorem coeffs_eq_zero_preserved_of_mem_elimVar
    {S : List (LinearInequality V K)} {s v : V} (hzero : ∀ r ∈ S, r.coeffs v = 0)
    {q : LinearInequality V K} (hq : q ∈ elimVar S s) : q.coeffs v = 0 := by
  rw [mem_elimVar_iff] at hq
  rcases hq with hz | ⟨q₁, hq₁, q₂, hq₂, rfl⟩
  · exact hzero q (mem_zeroRows_iff.mp hz).1
  · by_cases hvs : v = s
    · subst hvs; exact combinePair_coeffs_self q₁ q₂ v
    · rw [combinePair_coeffs_of_ne q₁ q₂ hvs, hzero q₁ (mem_posRows_iff.mp hq₁).1,
        hzero q₂ (mem_negRows_iff.mp hq₂).1]
      simp

end EliminationOps

/-! ### 3. Single-Step Projection Correctness -/

section SingleStepProjection

private lemma sum_mul_update_eq {V K : Type*} [Fintype V] [DecidableEq V] [Semiring K]
    (a y : V → K) (s : V) (t : K) :
    ∑ v : V, a v * Function.update y s t v =
      a s * t + ∑ v ∈ Finset.univ.erase s, a v * y v := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

/-- When `q.coeffs s = 0`, satisfaction of `q` is invariant under updating coordinate `s`. -/
theorem holds_update_iff_of_coeffs_eq_zero {V K : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring K] [PartialOrder K]
    {q : LinearInequality V K} {s : V} (hq : q.coeffs s = 0) (y : V → K) (t : K) :
    q.Holds (Function.update y s t) ↔ q.Holds y := by
  simp only [LinearInequality.holds_iff]
  rw [sum_mul_update_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
    hq, zero_mul, zero_mul]

/-- When `q.coeffs s = 0` and `q.Holds y`, `q.Holds (Function.update y s t)` for every `t`. -/
theorem holds_update_of_coeffs_eq_zero {V K : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring K] [PartialOrder K]
    {q : LinearInequality V K} {s : V} (hq : q.coeffs s = 0)
    {y : V → K} (hy : q.Holds y) (t : K) :
    q.Holds (Function.update y s t) :=
  (holds_update_iff_of_coeffs_eq_zero hq y t).mpr hy

private lemma le_foldl_max {K : Type*} [LinearOrder K] :
    ∀ (a : K) (L : List K) {x : K}, x ∈ a :: L → x ≤ L.foldl max a
  | _, [], _, hx => by simp_all
  | _, _ :: L, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_left _ _).trans (le_foldl_max (max _ _) L List.mem_cons_self)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans (le_foldl_max (max _ _) L List.mem_cons_self)
      · exact le_foldl_max (max _ _) L (List.mem_cons_of_mem _ hx)

private lemma foldl_max_le {K : Type*} [LinearOrder K] :
    ∀ (a : K) (L : List K) {u : K}, (∀ x ∈ a :: L, x ≤ u) → L.foldl max a ≤ u
  | a, [], _, hu => hu a List.mem_cons_self
  | a, b :: L, _, hu => by
    refine foldl_max_le (max a b) L fun x hx ↦ ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact max_le (hu a List.mem_cons_self) (hu b (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hu x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private lemma exists_in_interval_of_pairwise_le {V K : Type*} [Fintype V] [DecidableEq V]
    [Field K] [LinearOrder K]
    {S : List (LinearInequality V K)} {s : V} {y : V → K}
    (hpairs : ∀ q₂ ∈ negRows S s, ∀ q₁ ∈ posRows S s,
      lowerBound q₂ s y ≤ upperBound q₁ s y) :
    ∃ t : K,
      (∀ q₂ ∈ negRows S s, lowerBound q₂ s y ≤ t) ∧
      (∀ q₁ ∈ posRows S s, t ≤ upperBound q₁ s y) := by
  cases hneg : (negRows S s).map (fun q₂ ↦ lowerBound q₂ s y) with
  | cons l₀ L =>
    refine ⟨L.foldl max l₀, fun q₂ hq₂ ↦ ?_, fun q₁ hq₁ ↦ ?_⟩
    · exact le_foldl_max l₀ L (hneg ▸ List.mem_map_of_mem hq₂)
    · refine foldl_max_le l₀ L fun x hx ↦ ?_
      rw [← hneg, List.mem_map] at hx
      rcases hx with ⟨q₂, hq₂, rfl⟩
      exact hpairs q₂ hq₂ q₁ hq₁
  | nil =>
    have hno_neg : ∀ q₂ ∈ negRows S s, False := fun q₂ hq₂ ↦ by
      have hmem : lowerBound q₂ s y ∈ (negRows S s).map (fun q₂ ↦ lowerBound q₂ s y) :=
        List.mem_map_of_mem hq₂
      rw [hneg] at hmem; cases hmem
    cases hpos : (posRows S s).map (fun q₁ ↦ upperBound q₁ s y) with
    | nil =>
      refine ⟨0, fun q₂ hq₂ ↦ False.elim (hno_neg q₂ hq₂), fun q₁ hq₁ ↦ ?_⟩
      have hmem : upperBound q₁ s y ∈ (posRows S s).map (fun q₁ ↦ upperBound q₁ s y) :=
        List.mem_map_of_mem hq₁
      rw [hpos] at hmem; cases hmem
    | cons u₀ U =>
      refine ⟨U.foldl min u₀, fun q₂ hq₂ ↦ False.elim (hno_neg q₂ hq₂), fun q₁ hq₁ ↦ ?_⟩
      exact le_foldl_max (K := Kᵒᵈ) u₀ U (hpos ▸ List.mem_map_of_mem hq₁)

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- A combined pair `combinePair q₁ q₂ s` holds at `y` if and only if
`lowerBound q₂ s y ≤ upperBound q₁ s y`. -/
theorem combinePair_holds_iff (q₁ q₂ : LinearInequality V K) (s : V) (y : V → K) :
    (combinePair q₁ q₂ s).Holds y ↔ lowerBound q₂ s y ≤ upperBound q₁ s y := by
  rw [LinearInequality.holds_iff, combinePair_bound, lowerBound_def, upperBound_def]
  have hsum : ∑ v : V, (combinePair q₁ q₂ s).coeffs v * y v =
      (1 / |q₁.coeffs s|) * (∑ v ∈ Finset.univ.erase s, q₁.coeffs v * y v) +
      (1 / |q₂.coeffs s|) * (∑ v ∈ Finset.univ.erase s, q₂.coeffs v * y v) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      combinePair_coeffs_self, zero_mul, zero_add]
    have hcongr : ∑ v ∈ Finset.univ.erase s, (combinePair q₁ q₂ s).coeffs v * y v =
        ∑ v ∈ Finset.univ.erase s,
          ((1 / |q₁.coeffs s|) * (q₁.coeffs v * y v) +
           (1 / |q₂.coeffs s|) * (q₂.coeffs v * y v)) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [combinePair_coeffs_of_ne q₁ q₂ (Finset.ne_of_mem_erase hv)]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- When `0 < q.coeffs s`, `q.Holds (Function.update y s t) ↔ t ≤ upperBound q s y`. -/
theorem holds_update_iff_le_upperBound
    {q : LinearInequality V K} {s : V} (hq : 0 < q.coeffs s) (y : V → K) (t : K) :
    q.Holds (Function.update y s t) ↔ t ≤ upperBound q s y := by
  rw [LinearInequality.holds_iff, sum_mul_update_eq, upperBound_def, abs_of_pos hq]
  set rest := ∑ v ∈ Finset.univ.erase s, q.coeffs v * y v
  constructor <;> intro h
  · have h1 : q.coeffs s * t ≤ q.bound - rest := by linarith
    calc t = (1 / q.coeffs s) * (q.coeffs s * t) := by
          rw [← mul_assoc, one_div_mul_cancel hq.ne', one_mul]
      _ ≤ (1 / q.coeffs s) * (q.bound - rest) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hq.le)
  · have h1 : q.coeffs s * t ≤ q.coeffs s * ((1 / q.coeffs s) * (q.bound - rest)) :=
      mul_le_mul_of_nonneg_left h hq.le
    rw [← mul_assoc, mul_one_div_cancel hq.ne', one_mul] at h1
    linarith

/-- When `q.coeffs s < 0`, `q.Holds (Function.update y s t) ↔ lowerBound q s y ≤ t`. -/
theorem holds_update_iff_lowerBound_le
    {q : LinearInequality V K} {s : V} (hq : q.coeffs s < 0) (y : V → K) (t : K) :
    q.Holds (Function.update y s t) ↔ lowerBound q s y ≤ t := by
  rw [LinearInequality.holds_iff, sum_mul_update_eq, lowerBound_def, abs_of_neg hq]
  set rest := ∑ v ∈ Finset.univ.erase s, q.coeffs v * y v
  have hpos : 0 < -q.coeffs s := neg_pos.mpr hq
  constructor <;> intro h
  · have h1 : rest - q.bound ≤ (-q.coeffs s) * t := by linarith
    calc (1 / -q.coeffs s) * (rest - q.bound) ≤ (1 / -q.coeffs s) * ((-q.coeffs s) * t) :=
          mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hpos.le)
      _ = t := by rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]
  · have h1 : (-q.coeffs s) * ((1 / -q.coeffs s) * (rest - q.bound)) ≤ (-q.coeffs s) * t :=
      mul_le_mul_of_nonneg_left h hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at h1
    linarith

/-- Fiber interval characterization for a single elimination step: `Function.update y s t` solves
`S` if and only if `y` solves `elimVar S s` and `t` lies between all normalized lower bounds from
`negRows S s` and all normalized upper bounds from `posRows S s`. -/
theorem update_mem_solutionSet_iff
    {S : List (LinearInequality V K)} {s : V} {y : V → K} {t : K} :
    Function.update y s t ∈ solutionSet S ↔
      y ∈ solutionSet (elimVar S s) ∧
        (∀ q₂ ∈ negRows S s, lowerBound q₂ s y ≤ t) ∧
        (∀ q₁ ∈ posRows S s, t ≤ upperBound q₁ s y) := by
  rw [mem_solutionSet_iff, mem_solutionSet_iff]
  constructor
  · intro hy
    refine ⟨fun q hq ↦ ?_, fun q₂ hq₂ ↦ ?_, fun q₁ hq₁ ↦ ?_⟩
    · rw [mem_elimVar_iff] at hq
      rcases hq with hz | ⟨q₁, hq₁, q₂, hq₂, rfl⟩
      · obtain ⟨hqS, hq0⟩ := mem_zeroRows_iff.mp hz
        exact (holds_update_iff_of_coeffs_eq_zero hq0 y t).mp (hy q hqS)
      · obtain ⟨hq₁S, hq₁pos⟩ := mem_posRows_iff.mp hq₁
        obtain ⟨hq₂S, hq₂neg⟩ := mem_negRows_iff.mp hq₂
        have hlow := (holds_update_iff_lowerBound_le hq₂neg y t).mp (hy q₂ hq₂S)
        have hup := (holds_update_iff_le_upperBound hq₁pos y t).mp (hy q₁ hq₁S)
        exact (combinePair_holds_iff q₁ q₂ s y).mpr (hlow.trans hup)
    · obtain ⟨hq₂S, hq₂neg⟩ := mem_negRows_iff.mp hq₂
      exact (holds_update_iff_lowerBound_le hq₂neg y t).mp (hy q₂ hq₂S)
    · obtain ⟨hq₁S, hq₁pos⟩ := mem_posRows_iff.mp hq₁
      exact (holds_update_iff_le_upperBound hq₁pos y t).mp (hy q₁ hq₁S)
  · rintro ⟨helim, hlow, hup⟩ q hqS
    rcases lt_trichotomy (q.coeffs s) 0 with hneg | hzero | hpos
    · exact (holds_update_iff_lowerBound_le hneg y t).mpr
        (hlow q (mem_negRows_iff.mpr ⟨hqS, hneg⟩))
    · have hq0 : q ∈ elimVar S s :=
        mem_elimVar_iff.mpr (Or.inl (mem_zeroRows_iff.mpr ⟨hqS, hzero⟩))
      exact holds_update_of_coeffs_eq_zero hzero (helim q hq0) t
    · exact (holds_update_iff_le_upperBound hpos y t).mpr
        (hup q (mem_posRows_iff.mpr ⟨hqS, hpos⟩))

/-- Single-step Fourier--Motzkin projection theorem: `y` solves `elimVar S s` if and only if
some scalar lift `Function.update y s t` solves `S`. -/
theorem mem_solutionSet_elimVar_iff
    {S : List (LinearInequality V K)} {s : V} {y : V → K} :
    y ∈ solutionSet (elimVar S s) ↔ ∃ t : K, Function.update y s t ∈ solutionSet S := by
  constructor
  · intro hy
    have hpairs : ∀ q₂ ∈ negRows S s, ∀ q₁ ∈ posRows S s,
        lowerBound q₂ s y ≤ upperBound q₁ s y := by
      intro q₂ hq₂ q₁ hq₁
      have hcomb : combinePair q₁ q₂ s ∈ elimVar S s :=
        mem_elimVar_iff.mpr (Or.inr ⟨q₁, hq₁, q₂, hq₂, rfl⟩)
      exact (combinePair_holds_iff q₁ q₂ s y).mp (mem_solutionSet_iff.mp hy _ hcomb)
    obtain ⟨t, hlow, hup⟩ := exists_in_interval_of_pairwise_le hpairs
    exact ⟨t, update_mem_solutionSet_iff.mpr ⟨hy, hlow, hup⟩⟩
  · rintro ⟨t, ht⟩
    exact (update_mem_solutionSet_iff.mp ht).1

/-- Coordinate projection $\pi_D \colon K^V \to K^{V \setminus D}$ dropping coordinates in `D`. -/
def dropCoords {V K : Type*} (D : Finset V) (y : V → K) : {v : V // v ∉ D} → K :=
  fun v ↦ y v.1

/-- Definitional unfolding of `dropCoords`. -/
theorem dropCoords_def {V K : Type*} (D : Finset V) (y : V → K) :
    dropCoords D y = fun v ↦ y v.1 := by rfl

@[simp, grind =] theorem dropCoords_apply {V K : Type*} (D : Finset V) (y : V → K)
    (v : {v : V // v ∉ D}) :
    dropCoords D y v = y v.1 := by rfl

/-- Single-variable projection equality
$\pi_{\{s\}}(P(\mathrm{elim}(S, s))) = \pi_{\{s\}}(P(S))$. -/
theorem image_dropCoords_singleton_elimVar
    (S : List (LinearInequality V K)) (s : V) :
    dropCoords ({s} : Finset V) '' solutionSet (elimVar S s) =
      dropCoords ({s} : Finset V) '' solutionSet S := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := (mem_solutionSet_elimVar_iff).mp hy
    refine ⟨Function.update y s t, ht, ?_⟩
    ext ⟨v, hv⟩
    have hvs : v ≠ s := by simpa using hv
    simp [Function.update_of_ne hvs]
  · rintro ⟨z, hz, rfl⟩
    have hz' : Function.update z s (z s) ∈ solutionSet S := by simpa using hz
    exact ⟨z, (mem_solutionSet_elimVar_iff).mpr ⟨z s, hz'⟩, rfl⟩

end SingleStepProjection

/-! ### 4. Multi-Step Elimination and Back-Substitution -/

section MultiStepElimination

variable {V K : Type*} [DecidableEq V] [Field K] [LinearOrder K]

/-- Iterated Fourier--Motzkin elimination of an ordered list `σ` of variables from `S`. -/
def elimList (S : List (LinearInequality V K)) (σ : List V) : List (LinearInequality V K) :=
  σ.foldl elimVar S

/-- Definitional unfolding of `elimList`. -/
theorem elimList_def (S : List (LinearInequality V K)) (σ : List V) :
    elimList S σ = σ.foldl elimVar S := by rfl

@[simp] theorem elimList_nil (S : List (LinearInequality V K)) :
    elimList S [] = S := by rfl

@[simp] theorem elimList_cons (S : List (LinearInequality V K)) (s : V) (σ : List V) :
    elimList S (s :: σ) = elimList (elimVar S s) σ := by rfl

/-- Concatenation law for `elimList`. -/
theorem elimList_append (S : List (LinearInequality V K)) (σ₁ σ₂ : List V) :
    elimList S (σ₁ ++ σ₂) = elimList (elimList S σ₁) σ₂ :=
  List.foldl_append

private lemma coeffs_eq_zero_preserved_of_mem_elimList
    {S : List (LinearInequality V K)} (σ : List V) {v : V}
    (hzero : ∀ r ∈ S, r.coeffs v = 0)
    {q : LinearInequality V K} (hq : q ∈ elimList S σ) :
    q.coeffs v = 0 := by
  induction σ generalizing S with
  | nil => exact hzero q hq
  | cons s σ ih =>
    rw [elimList_cons] at hq
    exact ih (fun r hr ↦ coeffs_eq_zero_preserved_of_mem_elimVar hzero hr) hq

/-- Every eliminated variable `v ∈ σ` has coefficient `0` in every inequality of `elimList S σ`. -/
theorem coeffs_eq_zero_of_mem_elimList
    {S : List (LinearInequality V K)} {σ : List V} {v : V}
    (hv : v ∈ σ) {q : LinearInequality V K} (hq : q ∈ elimList S σ) :
    q.coeffs v = 0 := by
  induction σ generalizing S with
  | nil => cases hv
  | cons s σ ih =>
    rw [elimList_cons] at hq
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact coeffs_eq_zero_preserved_of_mem_elimList σ
        (fun r hr ↦ coeffs_eq_zero_of_mem_elimVar hr) hq
    · exact ih hv' hq

/-- Stage-`k` back-substitution interval condition for `y : V → K` along variable elimination
order `σ`: `y σ[k]` lies between all normalized lower bounds and all normalized upper bounds
in the intermediate system `elimList S (σ.take k)`. -/
def InStageInterval [Fintype V] (S : List (LinearInequality V K)) (σ : List V)
    (k : Fin σ.length) (y : V → K) : Prop :=
  let Sk := elimList S (σ.take k)
  let sk := σ[k]
  (∀ q₂ ∈ negRows Sk sk, lowerBound q₂ sk y ≤ y sk) ∧
  (∀ q₁ ∈ posRows Sk sk, y sk ≤ upperBound q₁ sk y)

/-- Definitional unfolding of `InStageInterval`. -/
theorem inStageInterval_def [Fintype V] (S : List (LinearInequality V K)) (σ : List V)
    (k : Fin σ.length) (y : V → K) :
    InStageInterval S σ k y =
      ((∀ q₂ ∈ negRows (elimList S (σ.take k)) σ[k],
          lowerBound q₂ σ[k] y ≤ y σ[k]) ∧
       (∀ q₁ ∈ posRows (elimList S (σ.take k)) σ[k],
          y σ[k] ≤ upperBound q₁ σ[k] y)) := by rfl

@[grind =] theorem inStageInterval_iff [Fintype V] {S : List (LinearInequality V K)}
    {σ : List V} {k : Fin σ.length} {y : V → K} :
    InStageInterval S σ k y ↔
      (∀ q₂ ∈ negRows (elimList S (σ.take k)) σ[k],
          lowerBound q₂ σ[k] y ≤ y σ[k]) ∧
      (∀ q₁ ∈ posRows (elimList S (σ.take k)) σ[k],
          y σ[k] ≤ upperBound q₁ σ[k] y) := by rfl

private lemma mem_solutionSet_elimList_of_forall_bound_nonneg [Fintype V]
    {S : List (LinearInequality V K)} {σ : List V} (hσ : ∀ v : V, v ∈ σ)
    (hb : ∀ q ∈ elimList S σ, 0 ≤ q.bound) (y : V → K) :
    y ∈ solutionSet (elimList S σ) := by
  rw [mem_solutionSet_iff]
  intro q hq
  rw [LinearInequality.holds_iff, Finset.sum_eq_zero fun v _ ↦ by
    rw [coeffs_eq_zero_of_mem_elimList (hσ v) hq, zero_mul]]
  exact hb q hq

end MultiStepElimination

section BackSubstitutionHelper

variable {V K : Type*} [DecidableEq V]

/-- Partial reverse-order back-substitution starting from stage `m` down to `0` along `σ`. -/
def backSubstituteFrom (σ : List V) (choice : (k : Fin σ.length) → (V → K) → K)
    (y₀ : V → K) (m : ℕ) : V → K :=
  ((List.finRange σ.length).drop m).foldr
    (fun k y ↦ Function.update y σ[k] (choice k y)) y₀

/-- Definitional unfolding of `backSubstituteFrom`. -/
theorem backSubstituteFrom_def (σ : List V) (choice : (k : Fin σ.length) → (V → K) → K)
    (y₀ : V → K) (m : ℕ) :
    backSubstituteFrom σ choice y₀ m =
      ((List.finRange σ.length).drop m).foldr
        (fun k y ↦ Function.update y σ[k] (choice k y)) y₀ := by rfl

private lemma backSubstituteFrom_succ (σ : List V)
    (choice : (k : Fin σ.length) → (V → K) → K) (y₀ : V → K)
    {m : ℕ} (hm : m < σ.length) :
    backSubstituteFrom σ choice y₀ m =
      Function.update (backSubstituteFrom σ choice y₀ (m + 1)) σ[m]
        (choice ⟨m, hm⟩ (backSubstituteFrom σ choice y₀ (m + 1))) := by
  have hm' : m < (List.finRange σ.length).length := by simpa using hm
  have hdrop : (List.finRange σ.length).drop m =
      ⟨m, hm⟩ :: (List.finRange σ.length).drop (m + 1) := by
    simpa [List.getElem_finRange] using (List.drop_eq_getElem_cons hm')
  simp only [backSubstituteFrom, hdrop, List.foldr_cons]
  rfl

end BackSubstitutionHelper

section MultiStepProjection

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- Multi-step Fourier--Motzkin projection characterization: `y ∈ solutionSet (elimList S σ)` if and
only if `y` agrees outside `σ` with some `z ∈ solutionSet S`. -/
theorem mem_solutionSet_elimList_iff
    (S : List (LinearInequality V K)) (σ : List V) (y : V → K) :
    y ∈ solutionSet (elimList S σ) ↔ ∃ z ∈ solutionSet S, ∀ v ∉ σ, z v = y v := by
  induction σ generalizing S y with
  | nil =>
    simp only [elimList_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun hy ↦ ⟨y, hy, fun _ ↦ rfl⟩, fun ⟨z, hz, hzy⟩ ↦ (funext hzy : z = y) ▸ hz⟩
  | cons s σ ih =>
    rw [elimList_cons, ih (elimVar S s) y]
    constructor
    · rintro ⟨w, hw, hwy⟩
      obtain ⟨t, ht⟩ := (mem_solutionSet_elimVar_iff).mp hw
      refine ⟨Function.update w s t, ht, fun v hv ↦ ?_⟩
      rw [List.mem_cons, not_or] at hv
      rw [Function.update_of_ne hv.1, hwy v hv.2]
    · rintro ⟨z, hz, hzy⟩
      refine ⟨Function.update z s (y s), (mem_solutionSet_elimVar_iff).mpr ⟨z s, ?_⟩,
        fun v hv ↦ ?_⟩
      · have hupd : Function.update (Function.update z s (y s)) s (z s) = z := by
          ext v; by_cases hvs : v = s <;> simp [hvs]
        rwa [hupd]
      · by_cases hvs : v = s
        · subst hvs; simp
        · rw [Function.update_of_ne hvs]; exact hzy v (by simp [hvs, hv])

/-- Global coordinate-projection equality
$\pi_{\sigma}(P(\mathrm{elimList}(S, \sigma))) = \pi_{\sigma}(P(S))$. -/
theorem image_dropCoords_elimList
    (S : List (LinearInequality V K)) (σ : List V) :
    dropCoords σ.toFinset '' solutionSet (elimList S σ) =
      dropCoords σ.toFinset '' solutionSet S := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := (mem_solutionSet_elimList_iff S σ y).mp hy
    exact ⟨z, hz, by ext ⟨v, hv⟩; exact hzy v (by simpa using hv)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_solutionSet_elimList_iff S σ z).mpr ⟨z, hz, fun _ _ ↦ rfl⟩, rfl⟩

/-- Complete elimination feasibility theorem: when `σ` contains every variable of `V`, `S` is
feasible if and only if every remaining inequality in `elimList S σ` has nonnegative right-hand
side `0 ≤ q.bound`. -/
theorem nonempty_solutionSet_iff_forall_bound_nonneg
    {S : List (LinearInequality V K)} {σ : List V} (hσ : ∀ v : V, v ∈ σ) :
    (solutionSet S).Nonempty ↔ ∀ q ∈ elimList S σ, 0 ≤ q.bound := by
  constructor
  · rintro ⟨z, hz⟩ q hq
    have hz' : z ∈ solutionSet (elimList S σ) :=
      (mem_solutionSet_elimList_iff S σ z).mpr ⟨z, hz, fun _ _ ↦ rfl⟩
    have hholds := mem_solutionSet_iff.mp hz' q hq
    rwa [LinearInequality.holds_iff, Finset.sum_eq_zero fun v _ ↦ by
      rw [coeffs_eq_zero_of_mem_elimList (hσ v) hq, zero_mul]] at hholds
  · intro hb
    obtain ⟨z, hz, _⟩ := (mem_solutionSet_elimList_iff S σ 0).mp
      (mem_solutionSet_elimList_of_forall_bound_nonneg hσ hb 0)
    exact ⟨z, hz⟩

private lemma mem_solutionSet_iff_mem_elimList_and_forall_inStageInterval
    (S : List (LinearInequality V K)) (σ : List V) (y : V → K) :
    y ∈ solutionSet S ↔
      y ∈ solutionSet (elimList S σ) ∧ ∀ k : Fin σ.length, InStageInterval S σ k y := by
  induction σ generalizing S with
  | nil =>
    simp only [elimList_nil, List.length_nil]
    exact ⟨fun hy ↦ ⟨hy, fun k ↦ Fin.elim0 k⟩, fun h ↦ h.1⟩
  | cons s σ ih =>
    have hstep : y ∈ solutionSet S ↔
        y ∈ solutionSet (elimVar S s) ∧ InStageInterval S (s :: σ) ⟨0, by simp⟩ y := by
      have h := update_mem_solutionSet_iff (S := S) (s := s) (y := y) (t := y s)
      rw [Function.update_eq_self] at h
      simpa [InStageInterval] using h
    have ih' := ih (elimVar S s)
    have htail : (∀ k : Fin σ.length, InStageInterval (elimVar S s) σ k y) ↔
        ∀ k : Fin σ.length, InStageInterval S (s :: σ) k.succ y :=
      forall_congr' fun k ↦ by simp [InStageInterval]
    have hfin : (∀ k : Fin (s :: σ).length, InStageInterval S (s :: σ) k y) ↔
        InStageInterval S (s :: σ) ⟨0, by simp⟩ y ∧
          ∀ k : Fin σ.length, InStageInterval S (s :: σ) k.succ y :=
      Fin.forall_fin_succ
    rw [hstep, ih', htail, elimList_cons, hfin]
    tauto

/-- Back-substitution characterization: when `S` is feasible and `σ` covers `V`, a vector
`y : V → K` belongs to `solutionSet S` if and only if it lies in the stage-`k` interval
`InStageInterval S σ k y` for every stage `k : Fin σ.length`. -/
theorem mem_solutionSet_iff_forall_inStageInterval
    {S : List (LinearInequality V K)} {σ : List V}
    (hne : (solutionSet S).Nonempty) (hcover : ∀ v : V, v ∈ σ) (y : V → K) :
    y ∈ solutionSet S ↔ ∀ k : Fin σ.length, InStageInterval S σ k y := by
  have hy_elim := mem_solutionSet_elimList_of_forall_bound_nonneg hcover
    ((nonempty_solutionSet_iff_forall_bound_nonneg hcover).mp hne) y
  rw [mem_solutionSet_iff_mem_elimList_and_forall_inStageInterval S σ y]
  exact and_iff_right hy_elim

/-- Reverse-order constructive back-substitution theorem: when `S` is nonempty, `σ` is
duplicate-free and covers `V`, any stage-wise choice function `choice` selecting a point in the
stage-`k` interval `[max L_j, min U_i]` produces via reverse-order back-substitution a point
`y ∈ solutionSet S` satisfying `InStageInterval S σ k y` at every stage `k` (and every
`z ∈ solutionSet S` lies in every stage interval). -/
theorem exists_backSubstitution_of_nonempty
    {S : List (LinearInequality V K)} {σ : List V}
    (hne : (solutionSet S).Nonempty)
    (hnodup : σ.Nodup)
    (hcover : ∀ v : V, v ∈ σ)
    (choice : (k : Fin σ.length) → (V → K) → K)
    (hchoice : ∀ (k : Fin σ.length) (y : V → K),
      (∀ q₂ ∈ negRows (elimList S (σ.take k)) σ[k],
        ∀ q₁ ∈ posRows (elimList S (σ.take k)) σ[k],
          lowerBound q₂ σ[k] y ≤ upperBound q₁ σ[k] y) →
      (∀ q₂ ∈ negRows (elimList S (σ.take k)) σ[k],
        lowerBound q₂ σ[k] y ≤ choice k y) ∧
      (∀ q₁ ∈ posRows (elimList S (σ.take k)) σ[k],
        choice k y ≤ upperBound q₁ σ[k] y)) :
    (∃ y : V → K, y ∈ solutionSet S ∧
      (∀ k : Fin σ.length, InStageInterval S σ k y) ∧
      (∀ k : Fin σ.length,
        y σ[k] = choice k (backSubstituteFrom σ choice 0 (k.1 + 1)))) ∧
    (∀ z ∈ solutionSet S, ∀ k : Fin σ.length, InStageInterval S σ k z) := by
  have hb := (nonempty_solutionSet_iff_forall_bound_nonneg hcover).mp hne
  have hstage : ∀ m : ℕ, m ≤ σ.length →
      backSubstituteFrom σ choice 0 m ∈ solutionSet (elimList S (σ.take m)) := by
    intro m hm
    obtain ⟨r, hr⟩ : ∃ r : ℕ, m = σ.length - r := ⟨σ.length - m, by omega⟩
    subst hr; clear hm
    induction r with
    | zero =>
      simp only [Nat.sub_zero, List.take_length]
      rw [backSubstituteFrom_def, List.drop_of_length_le (by simp), List.foldr_nil]
      exact mem_solutionSet_elimList_of_forall_bound_nonneg hcover hb 0
    | succ r ih =>
      by_cases hr_le : r + 1 ≤ σ.length
      · set m := σ.length - (r + 1)
        have hm_lt : m < σ.length := by omega
        have ihm : backSubstituteFrom σ choice 0 (m + 1) ∈
            solutionSet (elimList S (σ.take (m + 1))) :=
          (show m + 1 = σ.length - r by omega) ▸ ih
        have helim : elimList S (σ.take (m + 1)) =
            elimVar (elimList S (σ.take m)) σ[m] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
            elimList_append, elimList_cons, elimList_nil]
        rw [helim] at ihm
        have hpairs : ∀ q₂ ∈ negRows (elimList S (σ.take m)) σ[m],
            ∀ q₁ ∈ posRows (elimList S (σ.take m)) σ[m],
              lowerBound q₂ σ[m] (backSubstituteFrom σ choice 0 (m + 1)) ≤
                upperBound q₁ σ[m] (backSubstituteFrom σ choice 0 (m + 1)) := by
          intro q₂ hq₂ q₁ hq₁
          exact (combinePair_holds_iff q₁ q₂ σ[m] _).mp (mem_solutionSet_iff.mp ihm _
            (mem_elimVar_iff.mpr (Or.inr ⟨q₁, hq₁, q₂, hq₂, rfl⟩)))
        obtain ⟨hlow, hup⟩ := hchoice ⟨m, hm_lt⟩ _ hpairs
        rw [backSubstituteFrom_succ σ choice 0 hm_lt]
        exact update_mem_solutionSet_iff.mpr ⟨ihm, hlow, hup⟩
      · simpa [(show σ.length - (r + 1) = σ.length - r by omega)] using ih
  have hy_sol : backSubstituteFrom σ choice 0 0 ∈ solutionSet S := by
    simpa [elimList_nil] using hstage 0 (Nat.zero_le _)
  refine ⟨⟨backSubstituteFrom σ choice 0 0, hy_sol,
    (mem_solutionSet_iff_forall_inStageInterval hne hcover _).mp hy_sol, fun k ↦ ?_⟩,
    fun z hz ↦ (mem_solutionSet_iff_forall_inStageInterval hne hcover z).mp hz⟩
  have hk_lt : k.1 < σ.length := k.2
  have hconst : ∀ m : ℕ, m ≤ k.1 →
      backSubstituteFrom σ choice 0 0 σ[k.1] = backSubstituteFrom σ choice 0 m σ[k.1] := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < k.1 := by omega
      rw [ih (Nat.le_of_lt hm_lt), backSubstituteFrom_succ σ choice 0 (lt_trans hm_lt hk_lt),
        Function.update_of_ne (hnodup.getElem_inj_iff.ne.mpr (by omega))]
  exact (hconst k.1 le_rfl).trans
    (by rw [backSubstituteFrom_succ σ choice 0 hk_lt, Function.update_self])

end MultiStepProjection

/-! ### 5. Worst-Case Doubly Exponential Growth Bounds -/

section GrowthBounds

variable {V K : Type*} [DecidableEq V] [Field K] [LinearOrder K]

/-- Single-step worst-case size bound:
$|\mathrm{elim}(S, s)| \le \max(|S|, \lfloor |S|^2 / 4 \rfloor)$. -/
theorem length_elimVar_le (S : List (LinearInequality V K)) (s : V) :
    (elimVar S s).length ≤ max S.length (S.length ^ 2 / 4) := by
  rw [elimVar_length]
  have hpart : (posRows S s).length + (negRows S s).length + (zeroRows S s).length = S.length :=
    length_posRows_add_negRows_add_zeroRows S s
  set u := (posRows S s).length
  set v := (negRows S s).length
  set w := (zeroRows S s).length
  by_cases huv : u = 0 ∨ v = 0
  · rcases huv with hu0 | hv0
    · rw [hu0, zero_mul, zero_add]; exact le_trans (by omega) (le_max_left _ _)
    · rw [hv0, mul_zero, zero_add]; exact le_trans (by omega) (le_max_left _ _)
  · push Not at huv
    have hu : 1 ≤ u := Nat.pos_of_ne_zero huv.1
    have hv : 1 ≤ v := Nat.pos_of_ne_zero huv.2
    have hsq : 4 * (u * v + w) ≤ S.length ^ 2 := by
      zify [hu, hv, ← hpart]
      have h1 : (0 : ℤ) ≤ ((u : ℤ) - (v : ℤ)) ^ 2 := sq_nonneg _
      have h2 : (0 : ℤ) ≤ (w : ℤ) * (2 * ((u : ℤ) + (v : ℤ)) + (w : ℤ) - 4) := by nlinarith
      nlinarith [h1, h2]
    exact le_trans ((Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by linarith))
      (le_max_right _ _)

private lemma length_elimList_le_four_of_le_four
    (S : List (LinearInequality V K)) (σ : List V) (hS : S.length ≤ 4) :
    (elimList S σ).length ≤ 4 := by
  induction σ generalizing S with
  | nil => simpa using hS
  | cons s σ ih =>
    rw [elimList_cons]
    refine ih _ ?_
    have h1 := length_elimVar_le S s
    have h2 : S.length ^ 2 ≤ 16 := by nlinarith
    have h3 : S.length ^ 2 / 4 ≤ 4 :=
      (Nat.div_le_iff_le_mul (by norm_num : 0 < 4)).mpr (by omega)
    omega

/-- Multi-step worst-case integer growth bound: when $|S| \ge 4$, after eliminating `σ` we have
$|\mathrm{elimList}(S, \sigma)| \cdot 4^{2^{|\sigma|} - 1} \le |S|^{2^{|\sigma|}}$. -/
theorem length_elimList_mul_pow_le
    (S : List (LinearInequality V K)) (σ : List V) (hS : 4 ≤ S.length) :
    (elimList S σ).length * 4 ^ (2 ^ σ.length - 1) ≤ S.length ^ (2 ^ σ.length) := by
  induction σ generalizing S with
  | nil => simp
  | cons s σ ih =>
    rw [elimList_cons, List.length_cons]
    set S₁ := elimVar S s
    have hstep : 4 * S₁.length ≤ S.length ^ 2 := by
      have h1 := length_elimVar_le S s
      have h2 : S.length ≤ S.length ^ 2 / 4 :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by nlinarith)
      have h3 : S₁.length ≤ S.length ^ 2 / 4 := by simpa [max_eq_right h2] using h1
      have h4 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mp h3
      linarith
    have hpow_pos : 1 ≤ 2 ^ σ.length := Nat.one_le_two_pow
    have hexp : 2 ^ (σ.length + 1) - 1 = (2 ^ σ.length - 1) + 2 ^ σ.length := by
      rw [pow_succ]; omega
    by_cases hS₁ : 4 ≤ S₁.length
    · have ih' := ih S₁ hS₁
      calc (elimList S₁ σ).length * 4 ^ (2 ^ (σ.length + 1) - 1)
          = ((elimList S₁ σ).length * 4 ^ (2 ^ σ.length - 1)) * 4 ^ (2 ^ σ.length) := by
              rw [hexp, pow_add, mul_assoc]
        _ ≤ S₁.length ^ (2 ^ σ.length) * 4 ^ (2 ^ σ.length) := Nat.mul_le_mul_right _ ih'
        _ = (4 * S₁.length) ^ (2 ^ σ.length) := by rw [mul_comm (S₁.length ^ _), ← mul_pow]
        _ ≤ (S.length ^ 2) ^ (2 ^ σ.length) := Nat.pow_le_pow_left hstep _
        _ = S.length ^ (2 ^ (σ.length + 1)) := by rw [← pow_mul, pow_succ, mul_comm 2]
    · have hlen4 : (elimList S₁ σ).length ≤ 4 :=
        length_elimList_le_four_of_le_four S₁ σ (by omega)
      calc (elimList S₁ σ).length * 4 ^ (2 ^ (σ.length + 1) - 1)
          ≤ 4 * 4 ^ (2 ^ (σ.length + 1) - 1) := Nat.mul_le_mul_right _ hlen4
        _ = 4 ^ (2 ^ (σ.length + 1)) := by rw [← pow_succ']; congr 1; rw [pow_succ]; omega
        _ ≤ S.length ^ (2 ^ (σ.length + 1)) := Nat.pow_le_pow_left hS _

/-- Multi-step worst-case field growth bound: when $|S| \ge 4$,
$|\mathrm{elimList}(S, \sigma)| \le 4 (|S| / 4)^{2^{|\sigma|}}$ in `K`. -/
theorem length_elimList_le_field [IsStrictOrderedRing K]
    (S : List (LinearInequality V K)) (σ : List V) (hS : 4 ≤ S.length) :
    ((elimList S σ).length : K) ≤ 4 * ((S.length : K) / 4) ^ (2 ^ σ.length) := by
  have hnat : ((elimList S σ).length : K) * (4 : K) ^ (2 ^ σ.length - 1) ≤
      (S.length : K) ^ (2 ^ σ.length) := by exact_mod_cast length_elimList_mul_pow_le S σ hS
  have hpos : (0 : K) < (4 : K) ^ (2 ^ σ.length - 1) := pow_pos (by norm_num) _
  have hpow_pos : 1 ≤ 2 ^ σ.length := Nat.one_le_two_pow
  have hexp : (4 : K) ^ (2 ^ σ.length) = (4 : K) ^ (2 ^ σ.length - 1) * 4 := by
    conv_lhs => rw [show 2 ^ σ.length = (2 ^ σ.length - 1) + 1 by omega]
    rw [pow_add, pow_one]
  have hrhs : (4 : K) * ((S.length : K) / 4) ^ (2 ^ σ.length) =
      (S.length : K) ^ (2 ^ σ.length) / (4 : K) ^ (2 ^ σ.length - 1) := by
    rw [div_pow, hexp]; field_simp
  rw [hrhs, le_div_iff₀ hpos]; exact hnat

end GrowthBounds

/-! ### 6. Concrete Positive and Negative Non-Vacuity Witnesses on `Fin 2 → ℚ` -/

section NonVacuityWitnesses

/-- Concrete positive and negative non-vacuity witnesses on `Fin 2 → ℚ`:
1. A non-degenerate triangle system `S₁` in `ℚ²` (`x₀ ≤ 1`, `x₁ ≤ 1`, `-x₀ - x₁ ≤ 0`) that is
   feasible, irredundant, and yields nonnegative bounds after eliminating `[0, 1]`.
2. An infeasible system `S₂` in `ℚ²` (`x₀ + x₁ ≤ 1`, `x₀ - x₁ ≤ 1`, `-x₀ ≤ -2`) with empty
   solution set and a strictly negative eliminated bound.
3. A redundant system `S₃` in `ℚ²` (`x₀ ≤ 1`, `x₀ ≤ 2`) failing `Irredundant`. -/
private theorem exists_nontrivial_fin2_rat_witnesses :
    (∃ S₁ : List (LinearInequality (Fin 2) ℚ),
      (solutionSet S₁).Nonempty ∧ Irredundant S₁ ∧
        ∀ q ∈ elimList S₁ [0, 1], 0 ≤ q.bound) ∧
    (∃ S₂ : List (LinearInequality (Fin 2) ℚ),
      solutionSet S₂ = ∅ ∧ ∃ q ∈ elimList S₂ [0, 1], q.bound < 0) ∧
    (∃ S₃ : List (LinearInequality (Fin 2) ℚ),
      (solutionSet S₃).Nonempty ∧ ¬ Irredundant S₃) := by
  let q₁ : LinearInequality (Fin 2) ℚ := ⟨![1, 0], 1⟩
  let q₂ : LinearInequality (Fin 2) ℚ := ⟨![0, 1], 1⟩
  let q₃ : LinearInequality (Fin 2) ℚ := ⟨![-1, -1], 0⟩
  let S₁ : List (LinearInequality (Fin 2) ℚ) := [q₁, q₂, q₃]
  let S₂ : List (LinearInequality (Fin 2) ℚ) := [⟨![1, 1], 1⟩, ⟨![1, -1], 1⟩, ⟨![-1, 0], -2⟩]
  let S₃ : List (LinearInequality (Fin 2) ℚ) := [⟨![1, 0], 1⟩, ⟨![1, 0], 2⟩]
  have hS₁_0 : (![0, 0] : Fin 2 → ℚ) ∈ solutionSet S₁ := fun q hq ↦ by
    simp only [S₁, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp [LinearInequality.Holds, Fin.sum_univ_two, q₁, q₂, q₃]
  have hcov : ∀ v : Fin 2, v ∈ ([0, 1] : List (Fin 2)) := fun v ↦ by fin_cases v <;> simp
  refine ⟨⟨S₁, ⟨![0, 0], hS₁_0⟩, ?_, ?_⟩, ⟨S₂, ?_, ?_⟩, ⟨S₃, ?_, ?_⟩⟩
  · intro i
    have hirr : ∀ (j : Fin 3) (y : Fin 2 → ℚ),
        y ∈ solutionSet (S₁.eraseIdx j) → ¬ S₁[j].Holds y → ¬ ImpliedBy S₁[j] (S₁.eraseIdx j) :=
      fun j y hy hnot himp ↦ hnot (himp y hy)
    have hmem2 : ∀ (a b : LinearInequality (Fin 2) ℚ) (y : Fin 2 → ℚ),
        a.Holds y → b.Holds y → y ∈ solutionSet [a, b] := fun a b y ha hb q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha
      · exact (List.mem_singleton.mp hq) ▸ hb
    fin_cases i
    · refine hirr 0 ![2, -1] (hmem2 q₂ q₃ ![2, -1]
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₂])
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₃]))
        (by simp [S₁, LinearInequality.Holds, Fin.sum_univ_two, q₁])
    · refine hirr 1 ![-1, 2] (hmem2 q₁ q₃ ![-1, 2]
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₁])
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₃]))
        (by simp [S₁, LinearInequality.Holds, Fin.sum_univ_two, q₂])
    · refine hirr 2 ![-1, -1] (hmem2 q₁ q₂ ![-1, -1]
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₁])
          (by simp [LinearInequality.Holds, Fin.sum_univ_two, q₂])) ?_
      change ¬ q₃.Holds ![-1, -1]
      simp only [q₃, LinearInequality.holds_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  · exact (nonempty_solutionSet_iff_forall_bound_nonneg hcov).mp ⟨![0, 0], hS₁_0⟩
  · ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
    rw [mem_solutionSet_iff] at hy
    have h1 := hy ⟨![1, 1], 1⟩ (by simp [S₂])
    have h2 := hy ⟨![1, -1], 1⟩ (by simp [S₂])
    have h3 := hy ⟨![-1, 0], -2⟩ (by simp [S₂])
    simp only [LinearInequality.holds_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2 h3
    linarith
  · have hpos0 : (⟨![1, 1], 1⟩ : LinearInequality (Fin 2) ℚ) ∈ posRows S₂ 0 := by simp [S₂]
    have hpos0' : (⟨![1, -1], 1⟩ : LinearInequality (Fin 2) ℚ) ∈ posRows S₂ 0 := by simp [S₂]
    have hneg0 : (⟨![-1, 0], -2⟩ : LinearInequality (Fin 2) ℚ) ∈ negRows S₂ 0 := by simp [S₂]
    set r₁ := combinePair (⟨![1, 1], 1⟩ : LinearInequality (Fin 2) ℚ) ⟨![-1, 0], -2⟩ 0
    set r₂ := combinePair (⟨![1, -1], 1⟩ : LinearInequality (Fin 2) ℚ) ⟨![-1, 0], -2⟩ 0
    have hr₁ : r₁ ∈ posRows (elimVar S₂ 0) 1 := mem_posRows_iff.mpr
      ⟨mem_elimVar_iff.mpr (Or.inr ⟨_, hpos0, _, hneg0, rfl⟩), by simp [r₁, combinePair]⟩
    have hr₂ : r₂ ∈ negRows (elimVar S₂ 0) 1 := mem_negRows_iff.mpr
      ⟨mem_elimVar_iff.mpr (Or.inr ⟨_, hpos0', _, hneg0, rfl⟩), by simp [r₂, combinePair]⟩
    refine ⟨combinePair r₁ r₂ 1, mem_elimVar_iff.mpr (Or.inr ⟨r₁, hr₁, r₂, hr₂, rfl⟩), ?_⟩
    simp only [r₁, r₂, combinePair]; norm_num
  · refine ⟨![0, 0], fun q hq ↦ ?_⟩
    simp only [S₃, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [LinearInequality.Holds, Fin.sum_univ_two]
  · intro hirr; apply hirr ⟨1, by simp [S₃]⟩; intro y hy
    rw [mem_solutionSet_iff] at hy
    have h0 := hy ⟨![1, 0], 1⟩ (by simp [S₃])
    change (⟨![1, 0], 2⟩ : LinearInequality (Fin 2) ℚ).Holds y
    simp only [LinearInequality.holds_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 ⊢
    linarith

end NonVacuityWitnesses

end PaperLib.Optimization.FourierMotzkin
