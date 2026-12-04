module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.EscapeRate.GibbsTransfer
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MultipleCorrelation
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Gibbs Cylinder Bounds, Transfer-Operator Decorrelation, and Strong Mixing

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential
`ψ` on a finite-alphabet topological Markov shift `OneSidedMarkovSpace T`, this module establishes
the multi-step path expansion of `sftTransferOp`, Bowen's uniform two-sided Gibbs cylinder bounds,
full topological support (`Measure.IsOpenPosMeasure`), exponential correlation decay for one-sided
Hölder observables against bounded measurable observables, strong mixing
(`MeasureTheory.IsStronglyMixing`), and ergodicity (`Ergodic`) for both the one-sided Gibbs measure
`ν` and its two-sided natural extension `νHat`.

## Main declarations
- Admissible finite words & prefix extraction:
  `Dynamics.IsAdmissibleWord`, `Dynamics.isAdmissibleWord_def`, `Dynamics.isAdmissibleWord_iff`,
  `Dynamics.oneSidedPrefixWord`, `Dynamics.oneSidedPrefixWord_def`,
  `Dynamics.oneSidedPrefixWord_apply`, `Dynamics.mem_oneSidedCylinder_oneSidedPrefixWord`,
  `Dynamics.mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq`,
  `Dynamics.isAdmissibleWord_oneSidedPrefixWord`,
  `Dynamics.oneSidedWordBranch`, `Dynamics.oneSidedWordBranch_def`,
  `Dynamics.shift_iterate_oneSidedWordBranch`, `Dynamics.oneSidedPrefixWord_oneSidedWordBranch`.
- Multi-step transfer-operator path expansion & cylinder measures:
  `Dynamics.sftTransferOp_iterate_eq_sum_word`,
  `Dynamics.IsRuelleGibbsEquilibrium.integral_sftTransferOp_iterate_m`,
  `Dynamics.IsRuelleGibbsEquilibrium.gibbs_cylinder_bounds`,
  `Dynamics.IsRuelleGibbsEquilibrium.measure_oneSidedCylinder_pos_iff`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOpenPosMeasure_nu`,
  `Dynamics.IsRuelleGibbsEquilibrium.isOpenPosMeasure_nuHat`.
- Spectral gap, exponential correlation decay, strong mixing, and ergodicity:
  `Dynamics.IsRuelleGibbsEquilibrium.exists_abs_normalizedTransferOp_sub_integral_le`,
  `Dynamics.IsRuelleGibbsEquilibrium.abs_cov_oneSidedHolder_le`,
  `Dynamics.IsRuelleGibbsEquilibrium.isStronglyMixing_nu`,
  `Dynamics.IsRuelleGibbsEquilibrium.ergodic_nu`,
  `Dynamics.IsRuelleGibbsEquilibrium.isStronglyMixing_nuHat`,
  `Dynamics.IsRuelleGibbsEquilibrium.ergodic_nuHat`,
  `Dynamics.isOpenPosMeasure_bernoulliOneSidedFinTwo`,
  `Dynamics.isStronglyMixing_bernoulliOneSidedFinTwo`,
  `Dynamics.exists_nontrivial_swapRel_ergodic_not_isStronglyMixing`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Dynamics

private lemma integrable_of_abs_le_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable B (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hB x))

/-! ### 1. Admissible Finite Words, Prefix Extraction, and Multi-Step Word Branches -/

section AdmissibleWords

variable {ι : Type*}

/-- Finite `T`-admissibility of a word `w : Fin n → ι`: every adjacent pair `(k, k + 1)` with
`k + 1 < n` satisfies `T (w k) (w (k + 1))`. Empty and length-`1` words are vacuously admissible. -/
def IsAdmissibleWord (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) : Prop :=
  ∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, Nat.lt_of_succ_lt hk⟩) (w ⟨k + 1, hk⟩)

/-- Definitional unfolding of `Dynamics.IsAdmissibleWord`. -/
lemma isAdmissibleWord_def (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) :
    IsAdmissibleWord T w =
      ∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, Nat.lt_of_succ_lt hk⟩) (w ⟨k + 1, hk⟩) := rfl

/-- Logical characterization of `Dynamics.IsAdmissibleWord`. -/
@[simp, grind =]
lemma isAdmissibleWord_iff {T : ι → ι → Prop} {n : ℕ} {w : Fin n → ι} :
    IsAdmissibleWord T w ↔
      ∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, Nat.lt_of_succ_lt hk⟩) (w ⟨k + 1, hk⟩) := Iff.rfl

/-- Every length-`0` word is `T`-admissible. -/
lemma isAdmissibleWord_zero (T : ι → ι → Prop) (w : Fin 0 → ι) : IsAdmissibleWord T w :=
  fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Every length-`1` word is `T`-admissible. -/
lemma isAdmissibleWord_one (T : ι → ι → Prop) (w : Fin 1 → ι) : IsAdmissibleWord T w :=
  fun _ hk ↦ absurd hk (by omega)

/-- Equivalence between `IsAdmissibleWord T w` on `Fin (n + 1)` and `IsMarkovWord T w`. -/
theorem isAdmissibleWord_succ_iff_isMarkovWord {T : ι → ι → Prop} {n : ℕ}
    {w : Fin (n + 1) → ι} : IsAdmissibleWord T w ↔ IsMarkovWord T w := by
  rw [isAdmissibleWord_iff, isMarkovWord_iff]
  exact ⟨fun h j ↦ h j.1 (Nat.add_lt_add_right j.2 1),
    fun h k hk ↦ h ⟨k, Nat.lt_of_add_lt_add_right hk⟩⟩

/-- Prefix word of length `n` extracted from `x : OneSidedMarkovSpace T`. -/
def oneSidedPrefixWord {T : ι → ι → Prop} (n : ℕ) (x : OneSidedMarkovSpace T) : Fin n → ι :=
  fun j ↦ x.1 j.1

/-- Definitional unfolding of `Dynamics.oneSidedPrefixWord`. -/
lemma oneSidedPrefixWord_def {T : ι → ι → Prop} (n : ℕ) (x : OneSidedMarkovSpace T) :
    oneSidedPrefixWord n x = fun j : Fin n ↦ x.1 j.1 := rfl

/-- Coordinate evaluation of `Dynamics.oneSidedPrefixWord`. -/
@[simp, grind =]
lemma oneSidedPrefixWord_apply {T : ι → ι → Prop} (n : ℕ) (x : OneSidedMarkovSpace T) (j : Fin n) :
    oneSidedPrefixWord n x j = x.1 j.1 := rfl

/-- Every point `x` belongs to the cylinder of its length-`n` prefix
`oneSidedPrefixWord n x`. -/
theorem mem_oneSidedCylinder_oneSidedPrefixWord {T : ι → ι → Prop} (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    x ∈ oneSidedCylinder T (oneSidedPrefixWord n x) := fun _ ↦ rfl

/-- Membership in `oneSidedCylinder T w` is equivalent to `oneSidedPrefixWord n x = w`. -/
theorem mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq {T : ι → ι → Prop} {n : ℕ}
    {w : Fin n → ι} {x : OneSidedMarkovSpace T} :
    x ∈ oneSidedCylinder T w ↔ oneSidedPrefixWord n x = w :=
  ⟨fun hx ↦ funext hx, fun hw j ↦ congrFun hw j⟩

/-- Every prefix of `x : OneSidedMarkovSpace T` is `T`-admissible. -/
theorem isAdmissibleWord_oneSidedPrefixWord {T : ι → ι → Prop} (n : ℕ) (x : OneSidedMarkovSpace T) :
    IsAdmissibleWord T (oneSidedPrefixWord n x) :=
  fun k _ ↦ x.2 k

/-- Any nonempty one-sided cylinder has a `T`-admissible defining word. -/
theorem isAdmissibleWord_of_nonempty_oneSidedCylinder {T : ι → ι → Prop} {n : ℕ}
    {w : Fin n → ι} (hne : (oneSidedCylinder T w).Nonempty) : IsAdmissibleWord T w := by
  obtain ⟨x, hx⟩ := hne
  exact mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx ▸
    isAdmissibleWord_oneSidedPrefixWord n x

/-- Over an irreducible transition relation, `oneSidedCylinder T w` is nonempty if and only if
`IsAdmissibleWord T w`. -/
theorem nonempty_oneSidedCylinder_iff_isAdmissibleWord [Finite ι] [Nonempty ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {n : ℕ} {w : Fin n → ι} :
    (oneSidedCylinder T w).Nonempty ↔ IsAdmissibleWord T w := by
  refine ⟨isAdmissibleWord_of_nonempty_oneSidedCylinder, fun hw ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨x₀, _⟩ := exists_oneSided_val_zero hirr (Classical.arbitrary ι)
    exact ⟨x₀, fun j ↦ j.elim0⟩
  | succ m =>
    let _ : TopologicalSpace ι := ⊥
    obtain ⟨_, ω, _, _, hω⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible hirr 0
      (isAdmissibleWord_succ_iff_isMarkovWord.mp hw)
    exact ⟨twoSidedToOneSided T ω, fun j ↦ by simpa using hω j⟩

/-- Multi-step inverse branch prepending `w : Fin n → ι` to `x : OneSidedMarkovSpace T`
whenever `Fin.snoc w (x.1 0)` is `T`-admissible. -/
def oneSidedWordBranch {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι) (x : OneSidedMarkovSpace T)
    (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))) : OneSidedMarkovSpace T :=
  ⟨fun m ↦ if hm : m < n then w ⟨m, hm⟩ else x.1 (m - n), fun m ↦ by
    dsimp only
    by_cases hm1 : m + 1 < n
    · have hm0 : m < n := Nat.lt_of_succ_lt hm1
      rw [dite_eq_left hm0, dite_eq_left hm1]
      have h0 : @Fin.snoc n (fun _ ↦ ι) w (x.1 0) ⟨m, Nat.lt_succ_of_lt hm0⟩ = w ⟨m, hm0⟩ :=
        @Fin.snoc_castSucc n (fun _ ↦ ι) (x.1 0) w ⟨m, hm0⟩
      have h1 : @Fin.snoc n (fun _ ↦ ι) w (x.1 0) ⟨m + 1, Nat.lt_succ_of_lt hm1⟩ = w ⟨m + 1, hm1⟩ :=
        @Fin.snoc_castSucc n (fun _ ↦ ι) (x.1 0) w ⟨m + 1, hm1⟩
      rw [← h0, ← h1]
      exact hw m (Nat.lt_succ_of_lt hm1)
    · by_cases hm0 : m < n
      · have hmn : m + 1 = n := by omega
        rw [dite_eq_left hm0, dite_eq_right hm1, show m + 1 - n = 0 by omega]
        have h0 : @Fin.snoc n (fun _ ↦ ι) w (x.1 0) ⟨m, Nat.lt_succ_of_lt hm0⟩ = w ⟨m, hm0⟩ :=
          @Fin.snoc_castSucc n (fun _ ↦ ι) (x.1 0) w ⟨m, hm0⟩
        have h1 : @Fin.snoc n (fun _ ↦ ι) w (x.1 0) ⟨m + 1, by omega⟩ = x.1 0 := by
          rw [show (⟨m + 1, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hmn,
            @Fin.snoc_last n (fun _ ↦ ι)]
        have hstep := hw m (by omega)
        rwa [h0, h1] at hstep
      · rw [dite_eq_right hm0, dite_eq_right hm1, show m + 1 - n = m - n + 1 by omega]
        exact x.2 (m - n)⟩

/-- Definitional unfolding of `Dynamics.oneSidedWordBranch` on coordinates. -/
lemma oneSidedWordBranch_def {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0)))
    (m : ℕ) :
    (oneSidedWordBranch w x hw).1 m = if hm : m < n then w ⟨m, hm⟩ else x.1 (m - n) := rfl

@[simp]
lemma oneSidedWordBranch_val_lt {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0)))
    {m : ℕ} (hm : m < n) : (oneSidedWordBranch w x hw).1 m = w ⟨m, hm⟩ :=
  dite_eq_left hm

@[simp]
lemma oneSidedWordBranch_val_add {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0)))
    (k : ℕ) : (oneSidedWordBranch w x hw).1 (n + k) = x.1 k := by
  rw [oneSidedWordBranch_def, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Applying `(oneSidedMarkovShift T)^[n]` to `oneSidedWordBranch w x hw` recovers `x`. -/
@[simp]
theorem shift_iterate_oneSidedWordBranch {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))) :
    (oneSidedMarkovShift T)^[n] (oneSidedWordBranch w x hw) = x :=
  Subtype.ext <| funext fun k ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply, add_comm k n, oneSidedWordBranch_val_add]

/-- The length-`n` prefix of `oneSidedWordBranch w x hw` is `w`. -/
@[simp]
theorem oneSidedPrefixWord_oneSidedWordBranch {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))) :
    oneSidedPrefixWord n (oneSidedWordBranch w x hw) = w :=
  funext fun j ↦ oneSidedWordBranch_val_lt w x hw j.2

/-- `oneSidedWordBranch w x hw` belongs to `oneSidedCylinder T w`. -/
theorem mem_oneSidedCylinder_oneSidedWordBranch {T : ι → ι → Prop} {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) (hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))) :
    oneSidedWordBranch w x hw ∈ oneSidedCylinder T w :=
  mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mpr (oneSidedPrefixWord_oneSidedWordBranch w x hw)

/-- Reconstructing any `y : OneSidedMarkovSpace T` from its length-`n` prefix and shifted tail. -/
theorem isAdmissibleWord_snoc_oneSidedPrefixWord_shift {T : ι → ι → Prop} (n : ℕ)
    (y : OneSidedMarkovSpace T) :
    IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) (oneSidedPrefixWord n y)
      (((oneSidedMarkovShift T)^[n] y).1 0)) := by
  intro k hk
  have hval : ∀ i : Fin (n + 1),
      @Fin.snoc n (fun _ ↦ ι) (oneSidedPrefixWord n y) (((oneSidedMarkovShift T)^[n] y).1 0) i =
        y.1 i.1 := fun i ↦ by
    by_cases hi : i.1 < n
    · exact @Fin.snoc_castSucc n (fun _ ↦ ι) _ (oneSidedPrefixWord n y) ⟨i.1, hi⟩
    · have hin : i = Fin.last n := Fin.ext (by dsimp; omega)
      subst hin
      simp only [@Fin.snoc_last n (fun _ ↦ ι), oneSidedMarkovShift_iterate_val_apply, zero_add,
        Fin.val_last]
  rw [hval, hval]
  exact y.2 k

/-- Reconstructing a point by grafting its length-`n` prefix onto its `n`-step shift gives the
original point. -/
@[simp]
theorem oneSidedWordBranch_oneSidedPrefixWord_shift {T : ι → ι → Prop} (n : ℕ)
    (y : OneSidedMarkovSpace T) :
    oneSidedWordBranch (oneSidedPrefixWord n y) ((oneSidedMarkovShift T)^[n] y)
      (isAdmissibleWord_snoc_oneSidedPrefixWord_shift n y) = y :=
  Subtype.ext <| funext fun m ↦ by
    rw [oneSidedWordBranch_def]
    by_cases hm : m < n
    · rw [dite_eq_left hm, oneSidedPrefixWord_apply]
    · rw [dite_eq_right hm, oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel (by omega)]

end AdmissibleWords

/-! ### 2. Multi-Step Path Expansion of `sftTransferOp` and Gibbs Cylinder Bounds -/

section MultiStepTransferAndCylinders

private lemma snoc_cons_eq_cons_snoc {ι : Type*} {n : ℕ} (a : ι) (u : Fin n → ι) (b : ι) :
    @Fin.snoc (n + 1) (fun _ ↦ ι) (@Fin.cons n (fun _ ↦ ι) a u) b =
      @Fin.cons (n + 1) (fun _ ↦ ι) a (@Fin.snoc n (fun _ ↦ ι) u b) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0, @Fin.snoc_castSucc (n + 1) (fun _ ↦ ι), @Fin.cons_zero n (fun _ ↦ ι)]
    rfl
  · rw [@Fin.cons_succ (n + 1) (fun _ ↦ ι)]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      rw [hl, @Fin.snoc_last (n + 1) (fun _ ↦ ι), @Fin.snoc_last n (fun _ ↦ ι)]
    · have hc : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hc, @Fin.snoc_castSucc (n + 1) (fun _ ↦ ι), @Fin.cons_succ n (fun _ ↦ ι),
        @Fin.snoc_castSucc n (fun _ ↦ ι)]

private lemma isAdmissibleWord_snoc_cons_iff {ι : Type*} {T : ι → ι → Prop} {n : ℕ}
    (a : ι) (u : Fin n → ι) (b : ι) :
    IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι) (@Fin.cons n (fun _ ↦ ι) a u) b) ↔
      T a (@Fin.snoc n (fun _ ↦ ι) u b 0) ∧
        IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) u b) := by
  rw [snoc_cons_eq_cons_snoc, isAdmissibleWord_iff, isAdmissibleWord_iff]
  constructor
  · intro h
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simpa using h 0 (by omega)
    · have hk' := h (k + 1) (by omega)
      simpa only [show (⟨k + 1, Nat.lt_of_succ_lt (by omega)⟩ : Fin (n + 2)) =
          (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (n + 1)).succ from rfl,
        show (⟨k + 1 + 1, by omega⟩ : Fin (n + 2)) = (⟨k + 1, hk⟩ : Fin (n + 1)).succ from rfl,
        @Fin.cons_succ (n + 1) (fun _ ↦ ι)] using hk'
  · rintro ⟨h0, hu⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ m =>
      have hm : m + 1 < n + 1 := by omega
      simpa only [show (⟨m + 1, Nat.lt_of_succ_lt hk⟩ : Fin (n + 2)) =
          (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (n + 1)).succ from rfl,
        show (⟨m + 1 + 1, hk⟩ : Fin (n + 2)) = (⟨m + 1, hm⟩ : Fin (n + 1)).succ from rfl,
        @Fin.cons_succ (n + 1) (fun _ ↦ ι)] using hu m hm

private lemma oneSidedWordBranch_cons {ι : Type*} {T : ι → ι → Prop} {n : ℕ}
    (a : ι) (u : Fin n → ι) (x : OneSidedMarkovSpace T)
    (hw : IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
      (@Fin.cons n (fun _ ↦ ι) a u) (x.1 0))) :
    oneSidedWordBranch (@Fin.cons n (fun _ ↦ ι) a u) x hw =
      oneSidedMarkovCons a
        (oneSidedWordBranch u x ((isAdmissibleWord_snoc_cons_iff a u (x.1 0)).mp hw).2)
        (by
          have h0 := ((isAdmissibleWord_snoc_cons_iff a u (x.1 0)).mp hw).1
          have hy0 : (oneSidedWordBranch u x
              ((isAdmissibleWord_snoc_cons_iff a u (x.1 0)).mp hw).2).1 0 =
              @Fin.snoc n (fun _ ↦ ι) u (x.1 0) 0 := by
            cases n with
            | zero => simp [oneSidedWordBranch_def, Fin.snoc_zero]
            | succ m =>
              rw [oneSidedWordBranch_val_lt _ _ _ (Nat.zero_lt_succ m)]
              exact (@Fin.snoc_castSucc (m + 1) (fun _ ↦ ι) (x.1 0) u 0).symm
          rwa [hy0]) := by
  ext m
  cases m with
  | zero =>
    rw [oneSidedWordBranch_val_lt _ _ _ (Nat.zero_lt_succ n), oneSidedMarkovCons_val_zero]
    rfl
  | succ k =>
    rw [oneSidedMarkovCons_val_succ]
    by_cases hk : k < n
    · rw [oneSidedWordBranch_val_lt _ _ _ (Nat.succ_lt_succ hk),
        oneSidedWordBranch_val_lt _ _ _ hk]
      exact @Fin.cons_succ n (fun _ ↦ ι) a u ⟨k, hk⟩
    · rw [oneSidedWordBranch_def, dite_eq_right (by omega),
        oneSidedWordBranch_def, dite_eq_right hk, Nat.succ_sub_succ_eq_sub]

/-- **Multi-step path expansion of `sftTransferOp`**: for every `n : ℕ`, potential `ψ`, observable
`φ`, and point `x : OneSidedMarkovSpace T`, `((sftTransferOp T ψ)^[n] φ) x` equals the sum over all
`w : Fin n → ι` with `IsAdmissibleWord T (Fin.snoc w (x.1 0))` of
`Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedWordBranch w x hw)) *
  φ (oneSidedWordBranch w x hw)`. -/
theorem sftTransferOp_iterate_eq_sum_word {ι : Type*} [Fintype ι]
    (T : ι → ι → Prop) (ψ φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] φ x =
      (by
        classical
        exact ∑ w : Fin n → ι,
          if hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0)) then
            Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedWordBranch w x hw)) *
              φ (oneSidedWordBranch w x hw)
          else 0) := by
  classical
  induction n generalizing φ with
  | zero =>
    rw [Function.iterate_zero_apply, Finset.univ_unique, Finset.sum_singleton]
    have hw : IsAdmissibleWord T (@Fin.snoc 0 (fun _ ↦ ι) default (x.1 0)) :=
      isAdmissibleWord_one T _
    rw [dite_eq_left hw, birkhoffSum_zero_apply, Real.exp_zero, one_mul]
    exact congrArg φ (Subtype.ext (funext fun m ↦ by simp [oneSidedWordBranch_def]))
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (sftTransferOp T ψ φ),
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ ι), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) u (x.1 0))
    · rw [dite_eq_left hu, sftTransferOp_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      let y := oneSidedWordBranch u x hu
      have hy0 : y.1 0 = @Fin.snoc n (fun _ ↦ ι) u (x.1 0) 0 := by
        cases n with
        | zero => simp [y, oneSidedWordBranch_def, Fin.snoc_zero]
        | succ m =>
          rw [oneSidedWordBranch_val_lt _ _ _ (Nat.zero_lt_succ m)]
          exact (@Fin.snoc_castSucc (m + 1) (fun _ ↦ ι) (x.1 0) u 0).symm
      by_cases ha : T a (y.1 0)
      · have hw : IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
            (Fin.consEquiv (fun _ ↦ ι) (a, u)) (x.1 0)) := by
          change IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
            (@Fin.cons n (fun _ ↦ ι) a u) (x.1 0))
          exact (isAdmissibleWord_snoc_cons_iff a u (x.1 0)).mpr ⟨hy0 ▸ ha, hu⟩
        rw [dite_eq_left ha, dite_eq_left hw]
        have hbr : oneSidedWordBranch (Fin.consEquiv (fun _ ↦ ι) (a, u)) x hw =
            oneSidedMarkovCons a y ha := oneSidedWordBranch_cons a u x hw
        rw [hbr, birkhoffSum_succ_apply', oneSidedMarkovShift_oneSidedMarkovCons, Real.exp_add]
        ring
      · have hnw : ¬ IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
            (Fin.consEquiv (fun _ ↦ ι) (a, u)) (x.1 0)) := by
          change ¬ IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
            (@Fin.cons n (fun _ ↦ ι) a u) (x.1 0))
          rw [isAdmissibleWord_snoc_cons_iff, ← hy0]
          exact fun h ↦ ha h.1
        rw [dite_eq_right ha, dite_eq_right hnw, mul_zero]
    · rw [dite_eq_right hu, eq_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnw : ¬ IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
          (Fin.consEquiv (fun _ ↦ ι) (a, u)) (x.1 0)) := by
        change ¬ IsAdmissibleWord T (@Fin.snoc (n + 1) (fun _ ↦ ι)
          (@Fin.cons n (fun _ ↦ ι) a u) (x.1 0))
        rw [isAdmissibleWord_snoc_cons_iff]
        exact fun h ↦ hu h.2
      exact dite_eq_right hnw

private lemma abs_birkhoffSum_sub_le_of_oneSidedHolder {ι : Type*} {T : ι → ι → Prop}
    {ρ : ℝ} (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {n : ℕ} {w : Fin n → ι} {y₁ y₂ : OneSidedMarkovSpace T}
    (hy₁ : y₁ ∈ oneSidedCylinder T w) (hy₂ : y₂ ∈ oneSidedCylinder T w) :
    |birkhoffSum (oneSidedMarkovShift T) ψ n y₁ -
        birkhoffSum (oneSidedMarkovShift T) ψ n y₂| ≤
      oneSidedHolderSeminorm ρ ψ / (1 - ρ) := by
  have hρ0 : 0 < ρ := hψ.1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range n,
      |ψ ((oneSidedMarkovShift T)^[k] y₁) - ψ ((oneSidedMarkovShift T)^[k] y₂)| ≤
        oneSidedHolderSeminorm ρ ψ * ρ ^ (n - 1 - k) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hagr : OneSidedAgreesUpTo (n - k)
        ((oneSidedMarkovShift T)^[k] y₁) ((oneSidedMarkovShift T)^[k] y₂) := by
      intro j hj
      rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
      have hjkn : j + k < n := by omega
      exact (hy₁ ⟨j + k, hjkn⟩).trans (hy₂ ⟨j + k, hjkn⟩).symm
    have h1 := abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagr
    have hpow : ρ ^ (n - k) ≤ ρ ^ (n - 1 - k) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (oneSidedHolderSeminorm_nonneg hρ0 ψ))
  have hgeom : ∑ j ∈ Finset.range n, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq hρ1.ne, show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
      have : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
      field_simp [this, h1ρ.ne']; ring]
    rw [div_le_iff₀ h1ρ, inv_mul_cancel₀ h1ρ.ne']
    exact sub_le_self 1 (pow_nonneg hρ0.le n)
  calc ∑ k ∈ Finset.range n,
          |ψ ((oneSidedMarkovShift T)^[k] y₁) - ψ ((oneSidedMarkovShift T)^[k] y₂)|
      ≤ ∑ k ∈ Finset.range n, oneSidedHolderSeminorm ρ ψ * ρ ^ (n - 1 - k) :=
        Finset.sum_le_sum hterm
    _ = oneSidedHolderSeminorm ρ ψ * ∑ k ∈ Finset.range n, ρ ^ (n - 1 - k) := by
        rw [← Finset.mul_sum]
    _ = oneSidedHolderSeminorm ρ ψ * ∑ j ∈ Finset.range n, ρ ^ j := by
        rw [Finset.sum_range_reflect (fun j ↦ ρ ^ j) n]
    _ ≤ oneSidedHolderSeminorm ρ ψ * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (oneSidedHolderSeminorm_nonneg hρ0 ψ)
    _ = oneSidedHolderSeminorm ρ ψ / (1 - ρ) := (div_eq_mul_inv _ _).symm

private lemma exists_abs_sftTransferOp_iterate_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {f : OneSidedMarkovSpace T → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |(sftTransferOp T ψ)^[k] f x| ≤ M := by
  induction k with
  | zero => exact ⟨max B 0, le_max_right B 0, fun x ↦ (hB x).trans (le_max_left B 0)⟩
  | succ r ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨(Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) * M, by positivity, fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply', sftTransferOp_apply, sftBranchTransferOp_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : ι,
            |branchWeight T (fun y ↦ Real.exp (ψ y)) a x *
              (sftTransferOp T ψ)^[r] f (oneSidedInverseBranch T a x)|
        ≤ ∑ _a : ι, Real.exp (oneSidedSupNorm ψ) * M := Finset.sum_le_sum fun a _ ↦ by
          by_cases hx : x ∈ oneSidedBranchDomain T a
          · rw [branchWeight_of_mem hx, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
                (abs_apply_le_oneSidedSupNorm hψ _)))
              (hM _) (abs_nonneg _) (Real.exp_pos _).le
          · rw [branchWeight_of_notMem hx, zero_mul, abs_zero]
            exact mul_nonneg (Real.exp_pos _).le hM0
      _ = (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) * M := by simp [mul_assoc]

end MultiStepTransferAndCylinders

namespace IsRuelleGibbsEquilibrium

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}

section CylinderBoundsAndOpenPos

/-- Exact transfer-operator identity for cylinder indicators:
`L_ψ^[n] 1_{[w]}(x) = exp(S_n ψ (oneSidedWordBranch w x hw))` when `Fin.snoc w (x.1 0)` is
admissible, and `0` otherwise. -/
theorem sftTransferOp_iterate_indicator_oneSidedCylinder
    (_H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] ((oneSidedCylinder T w).indicator (fun _ ↦ 1)) x =
      (by
        classical
        exact if hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0)) then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedWordBranch w x hw))
        else 0) := by
  classical
  rw [sftTransferOp_iterate_eq_sum_word,
    Finset.sum_eq_single w (fun u _ huw ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ w) hmem)]
  · by_cases hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))
    · rw [dite_eq_left hw, dite_eq_left hw,
        Set.indicator_of_mem (mem_oneSidedCylinder_oneSidedWordBranch w x hw), mul_one]
    · rw [dite_eq_right hw, dite_eq_right hw]
  · by_cases hu : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) u (x.1 0))
    · rw [dite_eq_left hu]
      have hnot : oneSidedWordBranch u x hu ∉ oneSidedCylinder T w := by
        rw [mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq, oneSidedPrefixWord_oneSidedWordBranch]
        exact huw
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · exact dite_eq_right hu

variable [MeasurableSingletonClass ι]
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- Multi-step eigenmeasure identity `∫ (L_ψ^[n] f) dm = lam ^ n * ∫ f dm` for bounded measurable
observables `f`. -/
theorem integral_sftTransferOp_iterate_m {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f)
    (hbdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) (n : ℕ) :
    ∫ x, (sftTransferOp T ψ)^[n] f x ∂m = lam ^ n * ∫ x, f x ∂m := by
  obtain ⟨B, hB⟩ := hbdd
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨M, _, hM⟩ := exists_abs_sftTransferOp_iterate_le H.isOneSidedHolder_potential hB k
    rw [Function.iterate_succ_apply', H.integral_sftTransferOp_m _
        (measurable_sftTransferOp_iterate
          (H.isOneSidedHolder_potential.measurable H.rho_lt_one) hf k)
        ⟨M, hM⟩, ih, pow_succ']
    ring


/-- **Bowen's uniform two-sided Gibbs cylinder bounds**: for a primitive transition matrix `M_T`,
there exist constants `0 < C₁ ≤ C₂` such that for every `n : ℕ`, every `w : Fin n → ι`, and every
`y ∈ oneSidedCylinder T w`,
`C₁ * (lam⁻¹ ^ n * Real.exp (S_n ψ y)) ≤ ν.real (oneSidedCylinder T w) ≤
  C₂ * (lam⁻¹ ^ n * Real.exp (S_n ψ y))`. -/
theorem gibbs_cylinder_bounds [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ (n : ℕ) (w : Fin n → ι) (y : OneSidedMarkovSpace T),
        y ∈ oneSidedCylinder T w →
          C₁ * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) ≤
              ν.real (oneSidedCylinder T w) ∧
            ν.real (oneSidedCylinder T w) ≤
              C₂ * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) := by
  classical
  have := H.isProbabilityMeasure_m
  have := H.isProbabilityMeasure_nu
  obtain ⟨c₀, hc₀, hh_lo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let Mh := oneSidedSupNorm h
  have hh_hi : ∀ x, h x ≤ Mh := fun x ↦
    (le_abs_self _).trans (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)
  obtain ⟨x_any⟩ : Nonempty (OneSidedMarkovSpace T) := Measure.nonempty_of_neZero m
  have hMh_pos : 0 < Mh := hc₀.trans_le ((hh_lo x_any).trans (hh_hi x_any))
  let D := oneSidedHolderSeminorm ρ ψ / (1 - ρ)
  have hD_nn : 0 ≤ D :=
    div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos ψ) (sub_pos.mpr H.rho_lt_one).le
  obtain ⟨N, _, hN_mat⟩ := hprim.exists_pos_pow
  let κ : ℝ := lam⁻¹ ^ N * Real.exp (-(N : ℝ) * oneSidedSupNorm ψ)
  have hκ_pos : 0 < κ := mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) N) (Real.exp_pos _)
  have hm_atom_ge : ∀ b : ι, κ ≤ m.real (oneSidedAtomSet T b) := by
    intro b
    let indB := (oneSidedAtomSet T b).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))
    have hindB_m : Measurable indB :=
      measurable_const.indicator (measurableSet_oneSidedAtomSet T b)
    have hindB_bd : ∀ x, |indB x| ≤ (1 : ℝ) := fun x ↦ by
      by_cases hx : x ∈ oneSidedAtomSet T b <;> simp [indB, hx]
    have hL_iter := H.integral_sftTransferOp_iterate_m hindB_m ⟨1, hindB_bd⟩ N
    have hpt_lo : ∀ x : OneSidedMarkovSpace T,
        Real.exp (-(N : ℝ) * oneSidedSupNorm ψ) ≤ (sftTransferOp T ψ)^[N] indB x := by
      intro x
      have hconv : (sftTransferOp T ψ)^[N] indB x =
          (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[N] indB x := by
        have hfun : sftTransferOp T ψ = sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) :=
          funext fun φ ↦ funext fun z ↦ sftTransferOp_apply T ψ φ z
        rw [hfun]
      rw [hconv]
      let vlo : ι → ℝ := fun a ↦ if a = b then 1 else 0
      have hbds := sftBranchTransferOp_iterate_vecMul_bounds (f := indB)
        (B := oneSidedSupNorm ψ) (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_potential)
        (vlo := vlo) (vhi := fun _ ↦ 1)
        (fun a ↦ by dsimp [vlo]; split_ifs <;> norm_num) (fun _ ↦ zero_le_one)
        (fun y ↦ by
          dsimp [vlo, indB]
          by_cases hy : y.1 0 = b
          · rw [ite_eq_left hy, Set.indicator_of_mem (mem_oneSidedAtomSet_iff.mpr hy)]
          · rw [ite_eq_right hy, Set.indicator_of_notMem (mt mem_oneSidedAtomSet_iff.mp hy)])
        (fun y ↦ by dsimp [indB]; by_cases hy : y ∈ oneSidedAtomSet T b <;> simp [hy]) N x
      have hmat_ge_one : 1 ≤ (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ N) (x.1 0) := by
        rw [show (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ N) (x.1 0) =
            ∑ a : ι, vlo a * (Matrix.transitionMatrix ℝ T ^ N) a (x.1 0) from rfl,
          Finset.sum_eq_single b (fun a _ hab ↦ by dsimp [vlo]; rw [ite_eq_right hab, zero_mul])
            (fun hb ↦ absurd (Finset.mem_univ b) hb)]
        dsimp [vlo]; rw [ite_eq_left rfl, one_mul]
        have hpos := hN_mat b (x.1 0)
        have hnat : (((Matrix.transitionMatrix ℕ T ^ N) b (x.1 0) : ℕ) : ℝ) =
            (Matrix.transitionMatrix ℝ T ^ N) b (x.1 0) := by
          have hmap : (Nat.castRingHom ℝ).mapMatrix (Matrix.transitionMatrix ℕ T ^ N) =
              Matrix.transitionMatrix ℝ T ^ N := by
            rw [map_pow, RingHom.mapMatrix_apply, Matrix.transitionMatrix_map]
          simpa using congrFun (congrFun hmap b) (x.1 0)
        rw [← hnat] at hpos ⊢
        have hnat_pos : 1 ≤ (Matrix.transitionMatrix ℕ T ^ N) b (x.1 0) :=
          Nat.pos_of_ne_zero fun hz ↦ by rw [hz] at hpos; simp at hpos
        exact_mod_cast hnat_pos
      exact (le_mul_of_one_le_right (Real.exp_pos _).le hmat_ge_one).trans hbds.1
    obtain ⟨M_bd, _, hM_bd⟩ :=
      exists_abs_sftTransferOp_iterate_le H.isOneSidedHolder_potential hindB_bd N
    have hint_L : Integrable ((sftTransferOp T ψ)^[N] indB) m :=
      integrable_of_abs_le_bound
        (measurable_sftTransferOp_iterate
          (H.isOneSidedHolder_potential.measurable H.rho_lt_one) hindB_m N) hM_bd
    have hint_ge : Real.exp (-(N : ℝ) * oneSidedSupNorm ψ) ≤
        lam ^ N * m.real (oneSidedAtomSet T b) := by
      calc Real.exp (-(N : ℝ) * oneSidedSupNorm ψ)
          = ∫ _ : OneSidedMarkovSpace T, Real.exp (-(N : ℝ) * oneSidedSupNorm ψ) ∂m := by simp
        _ ≤ ∫ x, (sftTransferOp T ψ)^[N] indB x ∂m :=
            integral_mono (integrable_const _) hint_L hpt_lo
        _ = lam ^ N * ∫ x, indB x ∂m := hL_iter
        _ = lam ^ N * m.real (oneSidedAtomSet T b) := by
            rw [integral_indicator (measurableSet_oneSidedAtomSet T b), setIntegral_const,
              smul_eq_mul, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hint_ge (pow_nonneg (inv_pos.mpr H.eigval_pos).le N)
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ H.eigval_pos.ne', one_pow, one_mul] at hmul
  let C₁ : ℝ := c₀ * Real.exp (-D) * min 1 κ
  let C₂ : ℝ := Mh * Real.exp D
  have hC₁_pos : 0 < C₁ :=
    mul_pos (mul_pos hc₀ (Real.exp_pos _)) (lt_min zero_lt_one hκ_pos)
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    have h1 : c₀ ≤ Mh := (hh_lo x_any).trans (hh_hi x_any)
    have h2 : Real.exp (-D) ≤ Real.exp D := Real.exp_le_exp.mpr (by linarith)
    calc C₁ = (c₀ * Real.exp (-D)) * min 1 κ := rfl
      _ ≤ (c₀ * Real.exp (-D)) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left 1 κ) (mul_nonneg hc₀.le (Real.exp_pos _).le)
      _ = c₀ * Real.exp (-D) := mul_one _
      _ ≤ Mh * Real.exp D := mul_le_mul h1 h2 (Real.exp_pos _).le hMh_pos.le
  refine ⟨C₁, C₂, hC₁_pos, hC₁_le_C₂, fun n w y hy ↦ ?_⟩
  have hw_m : MeasurableSet (oneSidedCylinder T w) := measurableSet_oneSidedCylinder T w
  let indW := (oneSidedCylinder T w).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))
  have hindW_m : Measurable indW := measurable_const.indicator hw_m
  have hindW_bd : ∀ x, |indW x| ≤ (1 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ oneSidedCylinder T w <;> simp [indW, hx]
  have hν_eq_int : ν.real (oneSidedCylinder T w) = ∫ x, h x * indW x ∂m := by
    have h1 : ν.real (oneSidedCylinder T w) = ∫ x, indW x ∂ν := by
      rw [integral_indicator hw_m, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, H.integral_nu_eq]
  have hm_eq_int : m.real (oneSidedCylinder T w) =
      lam⁻¹ ^ n * ∫ x, (sftTransferOp T ψ)^[n] indW x ∂m := by
    have h1 := H.integral_sftTransferOp_iterate_m hindW_m ⟨1, hindW_bd⟩ n
    have h2 : ∫ x, indW x ∂m = m.real (oneSidedCylinder T w) := by
      rw [integral_indicator hw_m, setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ H.eigval_pos.ne', one_pow, one_mul]
  have hh_indW_int : Integrable (fun x ↦ h x * indW x) m :=
    integrable_of_abs_le_bound
      ((H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one).mul hindW_m)
      (B := Mh) fun x ↦ by
        rw [abs_mul, abs_of_pos (H.eigenfunc_pos x)]
        calc h x * |indW x| ≤ Mh * 1 := mul_le_mul (hh_hi x) (hindW_bd x) (abs_nonneg _) hMh_pos.le
          _ = Mh := mul_one _
  have hindW_int : Integrable indW m := integrable_of_abs_le_bound hindW_m hindW_bd
  have hν_lo_m : c₀ * m.real (oneSidedCylinder T w) ≤ ν.real (oneSidedCylinder T w) := by
    rw [hν_eq_int, show m.real (oneSidedCylinder T w) = ∫ x, indW x ∂m by
      rw [integral_indicator hw_m, setIntegral_const, smul_eq_mul, mul_one],
      ← integral_const_mul]
    refine integral_mono (hindW_int.const_mul c₀) hh_indW_int fun x ↦ ?_
    have hnn : 0 ≤ indW x := by by_cases hx : x ∈ oneSidedCylinder T w <;> simp [indW, hx]
    exact mul_le_mul_of_nonneg_right (hh_lo x) hnn
  have hν_hi_m : ν.real (oneSidedCylinder T w) ≤ Mh * m.real (oneSidedCylinder T w) := by
    rw [hν_eq_int, show m.real (oneSidedCylinder T w) = ∫ x, indW x ∂m by
      rw [integral_indicator hw_m, setIntegral_const, smul_eq_mul, mul_one],
      ← integral_const_mul]
    refine integral_mono hh_indW_int (hindW_int.const_mul Mh) fun x ↦ ?_
    have hnn : 0 ≤ indW x := by by_cases hx : x ∈ oneSidedCylinder T w <;> simp [indW, hx]
    exact mul_le_mul_of_nonneg_right (hh_hi x) hnn
  obtain ⟨M_iter, _, hM_iter⟩ :=
    exists_abs_sftTransferOp_iterate_le H.isOneSidedHolder_potential hindW_bd n
  have hint_iter : Integrable ((sftTransferOp T ψ)^[n] indW) m :=
    integrable_of_abs_le_bound
      (measurable_sftTransferOp_iterate
        (H.isOneSidedHolder_potential.measurable H.rho_lt_one) hindW_m n) hM_iter
  have hiter_hi : ∀ x : OneSidedMarkovSpace T,
      (sftTransferOp T ψ)^[n] indW x ≤
        Real.exp D * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y) := by
    intro x
    rw [H.sftTransferOp_iterate_indicator_oneSidedCylinder w x]
    by_cases hw : IsAdmissibleWord T (@Fin.snoc n (fun _ ↦ ι) w (x.1 0))
    · rw [dite_eq_left hw, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff := abs_birkhoffSum_sub_le_of_oneSidedHolder H.rho_lt_one
        H.isOneSidedHolder_potential (mem_oneSidedCylinder_oneSidedWordBranch w x hw) hy
      linarith [(abs_le.mp hdiff).2]
    · rw [dite_eq_right hw]
      positivity
  have hm_hi : m.real (oneSidedCylinder T w) ≤
      Real.exp D * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) := by
    rw [hm_eq_int]
    have h1 : ∫ x, (sftTransferOp T ψ)^[n] indW x ∂m ≤
        Real.exp D * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y) := by
      calc ∫ x, (sftTransferOp T ψ)^[n] indW x ∂m
          ≤ ∫ _ : OneSidedMarkovSpace T,
              Real.exp D * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y) ∂m :=
            integral_mono hint_iter (integrable_const _) hiter_hi
        _ = Real.exp D * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y) := by simp
    calc lam⁻¹ ^ n * ∫ x, (sftTransferOp T ψ)^[n] indW x ∂m
        ≤ lam⁻¹ ^ n * (Real.exp D * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_pos.mpr H.eigval_pos).le n)
      _ = Real.exp D * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) := by
          ring
  have hm_lo : (Real.exp (-D) * min 1 κ) *
      (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) ≤
        m.real (oneSidedCylinder T w) := by
    cases n with
    | zero =>
      have huniv : oneSidedCylinder T w = Set.univ := by ext x; simp
      rw [huniv, probReal_univ, pow_zero, birkhoffSum_zero_apply, Real.exp_zero, mul_one, mul_one]
      have h1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : min 1 κ ≤ 1 := min_le_left 1 κ
      nlinarith [Real.exp_pos (-D), lt_min zero_lt_one hκ_pos]
    | succ r =>
      let b₀ : ι := y.1 (r + 1)
      have hpt_on_atom : ∀ x : OneSidedMarkovSpace T,
          Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) *
              (oneSidedAtomSet T b₀).indicator (fun _ ↦ (1 : ℝ)) x ≤
            (sftTransferOp T ψ)^[r + 1] indW x := by
        intro x
        rw [H.sftTransferOp_iterate_indicator_oneSidedCylinder w x]
        by_cases hx : x ∈ oneSidedAtomSet T b₀
        · rw [Set.indicator_of_mem hx, mul_one]
          have hxb : x.1 0 = ((oneSidedMarkovShift T)^[r + 1] y).1 0 := by
            simpa [b₀] using hx
          have hw : IsAdmissibleWord T (@Fin.snoc (r + 1) (fun _ ↦ ι) w (x.1 0)) := by
            rw [hxb, ← mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hy]
            exact isAdmissibleWord_snoc_oneSidedPrefixWord_shift (r + 1) y
          rw [dite_eq_left hw, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hdiff := abs_birkhoffSum_sub_le_of_oneSidedHolder H.rho_lt_one
            H.isOneSidedHolder_potential (mem_oneSidedCylinder_oneSidedWordBranch w x hw) hy
          linarith [(abs_le.mp hdiff).1]
        · rw [Set.indicator_of_notMem hx, mul_zero]
          by_cases hw : IsAdmissibleWord T (@Fin.snoc (r + 1) (fun _ ↦ ι) w (x.1 0))
          · rw [dite_eq_left hw]; exact (Real.exp_pos _).le
          · rw [dite_eq_right hw]
      have hatom_int : Integrable
          (fun x ↦ Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) *
            (oneSidedAtomSet T b₀).indicator (fun _ ↦ (1 : ℝ)) x) m :=
        (integrable_of_abs_le_bound
          (measurable_const.indicator (measurableSet_oneSidedAtomSet T b₀)) (B := 1) fun x ↦ by
            by_cases hx : x ∈ oneSidedAtomSet T b₀ <;> simp [hx]).const_mul _
      have hint_ge : Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) *
          κ ≤ ∫ x, (sftTransferOp T ψ)^[r + 1] indW x ∂m := by
        calc Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) * κ
            ≤ Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) *
                m.real (oneSidedAtomSet T b₀) :=
              mul_le_mul_of_nonneg_left (hm_atom_ge b₀) (by positivity)
          _ = ∫ x, Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) *
                (oneSidedAtomSet T b₀).indicator (fun _ ↦ (1 : ℝ)) x ∂m := by
              rw [integral_const_mul, integral_indicator (measurableSet_oneSidedAtomSet T b₀),
                setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ x, (sftTransferOp T ψ)^[r + 1] indW x ∂m :=
              integral_mono hatom_int hint_iter hpt_on_atom
      have hlam_pos : 0 < lam := H.eigval_pos
      rw [hm_eq_int]
      calc (Real.exp (-D) * min 1 κ) *
              (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y))
          ≤ (Real.exp (-D) * κ) *
              (lam⁻¹ ^ (r + 1) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_right 1 κ) (Real.exp_pos _).le) (by positivity)
        _ = lam⁻¹ ^ (r + 1) *
              (Real.exp (-D) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) y) * κ) := by
            ring
        _ ≤ lam⁻¹ ^ (r + 1) * ∫ x, (sftTransferOp T ψ)^[r + 1] indW x ∂m :=
            mul_le_mul_of_nonneg_left hint_ge (pow_nonneg (inv_pos.mpr hlam_pos).le _)
  refine ⟨?_, ?_⟩
  · calc C₁ * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y))
        = c₀ * ((Real.exp (-D) * min 1 κ) *
            (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y))) := by
          dsimp [C₁]; ring
      _ ≤ c₀ * m.real (oneSidedCylinder T w) := mul_le_mul_of_nonneg_left hm_lo hc₀.le
      _ ≤ ν.real (oneSidedCylinder T w) := hν_lo_m
  · calc ν.real (oneSidedCylinder T w)
        ≤ Mh * m.real (oneSidedCylinder T w) := hν_hi_m
      _ ≤ Mh * (Real.exp D *
            (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y))) :=
          mul_le_mul_of_nonneg_left hm_hi hMh_pos.le
      _ = C₂ * (lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y)) := by
          dsimp [C₂]; ring

/-- Under `IsRuelleGibbsEquilibrium` over a primitive transition relation, a one-sided cylinder has
strictly positive Gibbs measure if and only if its defining word is `T`-admissible. -/
theorem measure_oneSidedCylinder_pos_iff [DecidableEq ι] [Nonempty ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {n : ℕ} {w : Fin n → ι} :
    0 < ν (oneSidedCylinder T w) ↔ IsAdmissibleWord T w := by
  have := H.isProbabilityMeasure_nu
  refine ⟨fun hpos ↦ isAdmissibleWord_of_nonempty_oneSidedCylinder (nonempty_iff_ne_empty.mpr
    fun heq ↦ by rw [heq, measure_empty] at hpos; exact lt_irrefl 0 hpos), fun hw ↦ ?_⟩
  obtain ⟨y, hy⟩ := (nonempty_oneSidedCylinder_iff_isAdmissibleWord hprim.isIrreducible).mpr hw
  obtain ⟨C₁, _, hC₁_pos, _, hbds⟩ := H.gibbs_cylinder_bounds hprim
  exact (ENNReal.toReal_pos_iff.mp <|
    (mul_pos hC₁_pos (mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) n) (Real.exp_pos _))).trans_le
      (hbds n w y hy).1).1

/-- **Full topological support of the one-sided Gibbs measure `ν`**: under primitivity, every
nonempty open subset of `OneSidedMarkovSpace T` has strictly positive `ν`-measure. -/
theorem isOpenPosMeasure_nu [DecidableEq ι] [Nonempty ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) : Measure.IsOpenPosMeasure ν := by
  refine ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
  have hV_nhds : V ∈ 𝓝 x.1 := hV_open.mem_nhds hxU
  rw [nhds_pi, Filter.mem_pi'] at hV_nhds; obtain ⟨F, t, ht, hFt⟩ := hV_nhds
  let n : ℕ := F.sup id + 1
  have hsub : oneSidedCylinder T (oneSidedPrefixWord n x) ⊆ Subtype.val ⁻¹' V :=
    fun _ hy ↦ hFt fun k hk ↦
      hy ⟨k, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩ ▸ mem_of_mem_nhds (ht k)
  exact (((H.measure_oneSidedCylinder_pos_iff hprim).mpr
    (isAdmissibleWord_oneSidedPrefixWord n x)).trans_le (measure_mono hsub)).ne'

/-- **Full topological support of the two-sided Gibbs measure `νHat`**: under primitivity, every
nonempty open subset of `TwoSidedMarkovSpace T` has strictly positive `νHat`-measure. -/
theorem isOpenPosMeasure_nuHat [DecidableEq ι] [Nonempty ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) : Measure.IsOpenPosMeasure νHat := by
  have := H.isProbabilityMeasure_nuHat
  refine ⟨fun U hU ⟨ω, hωU⟩ ↦ ?_⟩
  obtain ⟨N, hN_sub⟩ := exists_markovWordCylinder_subset_of_isOpen hU hωU
  let w : Fin (2 * N + 1) → ι := fun j ↦ ω.1 (-(N : ℤ) + (j : ℤ))
  have hcyl_eq : markovWordCylinder T (-(N : ℤ)) w =
      ((⇑(twoSidedMarkovShift T).symm)^[N]) ⁻¹'
        (twoSidedToOneSided T ⁻¹' oneSidedCylinder T w) := by
    ext η
    simp only [mem_markovWordCylinder_iff, Set.mem_preimage, mem_oneSidedCylinder_iff,
      twoSidedToOneSided_val_apply, twoSidedMarkovShift_symm_iterate_coe_apply]
    exact forall_congr' fun j ↦ by rw [show -(N : ℤ) + (j : ℤ) = (j.1 : ℤ) - (N : ℤ) by omega]
  have hw_m : MeasurableSet (oneSidedCylinder T w) := measurableSet_oneSidedCylinder T w
  have hmeas_eq : νHat (markovWordCylinder T (-(N : ℤ)) w) = ν (oneSidedCylinder T w) := by
    rw [hcyl_eq,
      (measurePreserving_twoSidedMarkovShift_symm_iterate H.measurePreserving_nuHat N
        ).measure_preimage (measurable_twoSidedToOneSided T hw_m).nullMeasurableSet,
      ← H.map_twoSidedToOneSided_nuHat,
      Measure.map_apply (measurable_twoSidedToOneSided T) hw_m]
  have hw_adm : IsAdmissibleWord T w :=
    isAdmissibleWord_succ_iff_isMarkovWord.mpr (isMarkovWord_of_twoSidedMarkovSpace ω (-(N : ℤ)) _)
  have hpos : 0 < νHat (markovWordCylinder T (-(N : ℤ)) w) := by
    rw [hmeas_eq]
    exact (H.measure_oneSidedCylinder_pos_iff hprim).mpr hw_adm
  exact (hpos.trans_le (measure_mono hN_sub)).ne'

end CylinderBoundsAndOpenPos

/-! ### 3. Transfer-Operator Adjointness, Exponential Decorrelation, and Strong Mixing -/

section DecorrelationAndMixing

variable [MeasurableSingletonClass ι]
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **Uniform spectral-gap bound for `normalizedTransferOp`**: there exist `K > 0` and
`θ ∈ (0, 1)` depending only on the equilibrium data such that for every `ρ`-Hölder observable `f`,
every `n : ℕ`, and every `x : OneSidedMarkovSpace T`,
`|(L̃^[n] f) x - ∫ y, f y ∂ν| ≤ K * θ ^ n * oneSidedHolderNorm ρ f`. -/
theorem exists_abs_normalizedTransferOp_sub_integral_le :
    ∃ K : ℝ, 0 < K ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : OneSidedMarkovSpace T → ℝ), IsOneSidedHolder ρ f →
        ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
          |(normalizedTransferOp T ψ lam h)^[n] f x - ∫ y, f y ∂ν| ≤
            K * θ ^ n * oneSidedHolderNorm ρ f := by
  have := H.isProbabilityMeasure_m; have := H.isProbabilityMeasure_nu
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  obtain ⟨C, hC0, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.spectral_gap
  let K : ℝ := c₀⁻¹ * (C + 1) * max (oneSidedHolderNorm ρ h) 1
  refine ⟨K, by positivity, θ, ⟨hθ0, hθ1⟩, fun f hf n x ↦ ?_⟩
  let Lnorm := normalizedTransferOp T ψ lam h
  let D (z : OneSidedMarkovSpace T) : ℝ :=
    lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) z - (∫ y, (h * f) y ∂m) * h z
  have hiter (z : OneSidedMarkovSpace T) :
      lam⁻¹ ^ n * (sftTransferOp T ψ)^[n] (h * f) z = h z * Lnorm^[n] f z := by
    dsimp only [Lnorm]
    rw [normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne')]
    have hz := (H.eigenfunc_pos z).ne'
    change _ = h z * (lam⁻¹ ^ n * (h z)⁻¹ * (sftTransferOp T ψ)^[n] (h * f) z); field_simp [hz]
  obtain ⟨M_hf, _, hM_hf⟩ := exists_abs_sftTransferOp_iterate_le H.isOneSidedHolder_potential
    (f := h * f) (B := oneSidedSupNorm (h * f))
    (abs_apply_le_oneSidedSupNorm (H.isOneSidedHolder_eigenfunc.mul hf)) n
  have hbdd : BddAbove (Set.range fun z ↦ |D z|) :=
    ⟨lam⁻¹ ^ n * M_hf + |∫ y, (h * f) y ∂m| * oneSidedSupNorm h, by
      rintro _ ⟨z, rfl⟩; dsimp only [D]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr H.eigval_pos) n)]
        exact mul_le_mul_of_nonneg_left (hM_hf z) (pow_nonneg (inv_pos.mpr H.eigval_pos).le n)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc z) (abs_nonneg _)⟩
  have hsup : |D x| ≤ (C + 1) * θ ^ n * oneSidedHolderNorm ρ (h * f) :=
    ((le_csSup hbdd ⟨x, rfl⟩).trans (le_add_of_nonneg_right
      (oneSidedHolderSeminorm_nonneg H.rho_pos D))).trans
      ((hgap (h * f) (H.isOneSidedHolder_eigenfunc.mul hf) n).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le n))
        (oneSidedHolderNorm_nonneg H.rho_pos _)))
  have hid : Lnorm^[n] f x - ∫ y, f y ∂ν = (h x)⁻¹ * D x := by
    dsimp only [D]; rw [hiter x, H.integral_nu_eq]
    have hx := (H.eigenfunc_pos x).ne'
    change _ = (h x)⁻¹ * (h x * Lnorm^[n] f x - (∫ y, h y * f y ∂m) * h x); field_simp [hx]
  have hmul := (oneSidedHolderNorm_mul_le H.isOneSidedHolder_eigenfunc hf).trans
    (mul_le_mul_of_nonneg_right (le_max_left (oneSidedHolderNorm ρ h) 1)
      (oneSidedHolderNorm_nonneg H.rho_pos f))
  rw [hid, abs_mul, abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x))]
  exact (mul_le_mul (inv_anti₀ hc₀ (hlo x)) hsup (abs_nonneg _) (by positivity)).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity))
      (by positivity)).trans_eq (by dsimp [K]; ring)

/-- **Exponential decay of correlations for one-sided Gibbs measures**: there exist `K > 0` and
`θ ∈ (0, 1)` such that for every `ρ`-Hölder observable `f`, every measurable `g` bounded by
`Bg ≥ 0`, and every `n : ℕ`,
`|∫ x, f x * g ((σ_T^+)^[n] x) ∂ν - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)| ≤
  K * θ ^ n * oneSidedHolderNorm ρ f * Bg`. -/
theorem abs_cov_oneSidedHolder_le :
    ∃ K : ℝ, 0 < K ∧ ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (f : OneSidedMarkovSpace T → ℝ), IsOneSidedHolder ρ f →
        ∀ (g : OneSidedMarkovSpace T → ℝ) (Bg : ℝ), Measurable g → 0 ≤ Bg →
          (∀ x, |g x| ≤ Bg) →
          ∀ n : ℕ,
            |∫ x, f x * g ((oneSidedMarkovShift T)^[n] x) ∂ν -
                (∫ x, f x ∂ν) * (∫ x, g x ∂ν)| ≤
              K * θ ^ n * oneSidedHolderNorm ρ f * Bg := by
  have := H.isProbabilityMeasure_nu
  obtain ⟨K, hK_pos, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.exists_abs_normalizedTransferOp_sub_integral_le
  refine ⟨K, hK_pos, θ, ⟨hθ0, hθ1⟩, fun f hf g Bg hg hBg_nn hBg n ↦ ?_⟩
  let Lnorm := normalizedTransferOp T ψ lam h
  have hf_m : Measurable f := hf.measurable H.rho_lt_one
  have hf_bd : ∃ Bf : ℝ, ∀ x, |f x| ≤ Bf :=
    ⟨oneSidedSupNorm f, abs_apply_le_oneSidedSupNorm hf⟩
  have hadj := H.integral_normalizedTransferOp_iterate_mul hf_m hf_bd hg ⟨Bg, hBg⟩ n
  have hL_m : Measurable (Lnorm^[n] f) := by
    have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
    rw [show Lnorm^[n] f = fun x ↦ lam⁻¹ ^ n * (h x)⁻¹ * (sftTransferOp T ψ)^[n]
        (fun y ↦ h y * f y) x from funext (normalizedTransferOp_iterate_eq (fun y ↦
        (H.eigenfunc_pos y).ne') n f)]
    exact (measurable_const.mul hh_m.inv).mul (measurable_sftTransferOp_iterate
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one) (hh_m.mul hf_m) n)
  have hL_bd : ∀ x, |Lnorm^[n] f x| ≤ |∫ y, f y ∂ν| + K * θ ^ n * oneSidedHolderNorm ρ f :=
    fun x ↦ by
      have htri := abs_add_le (Lnorm^[n] f x - ∫ y, f y ∂ν) (∫ y, f y ∂ν)
      rw [sub_add_cancel] at htri; linarith [hgap f hf n x]
  have hprod1_int : Integrable (fun x ↦ Lnorm^[n] f x * g x) ν :=
    integrable_of_abs_le_bound (hL_m.mul hg)
      (B := (|∫ y, f y ∂ν| + K * θ ^ n * oneSidedHolderNorm ρ f) * Bg) fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul (hL_bd x) (hBg x) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hK_pos.le (pow_nonneg hθ0.le n))
            (oneSidedHolderNorm_nonneg H.rho_pos f)))
  have hprod2_int : Integrable (fun x ↦ (∫ y, f y ∂ν) * g x) ν :=
    (integrable_of_abs_le_bound hg hBg).const_mul _
  rw [← hadj, show (∫ x, f x ∂ν) * (∫ x, g x ∂ν) = ∫ x, (∫ y, f y ∂ν) * g x ∂ν by
      rw [integral_const_mul], ← integral_sub hprod1_int hprod2_int]
  calc |∫ x, (Lnorm^[n] f x * g x - (∫ y, f y ∂ν) * g x) ∂ν|
      ≤ ∫ x, |Lnorm^[n] f x * g x - (∫ y, f y ∂ν) * g x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : OneSidedMarkovSpace T, (K * θ ^ n * oneSidedHolderNorm ρ f * Bg) ∂ν := by
        refine integral_mono (hprod1_int.sub hprod2_int).abs (integrable_const _) fun x ↦ ?_
        dsimp only; rw [← sub_mul, abs_mul]
        exact mul_le_mul (hgap f hf n x) (hBg x) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hK_pos.le (pow_nonneg hθ0.le n))
            (oneSidedHolderNorm_nonneg H.rho_pos f))
    _ = K * θ ^ n * oneSidedHolderNorm ρ f * Bg := by simp

end DecorrelationAndMixing

end IsRuelleGibbsEquilibrium

/-! ### 4. Set-Semiring of Cylinders, Strong Mixing, and Ergodicity -/

section MixingAndErgodicity

private lemma isSetSemiring_insert_empty_oneSidedCylinders {ι : Type*} [Finite ι]
    (T : ι → ι → Prop) :
    IsSetSemiring (insert (∅ : Set (OneSidedMarkovSpace T)) (oneSidedCylinders T)) := by
  classical
  cases nonempty_fintype ι
  refine ⟨Set.mem_insert ∅ _, ?_, ?_⟩
  · intro s hs t ht
    rcases hs with rfl | hs
    · rw [Set.empty_inter]; exact Set.mem_insert ∅ _
    rcases ht with rfl | ht
    · rw [Set.inter_empty]; exact Set.mem_insert ∅ _
    by_cases hne : (s ∩ t).Nonempty
    · exact Set.mem_insert_of_mem _ (isPiSystem_oneSidedCylinders T s hs t ht hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.mem_insert ∅ _
  · intro s hs t ht
    rcases hs with rfl | ⟨n₁, w₁, rfl⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    rcases ht with rfl | ⟨n₂, w₂, rfl⟩
    · refine ⟨{oneSidedCylinder T w₁}, ?_, by simp, by simp⟩
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact Set.mem_insert_of_mem _ ⟨n₁, w₁, rfl⟩
    let N := max n₁ n₂
    let S : Finset (Fin N → ι) := Finset.univ.filter fun u : Fin N → ι ↦
      (∀ j : Fin n₁, u ⟨j.1, lt_of_lt_of_le j.2 (le_max_left n₁ n₂)⟩ = w₁ j) ∧
      ¬ (∀ j : Fin n₂, u ⟨j.1, lt_of_lt_of_le j.2 (le_max_right n₁ n₂)⟩ = w₂ j)
    let I : Finset (Set (OneSidedMarkovSpace T)) := S.image (oneSidedCylinder T)
    refine ⟨I, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨N, u, rfl⟩
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨u₂, _, rfl⟩
      change Disjoint (oneSidedCylinder T u₁) (oneSidedCylinder T u₂)
      rw [Set.disjoint_left]; intro x hx₁ hx₂
      exact hAB (congrArg (oneSidedCylinder T) (funext fun j ↦ (hx₁ j).symm.trans (hx₂ j)))
    · ext x
      simp only [Set.mem_sdiff, mem_oneSidedCylinder_iff, Finset.coe_image, Set.mem_sUnion,
        Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, I]
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨oneSidedCylinder T (oneSidedPrefixWord N x),
          ⟨oneSidedPrefixWord N x, ⟨fun j ↦ hx₁ j, fun h2 ↦ hx₂ fun j ↦ h2 j⟩, rfl⟩,
          mem_oneSidedCylinder_oneSidedPrefixWord N x⟩,
        fun ⟨_, ⟨u, ⟨hu₁, hu₂⟩, rfl⟩, hxu⟩ ↦
          ⟨fun j ↦ (hxu ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩).trans (hu₁ j),
            fun hx₂ ↦ hu₂ fun j ↦ (hxu ⟨j.1, lt_of_lt_of_le j.2 (le_max_right _ _)⟩).symm.trans
              (hx₂ j)⟩⟩

private lemma isSetSemiring_insert_empty_twoSidedSymmCylinder {ι : Type*} [Finite ι]
    (T : ι → ι → Prop) :
    IsSetSemiring (insert (∅ : Set (TwoSidedMarkovSpace T))
      {C | ∃ (N : ℕ) (w : Fin (2 * N + 1) → ι), C = twoSidedSymmCylinder T N w}) := by
  classical
  cases nonempty_fintype ι
  refine ⟨Set.mem_insert ∅ _, ?_, ?_⟩
  · intro s hs t ht
    rcases hs with rfl | hs
    · rw [Set.empty_inter]; exact Set.mem_insert ∅ _
    rcases ht with rfl | ht
    · rw [Set.inter_empty]; exact Set.mem_insert ∅ _
    by_cases hne : (s ∩ t).Nonempty
    · exact Set.mem_insert_of_mem _ (isPiSystem_twoSidedSymmCylinder T s hs t ht hne)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.mem_insert ∅ _
  · intro s hs t ht
    rcases hs with rfl | ⟨N₁, w₁, rfl⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    rcases ht with rfl | ⟨N₂, w₂, rfl⟩
    · refine ⟨{twoSidedSymmCylinder T N₁ w₁}, ?_, by simp, by simp⟩
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact Set.mem_insert_of_mem _ ⟨N₁, w₁, rfl⟩
    let N := max N₁ N₂
    let idx₁ (j : Fin (2 * N₁ + 1)) : Fin (2 * N + 1) := ⟨j.1 + (N - N₁), by omega⟩
    let idx₂ (j : Fin (2 * N₂ + 1)) : Fin (2 * N + 1) := ⟨j.1 + (N - N₂), by omega⟩
    have hidx₁ (j : Fin (2 * N₁ + 1)) : -(N : ℤ) + ((idx₁ j).1 : ℤ) = -(N₁ : ℤ) + (j.1 : ℤ) := by
      have : N₁ ≤ N := le_max_left N₁ N₂; dsimp [idx₁]; omega
    have hidx₂ (j : Fin (2 * N₂ + 1)) : -(N : ℤ) + ((idx₂ j).1 : ℤ) = -(N₂ : ℤ) + (j.1 : ℤ) := by
      have : N₂ ≤ N := le_max_right N₁ N₂; dsimp [idx₂]; omega
    let S : Finset (Fin (2 * N + 1) → ι) := Finset.univ.filter fun u : Fin (2 * N + 1) → ι ↦
      (∀ j : Fin (2 * N₁ + 1), u (idx₁ j) = w₁ j) ∧
      ¬ (∀ j : Fin (2 * N₂ + 1), u (idx₂ j) = w₂ j)
    let I : Finset (Set (TwoSidedMarkovSpace T)) := S.image (twoSidedSymmCylinder T N)
    refine ⟨I, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
      exact Set.mem_insert_of_mem _ ⟨N, u, rfl⟩
    · intro A hA B hB hAB
      rcases Finset.mem_image.mp hA with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨u₂, _, rfl⟩
      change Disjoint (twoSidedSymmCylinder T N u₁) (twoSidedSymmCylinder T N u₂)
      rw [Set.disjoint_left]; intro ω hω₁ hω₂
      exact hAB (congrArg (twoSidedSymmCylinder T N) (funext fun j ↦ (hω₁ j).symm.trans (hω₂ j)))
    · ext ω
      simp only [Set.mem_sdiff, mem_twoSidedSymmCylinder_iff, Finset.coe_image, Set.mem_sUnion,
        Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, I]
      constructor
      · rintro ⟨hω₁, hω₂⟩
        refine ⟨twoSidedSymmCylinder T N (fun j ↦ ω.1 (-(N : ℤ) + (j.1 : ℤ))),
          ⟨fun j ↦ ω.1 (-(N : ℤ) + (j.1 : ℤ)), ⟨?_, ?_⟩, rfl⟩, fun _ ↦ rfl⟩
        · intro j; dsimp only; rw [hidx₁ j]; exact hω₁ j
        · intro h2; exact hω₂ fun j ↦ by rw [← hidx₂ j]; exact h2 j
      · rintro ⟨_, ⟨u, ⟨hu₁, hu₂⟩, rfl⟩, hωu⟩
        refine ⟨fun j ↦ ?_, fun hω₂ ↦ hu₂ fun j ↦ ?_⟩
        · rw [← hidx₁ j, hωu (idx₁ j), hu₁ j]
        · rw [← hωu (idx₂ j), hidx₂ j, hω₂ j]

namespace IsRuelleGibbsEquilibrium

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **Strong mixing of the one-sided Gibbs measure `ν`**: `(oneSidedMarkovShift T, ν)` satisfies
`MeasureTheory.IsStronglyMixing`. -/
theorem isStronglyMixing_nu :
    MeasureTheory.IsStronglyMixing (oneSidedMarkovShift T) ν := by
  have := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_oneSidedMarkovShift_nu
  let C := insert (∅ : Set (OneSidedMarkovSpace T)) (oneSidedCylinders T)
  have hgen : (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · rw [generateFrom_oneSidedCylinders]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert ∅ _)
    · rcases hs with rfl | ⟨n, w, rfl⟩
      · exact MeasurableSet.empty
      · exact measurableSet_oneSidedCylinder T w
  have huniv_mem : (Set.univ : Set (OneSidedMarkovSpace T)) ∈ C :=
    Set.mem_insert_of_mem _ ⟨0, Fin.elim0, by ext x; simp⟩
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_insert_empty_oneSidedCylinders T)
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
    hgen ?_
  intro A B hA hB
  rw [probReal_univ]; simp only [mul_one]
  rcases hA with rfl | ⟨nA, wA, rfl⟩
  · simp
  rcases hB with rfl | ⟨nB, wB, rfl⟩
  · simp
  obtain ⟨K, _, θ, ⟨hθ0, hθ1⟩, hcov⟩ := H.abs_cov_oneSidedHolder_le
  let f := (oneSidedCylinder T wB).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))
  let g := (oneSidedCylinder T wA).indicator (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ))
  have hf_hol : IsOneSidedHolder ρ f := isOneSidedHolder_indicator_cylinder H.rho_pos wB
  have hg_m : Measurable g := measurable_const.indicator (measurableSet_oneSidedCylinder T wA)
  have hg_bd : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ oneSidedCylinder T wA <;> simp [g, hx]
  have hB_m := measurableSet_oneSidedCylinder T wB
  have hA_m := measurableSet_oneSidedCylinder T wA
  have hint_f : ∫ x, f x ∂ν = ν.real (oneSidedCylinder T wB) := by
    rw [integral_indicator hB_m, setIntegral_const, smul_eq_mul, mul_one]
  have hint_g : ∫ x, g x ∂ν = ν.real (oneSidedCylinder T wA) := by
    rw [integral_indicator hA_m, setIntegral_const, smul_eq_mul, mul_one]
  have hint_fg (n : ℕ) :
      ∫ x, f x * g ((oneSidedMarkovShift T)^[n] x) ∂ν =
        ν.real ((oneSidedMarkovShift T)^[n] ⁻¹' oneSidedCylinder T wA ∩ oneSidedCylinder T wB) := by
    have hpre_m : MeasurableSet
        ((oneSidedMarkovShift T)^[n] ⁻¹' oneSidedCylinder T wA ∩ oneSidedCylinder T wB) :=
      (((measurable_oneSidedMarkovShift T).iterate n) hA_m).inter hB_m
    have hpt : (fun x ↦ f x * g ((oneSidedMarkovShift T)^[n] x)) =
        ((oneSidedMarkovShift T)^[n] ⁻¹' oneSidedCylinder T wA ∩
          oneSidedCylinder T wB).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hxB : x ∈ oneSidedCylinder T wB <;>
        by_cases hxA : (oneSidedMarkovShift T)^[n] x ∈ oneSidedCylinder T wA <;>
        simp [f, g, hxB, hxA]
    rw [hpt, integral_indicator hpre_m, setIntegral_const, smul_eq_mul, mul_one]
  have hbound (n : ℕ) :
      |ν.real ((oneSidedMarkovShift T)^[n] ⁻¹' oneSidedCylinder T wA ∩ oneSidedCylinder T wB) -
          ν.real (oneSidedCylinder T wA) * ν.real (oneSidedCylinder T wB)| ≤
        (K * oneSidedHolderNorm ρ f) * θ ^ n := by
    have h1 := hcov f hf_hol g 1 hg_m zero_le_one hg_bd n
    rw [hint_fg n, hint_f, hint_g, mul_comm (ν.real (oneSidedCylinder T wB))] at h1
    exact h1.trans_eq (by ring)
  have hzero : Tendsto (fun n : ℕ ↦ (K * oneSidedHolderNorm ρ f) * θ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
      (K * oneSidedHolderNorm ρ f)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
      hzero

/-- **Ergodicity of the one-sided Gibbs measure `ν`**. -/
theorem ergodic_nu : Ergodic (oneSidedMarkovShift T) ν :=
  H.isStronglyMixing_nu.ergodic

/-- **Strong mixing of the two-sided Gibbs equilibrium measure `νHat`**:
`(twoSidedMarkovShift T, νHat)` satisfies `MeasureTheory.IsStronglyMixing`. -/
theorem isStronglyMixing_nuHat :
    MeasureTheory.IsStronglyMixing ⇑(twoSidedMarkovShift T) νHat := by
  have := H.isProbabilityMeasure_nuHat; have := H.isProbabilityMeasure_nu
  have hmp := H.measurePreserving_nuHat
  let σ := twoSidedMarkovShift T; let π := twoSidedToOneSided T
  let C := insert (∅ : Set (TwoSidedMarkovSpace T))
    {S | ∃ (N : ℕ) (w : Fin (2 * N + 1) → ι), S = twoSidedSymmCylinder T N w}
  have hgen : (Subtype.instMeasurableSpace : MeasurableSpace (TwoSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · rw [generateFrom_twoSidedSymmCylinder T]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert ∅ _)
    · rcases hs with rfl | ⟨N, w, rfl⟩
      · exact MeasurableSet.empty
      · exact measurableSet_twoSidedSymmCylinder T N w
  have hcov : ∃ D : Set (Set (TwoSidedMarkovSpace T)),
      D.Countable ∧ D ⊆ C ∧ νHat (⋃₀ D)ᶜ = 0 := by
    let D : Set (Set (TwoSidedMarkovSpace T)) :=
      Set.range fun w : Fin 1 → ι ↦ twoSidedSymmCylinder T 0 w
    have hD_sub : D ⊆ C := by rintro _ ⟨w, rfl⟩; exact Set.mem_insert_of_mem _ ⟨0, w, rfl⟩
    have hD_univ : ⋃₀ D = Set.univ := by
      ext ω; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      exact ⟨twoSidedSymmCylinder T 0 (fun _ ↦ ω.1 0), ⟨fun _ ↦ ω.1 0, rfl⟩, fun j ↦ by
        fin_cases j; simp⟩
    exact ⟨D, Set.countable_range _, hD_sub, by rw [hD_univ, Set.compl_univ, measure_empty]⟩
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_insert_empty_twoSidedSymmCylinder T) hcov hgen ?_
  intro A B hA hB
  rw [probReal_univ]; simp only [mul_one]
  rcases hA with rfl | ⟨N₁, w₁, rfl⟩
  · simp
  rcases hB with rfl | ⟨N₂, w₂, rfl⟩
  · simp
  have hsym_eq : ∀ (K : ℕ) (w : Fin (2 * K + 1) → ι),
      twoSidedSymmCylinder T K w =
        ((⇑σ.symm)^[K]) ⁻¹' (π ⁻¹' oneSidedCylinder T w) := fun K w ↦ by
    ext ω
    simp only [mem_twoSidedSymmCylinder_iff, Set.mem_preimage, mem_oneSidedCylinder_iff,
      twoSidedToOneSided_val_apply, twoSidedMarkovShift_symm_iterate_coe_apply, σ, π]
    exact forall_congr' fun j ↦ by rw [show -(K : ℤ) + (j.1 : ℤ) = (j.1 : ℤ) - (K : ℤ) by omega]
  have hν_val : ∀ (K : ℕ) (w : Fin (2 * K + 1) → ι),
      νHat.real (twoSidedSymmCylinder T K w) = ν.real (oneSidedCylinder T w) := fun K w ↦ by
    have hw_m := measurableSet_oneSidedCylinder T w
    rw [Measure.real, Measure.real, hsym_eq K w,
      (measurePreserving_twoSidedMarkovShift_symm_iterate hmp K).measure_preimage
        (measurable_twoSidedToOneSided T hw_m).nullMeasurableSet,
      ← H.map_twoSidedToOneSided_nuHat,
      Measure.map_apply (measurable_twoSidedToOneSided T) hw_m]
  have hB_shift : (⇑σ)^[N₂] ⁻¹' twoSidedSymmCylinder T N₂ w₂ =
      π ⁻¹' oneSidedCylinder T w₂ := by
    ext ω
    simp only [Set.mem_preimage, mem_twoSidedSymmCylinder_iff, mem_oneSidedCylinder_iff,
      twoSidedMarkovShift_iterate_coe_apply, twoSidedToOneSided_val_apply, σ, π]
    exact forall_congr' fun j ↦ by rw [show -(N₂ : ℤ) + (j.1 : ℤ) + (N₂ : ℤ) = (j.1 : ℤ) by omega]
  have hA_shift : ∀ m : ℕ,
      (⇑σ)^[N₂] ⁻¹' ((⇑σ)^[m + N₁] ⁻¹' twoSidedSymmCylinder T N₁ w₁) =
        π ⁻¹' ((oneSidedMarkovShift T)^[m + N₂] ⁻¹' oneSidedCylinder T w₁) := fun m ↦ by
    ext ω
    simp only [Set.mem_preimage, mem_twoSidedSymmCylinder_iff, mem_oneSidedCylinder_iff,
      twoSidedMarkovShift_iterate_coe_apply, twoSidedToOneSided_val_apply,
      oneSidedMarkovShift_iterate_val_apply, σ, π]
    refine forall_congr' fun j ↦ ?_
    have hidx : -(N₁ : ℤ) + (j.1 : ℤ) + (((m + N₁ : ℕ) : ℤ)) + (N₂ : ℤ) =
        ((j.1 + (m + N₂) : ℕ) : ℤ) := by push_cast; omega
    rw [hidx]
  have hinter_eq : ∀ m : ℕ,
      νHat.real ((⇑σ)^[m + N₁] ⁻¹' twoSidedSymmCylinder T N₁ w₁ ∩
          twoSidedSymmCylinder T N₂ w₂) =
        ν.real ((oneSidedMarkovShift T)^[m + N₂] ⁻¹' oneSidedCylinder T w₁ ∩
          oneSidedCylinder T w₂) := fun m ↦ by
    have hmeas_inter : MeasurableSet
        ((⇑σ)^[m + N₁] ⁻¹' twoSidedSymmCylinder T N₁ w₁ ∩ twoSidedSymmCylinder T N₂ w₂) :=
      (((measurable_twoSidedMarkovShift T).iterate (m + N₁))
        (measurableSet_twoSidedSymmCylinder T N₁ w₁)).inter
        (measurableSet_twoSidedSymmCylinder T N₂ w₂)
    have hmeas_one : MeasurableSet
        ((oneSidedMarkovShift T)^[m + N₂] ⁻¹' oneSidedCylinder T w₁ ∩ oneSidedCylinder T w₂) :=
      (((measurable_oneSidedMarkovShift T).iterate (m + N₂))
        (measurableSet_oneSidedCylinder T w₁)).inter (measurableSet_oneSidedCylinder T w₂)
    rw [Measure.real, Measure.real,
      ← (hmp.iterate N₂).measure_preimage hmeas_inter.nullMeasurableSet,
      Set.preimage_inter, hA_shift m, hB_shift, ← Set.preimage_inter,
      ← H.map_twoSidedToOneSided_nuHat,
      Measure.map_apply (measurable_twoSidedToOneSided T) hmeas_one]
  have h1 := H.isStronglyMixing_nu.tendsto_measureReal_inter
    (measurableSet_oneSidedCylinder T w₁) (measurableSet_oneSidedCylinder T w₂)
  simp only [probReal_univ, mul_one] at h1
  have hidx_atTop : Tendsto (fun n : ℕ ↦ n - N₁ + N₂) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + N₁, fun n hn ↦ by omega⟩
  have hshift_tendsto := h1.comp hidx_atTop
  rw [hν_val N₁ w₁, hν_val N₂ w₂]
  refine hshift_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop N₁] with n hn
  have hsub : n - N₁ + N₁ = n := Nat.sub_add_cancel hn
  simpa only [Function.comp_apply, hsub] using (hinter_eq (n - N₁)).symm

/-- **Ergodicity of the two-sided Gibbs equilibrium measure `νHat`**. -/
theorem ergodic_nuHat : Ergodic ⇑(twoSidedMarkovShift T) νHat :=
  H.isStronglyMixing_nuHat.ergodic

end IsRuelleGibbsEquilibrium

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Period-`2` Non-Mixing Counterexample -/

/-- Negative witness for `Dynamics.IsAdmissibleWord`: the length-`2` word `(1, 1)` is inadmissible
for `GoldenMeanRel`. -/
theorem not_isAdmissibleWord_const_one_goldenMeanRel :
    ¬ IsAdmissibleWord GoldenMeanRel (fun _ : Fin 2 ↦ (1 : Fin 2)) :=
  fun h ↦ h 0 (by norm_num) ⟨rfl, rfl⟩

/-- Full topological support of `bernoulliOneSidedFinTwo` on
`OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem isOpenPosMeasure_bernoulliOneSidedFinTwo :
    Measure.IsOpenPosMeasure bernoulliOneSidedFinTwo :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num)
    (by norm_num)).isOpenPosMeasure_nu isPrimitive_transitionMatrix_fullRel

/-- Strong mixing of `bernoulliOneSidedFinTwo` on `OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem isStronglyMixing_bernoulliOneSidedFinTwo :
    MeasureTheory.IsStronglyMixing (oneSidedMarkovShift (FullRel (Fin 2)))
      bernoulliOneSidedFinTwo :=
  (isRuelleGibbsEquilibrium_bernoulli_fin_two (ρ := 1 / 2) (by norm_num)
    (by norm_num)).isStronglyMixing_nu

/-- Ergodicity of `bernoulliOneSidedFinTwo` on `OneSidedMarkovSpace (FullRel (Fin 2))`. -/
theorem ergodic_bernoulliOneSidedFinTwo :
    Ergodic (oneSidedMarkovShift (FullRel (Fin 2))) bernoulliOneSidedFinTwo :=
  isStronglyMixing_bernoulliOneSidedFinTwo.ergodic

/-- On the non-primitive period-`2` shift `OneSidedMarkovSpace SwapRel`, the uniform invariant
probability measure over its two alternating orbits has full topological support and is ergodic,
yet is **not** strongly mixing, demonstrating sharpness of primitivity for strong mixing. -/
theorem exists_nontrivial_swapRel_ergodic_not_isStronglyMixing :
    ∃ μ : Measure (OneSidedMarkovSpace SwapRel),
      IsProbabilityMeasure μ ∧
      Measure.IsOpenPosMeasure μ ∧
      Ergodic (oneSidedMarkovShift SwapRel) μ ∧
      ¬ MeasureTheory.IsStronglyMixing (oneSidedMarkovShift SwapRel) μ := by
  let x₀ : OneSidedMarkovSpace SwapRel := ⟨fun n ↦ if Even n then 0 else 1, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩
  let x₁ : OneSidedMarkovSpace SwapRel := ⟨fun n ↦ if Even n then 1 else 0, fun n ↦ by
    by_cases hn : Even n <;> simp [hn, Nat.even_add_one]⟩
  have htwo (x : OneSidedMarkovSpace SwapRel) : x = x₀ ∨ x = x₁ := by
    have hstep (a : Fin 2) (h0 : x.1 0 = a) : ∀ n, x.1 n = if Even n then a else 1 - a :=
      fun n ↦ by
        induction n with
        | zero => simpa using h0
        | succ k ih =>
          have hne : x.1 k ≠ x.1 (k + 1) := (swapRel_iff _ _).mp (x.2 k); rw [ih] at hne
          fin_cases a <;> generalize hx : x.1 (k + 1) = b at hne ⊢ <;> fin_cases b <;>
            by_cases hk : Even k <;> simp [hk, Nat.even_add_one] at hne ⊢
    rcases (show x.1 0 = 0 ∨ x.1 0 = 1 by generalize x.1 0 = c; fin_cases c <;> simp) with h0 | h0
    · exact Or.inl (Subtype.ext (funext fun n ↦ by simpa [x₀] using hstep 0 h0 n))
    · exact Or.inr (Subtype.ext (funext fun n ↦ by simpa [x₁] using hstep 1 h0 n))
  have hσ0 : oneSidedMarkovShift SwapRel x₀ = x₁ :=
    (htwo _).resolve_left fun h ↦ by have := congrFun (congrArg Subtype.val h) 0; simp [x₀] at this
  have hσ1 : oneSidedMarkovShift SwapRel x₁ = x₀ :=
    (htwo _).resolve_right fun h ↦ by have := congrFun (congrArg Subtype.val h) 0; simp [x₁] at this
  let μ : Measure (OneSidedMarkovSpace SwapRel) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hopen : Measure.IsOpenPosMeasure μ := ⟨fun U _ ⟨x, hx⟩ ↦ by
    rcases htwo x with rfl | rfl <;> simp [μ, hx]⟩
  have hmp : MeasurePreserving (oneSidedMarkovShift SwapRel) μ μ := by
    refine ⟨measurable_oneSidedMarkovShift SwapRel, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_oneSidedMarkovShift SwapRel) hs]
    by_cases h0 : x₀ ∈ s <;> by_cases h1 : x₁ ∈ s <;> simp [μ, h0, h1, hσ0, hσ1, add_comm]
  have herg : Ergodic (oneSidedMarkovShift SwapRel) μ := by
    refine Ergodic.of_preimage_eq hmp fun s _ hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    have hiff : x₀ ∈ s ↔ x₁ ∈ s :=
      ⟨fun h0 ↦ by have : x₁ ∈ oneSidedMarkovShift SwapRel ⁻¹' s := by simp [hσ1, h0]
                   rwa [hinv] at this,
       fun h1 ↦ by have : x₀ ∈ oneSidedMarkovShift SwapRel ⁻¹' s := by simp [hσ0, h1]
                   rwa [hinv] at this⟩
    by_cases h0 : x₀ ∈ s
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        rcases htwo x with rfl | rfl
        · exact h0
        · exact hiff.mp h0
      exact Or.inr huniv.eventuallyEqSet
    · have hemp : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
        rcases htwo x with rfl | rfl
        · exact h0 hx
        · exact h0 (hiff.mpr hx)
      exact Or.inl hemp.eventuallyEqSet
  have hnot_mix : ¬ MeasureTheory.IsStronglyMixing (oneSidedMarkovShift SwapRel) μ := by
    intro hmix
    let A := oneSidedAtomSet SwapRel (0 : Fin 2)
    have hAm : MeasurableSet A := measurableSet_oneSidedAtomSet SwapRel 0
    have hx0A : x₀ ∈ A := by simp [A, x₀]
    have hx1A : x₁ ∉ A := by simp [A, x₁]
    have hμA : μ.real A = 1 / 2 := by simp [Measure.real, μ, hAm, hx0A, hx1A]
    have hlim := hmix.tendsto_measureReal_inter hAm hAm
    simp only [probReal_univ, mul_one, hμA] at hlim
    have hiter : ∀ k : ℕ,
        ((oneSidedMarkovShift SwapRel)^[2 * k] x₀ = x₀ ∧
          (oneSidedMarkovShift SwapRel)^[2 * k] x₁ = x₁) ∧
        ((oneSidedMarkovShift SwapRel)^[2 * k + 1] x₀ = x₁ ∧
          (oneSidedMarkovShift SwapRel)^[2 * k + 1] x₁ = x₀) := by
      intro k
      induction k with
      | zero => simp [hσ0, hσ1]
      | succ r ih =>
        have he0 : (oneSidedMarkovShift SwapRel)^[2 * (r + 1)] x₀ = x₀ := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Function.iterate_succ_apply',
            ih.2.1, hσ1]
        have he1 : (oneSidedMarkovShift SwapRel)^[2 * (r + 1)] x₁ = x₁ := by
          rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Function.iterate_succ_apply',
            ih.2.2, hσ0]
        exact ⟨⟨he0, he1⟩, by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he0, he1, hσ0, hσ1]
          exact ⟨rfl, rfl⟩⟩
    have heven : ∀ k : ℕ,
        μ.real ((oneSidedMarkovShift SwapRel)^[2 * k] ⁻¹' A ∩ A) = 1 / 2 := fun k ↦ by
      have hset : (oneSidedMarkovShift SwapRel)^[2 * k] ⁻¹' A ∩ A = A := by
        ext x; rcases htwo x with rfl | rfl <;> simp [(hiter k).1, hx0A, hx1A]
      rw [hset, hμA]
    have hmul2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩
    have hsubseq := hlim.comp hmul2
    have hconst : (fun k : ℕ ↦
        μ.real ((oneSidedMarkovShift SwapRel)^[2 * k] ⁻¹' A ∩ A)) = fun _ ↦ (1 / 2 : ℝ) :=
      funext heven
    rw [Function.comp_def, hconst] at hsubseq
    have heq := tendsto_nhds_unique tendsto_const_nhds hsubseq
    norm_num at heq
  exact ⟨μ, hprob, hopen, herg, hnot_mix⟩

end MixingAndErgodicity

end Dynamics
