/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Parametric Rank Stratification and Block-Stack Full-Column-Rank Criterion

Computable polynomial guard deduction (`MvPolynomial.PolyProver`), semialgebraicity of polynomial
guard loci (`MvPolynomial.isSemialgebraic_polyGuard_locus`), constructive fraction-free parametric
row reduction (`Matrix.parametricRank`) partitioning parameter space into disjoint semialgebraic
constant-rank strata, and the exact kernel-range block-stack full-column-rank criterion
(`Matrix.rank_fromRows_eq_iff_rank_mul`) with concrete witnesses over `ℚ`.

## Main declarations

- `MvPolynomial.PolyAtom`, `MvPolynomial.PolyGuard`: atomic polynomial zero/nonzero constraints and
  conjunctive guard lists, with `PolyAtom.eval`, `PolyGuard.eval`, `PolyGuard.locus`, and `_def` /
  `@[simp, grind =]` APIs.
- `MvPolynomial.isSemialgebraic_polyGuard_locus`: over a linearly ordered commutative ring, every
  guard locus `Γ.locus` is semialgebraic (`TauCeti.IsSemialgebraic`).
- `MvPolynomial.PolyProver`: sound boolean guard-deduction interface (`prove`, `refute`,
  `sound_prove`, `sound_refute`, `mem_prove`), with canonical computable instances
  `MvPolynomial.PolyProver.trivial` and `MvPolynomial.PolyProver.basic` (which also evaluates
  constant polynomials `C c`).
- `Matrix.parametricRank`: branch-and-pivot fraction-free row reduction producing a list of pairs
  `(Γ, r)` of polynomial guards and ranks, together with:
  - `Matrix.parametricRank_disjoint_cover`: every parameter point lies in a unique branch locus;
  - `Matrix.parametricRank_exists_mem_locus`, `Matrix.parametricRank_disjoint`: covering and
    pairwise-disjointness projections of the unique-branch partition;
  - `Matrix.parametricRank_rank_eq`: on every branch `(Γ, r)`, `(A.map (eval v)).rank = r` for all
    `v ∈ Γ.locus` over any integral domain;
  - `Matrix.parametricRank_rank_le_min`: every branch rank satisfies `r ≤ min m n`;
  - `Matrix.isSemialgebraic_of_mem_parametricRank`: every branch locus is semialgebraic.
- `Matrix.rank_fromRows_add_rank_eq_card_add_rank_mul`,
  `Matrix.rank_fromRows_eq_card_iff_rank_mul`, `Matrix.rank_fromRows_eq_iff_rank_mul`: exact rank
  defect identity and full-column-rank equivalence `(fromRows J C).rank = n ↔ (J * S).rank = S.rank`
  when `C * S = 0` and `LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin`.
- `Matrix.parametricRank_rat_witness` and `Matrix.exists_fromRows_rank_lt_witness_rat`: concrete
  non-vacuity and sharpness witnesses over `ℚ`.
-/

public section

namespace MvPolynomial

/-! ### 1. Polynomial constraint guards, semialgebraicity, and sound deduction -/

section Guard

variable (σ R : Type*) [CommSemiring R]

/-- An atomic polynomial constraint on `σ → R`, asserting either vanishing (`p = 0`) or
nonvanishing (`p ≠ 0`) of `p : MvPolynomial σ R`. -/
inductive PolyAtom
  /-- Constraint `eval v p = 0`. -/
  | eqZero (p : MvPolynomial σ R)
  /-- Constraint `eval v p ≠ 0`. -/
  | neZero (p : MvPolynomial σ R)
  deriving DecidableEq

/-- A finite conjunctive list of polynomial zero/nonzero constraints on `σ → R`. -/
abbrev PolyGuard := List (PolyAtom σ R)

end Guard

section Eval

variable {σ R : Type*} [CommSemiring R]

/-- Evaluation semantics of a `PolyAtom σ R` at a parameter assignment `v : σ → R`. -/
@[expose] def PolyAtom.eval (a : PolyAtom σ R) (v : σ → R) : Prop :=
  match a with
  | .eqZero p => MvPolynomial.eval v p = 0
  | .neZero p => MvPolynomial.eval v p ≠ 0

/-- Definitional expansion of `PolyAtom.eval`. -/
theorem PolyAtom.eval_def (a : PolyAtom σ R) (v : σ → R) :
    a.eval v = match a with
      | .eqZero p => MvPolynomial.eval v p = 0
      | .neZero p => MvPolynomial.eval v p ≠ 0 := rfl

@[simp, grind =]
theorem PolyAtom.eval_eqZero (p : MvPolynomial σ R) (v : σ → R) :
    (PolyAtom.eqZero p).eval v ↔ MvPolynomial.eval v p = 0 := Iff.rfl

@[simp, grind =]
theorem PolyAtom.eval_neZero (p : MvPolynomial σ R) (v : σ → R) :
    (PolyAtom.neZero p).eval v ↔ MvPolynomial.eval v p ≠ 0 := Iff.rfl

/-- Conjunctive evaluation semantics of a `PolyGuard σ R` at `v : σ → R`. -/
@[expose] def PolyGuard.eval (Γ : PolyGuard σ R) (v : σ → R) : Prop :=
  ∀ a ∈ Γ, a.eval v

/-- Definitional characterization of `PolyGuard.eval`. -/
theorem PolyGuard.eval_def (Γ : PolyGuard σ R) (v : σ → R) :
    Γ.eval v ↔ ∀ a ∈ Γ, a.eval v := Iff.rfl

@[simp]
theorem PolyGuard.eval_nil (v : σ → R) :
    PolyGuard.eval ([] : PolyGuard σ R) v := by
  simp [PolyGuard.eval_def]

@[simp, grind =]
theorem PolyGuard.eval_cons (a : PolyAtom σ R) (Γ : PolyGuard σ R) (v : σ → R) :
    PolyGuard.eval (a :: Γ) v ↔ a.eval v ∧ Γ.eval v := by
  simp [PolyGuard.eval_def]

@[simp, grind =]
theorem PolyGuard.eval_append (Γ₁ Γ₂ : PolyGuard σ R) (v : σ → R) :
    PolyGuard.eval (Γ₁ ++ Γ₂) v ↔ Γ₁.eval v ∧ Γ₂.eval v := by
  simp [PolyGuard.eval_def, or_imp, forall_and]

/-- The solution locus `{v : σ → R | Γ.eval v}` cut out by a polynomial guard `Γ`. -/
@[expose] def PolyGuard.locus (Γ : PolyGuard σ R) : Set (σ → R) :=
  {v | Γ.eval v}

/-- Definitional characterization of `PolyGuard.locus`. -/
theorem PolyGuard.locus_def (Γ : PolyGuard σ R) :
    Γ.locus = {v | Γ.eval v} := rfl

@[simp, grind =]
theorem PolyGuard.mem_locus_iff (Γ : PolyGuard σ R) (v : σ → R) :
    v ∈ Γ.locus ↔ Γ.eval v := Iff.rfl

@[simp]
theorem PolyGuard.locus_nil :
    PolyGuard.locus ([] : PolyGuard σ R) = Set.univ := by
  ext v
  simp

@[simp]
theorem PolyGuard.locus_cons (a : PolyAtom σ R) (Γ : PolyGuard σ R) :
    PolyGuard.locus (a :: Γ) = {v | a.eval v} ∩ Γ.locus := by
  ext v
  simp [Set.mem_ofPred_eq]

@[simp]
theorem PolyGuard.locus_append (Γ₁ Γ₂ : PolyGuard σ R) :
    PolyGuard.locus (Γ₁ ++ Γ₂) = Γ₁.locus ∩ Γ₂.locus := by
  ext v
  simp

end Eval

section Semialgebraic

variable {σ R : Type*} [CommRing R] [LinearOrder R]

private lemma isSemialgebraic_polyAtom_eval (a : PolyAtom σ R) :
    TauCeti.IsSemialgebraic {v : σ → R | a.eval v} := by
  cases a with
  | eqZero p => simpa [PolyAtom.eval_eqZero] using TauCeti.isSemialgebraic_eval_eq_zero p
  | neZero p => simpa [PolyAtom.eval_neZero] using TauCeti.isSemialgebraic_eval_ne_zero p

/-- Over a linearly ordered commutative ring, the locus cut out by any `PolyGuard σ R` is
semialgebraic. -/
theorem isSemialgebraic_polyGuard_locus (Γ : PolyGuard σ R) :
    TauCeti.IsSemialgebraic Γ.locus := by
  induction Γ with
  | nil =>
    rw [PolyGuard.locus_nil]
    exact TauCeti.isSemialgebraic_univ
  | cons a Γ ih =>
    rw [PolyGuard.locus_cons]
    exact (isSemialgebraic_polyAtom_eval a).inter ih

end Semialgebraic

section Prover

/-- Sound boolean deduction oracle for polynomial constraint guards: `prove Γ a` certifies `a`
from `Γ`, `refute Γ` certifies unsatisfiability of `Γ`, and `mem_prove` guarantees every atom
present in `Γ` is proved. -/
structure PolyProver (σ R : Type*) [CommRing R] where
  /-- Decision procedure attempting to certify `a` under guard `Γ`. -/
  prove : PolyGuard σ R → PolyAtom σ R → Bool
  /-- Decision procedure attempting to certify unsatisfiability of `Γ`. -/
  refute : PolyGuard σ R → Bool
  /-- Soundness of `prove`: `prove Γ a = true` implies `a.eval v` whenever `Γ.eval v`. -/
  sound_prove : ∀ Γ a, prove Γ a = true → ∀ v, Γ.eval v → a.eval v
  /-- Soundness of `refute`: `refute Γ = true` implies `Γ.locus` is empty. -/
  sound_refute : ∀ Γ, refute Γ = true → ∀ v, ¬ Γ.eval v
  /-- Completeness on explicit members: every atom in `Γ` is proved. -/
  mem_prove : ∀ Γ a, a ∈ Γ → prove Γ a = true

/-- Canonical computable `PolyProver` checking syntactic membership `a ∈ Γ` and direct syntactic
`eqZero p` / `neZero p` contradictions in `Γ`. -/
@[expose] def PolyProver.trivial {σ R : Type*} [CommRing R] [DecidableEq R] [DecidableEq σ] :
    PolyProver σ R where
  prove Γ a := decide (a ∈ Γ)
  refute Γ := Γ.any fun
    | .eqZero p => decide (PolyAtom.neZero p ∈ Γ)
    | .neZero p => decide (PolyAtom.eqZero p ∈ Γ)
  sound_prove Γ a h v hv := hv a (of_decide_eq_true h)
  sound_refute Γ h v hv := by
    rw [List.any_eq_true] at h
    rcases h with ⟨a, ha, hcontra⟩
    cases a with
    | eqZero p => exact (hv (.neZero p) (of_decide_eq_true hcontra)) (hv (.eqZero p) ha)
    | neZero p => exact (hv (.neZero p) ha) (hv (.eqZero p) (of_decide_eq_true hcontra))
  mem_prove Γ a ha := decide_eq_true ha

@[simp, grind =]
theorem PolyProver.trivial_prove_iff {σ R : Type*} [CommRing R] [DecidableEq R] [DecidableEq σ]
    (Γ : PolyGuard σ R) (a : PolyAtom σ R) :
    (PolyProver.trivial.prove Γ a = true) ↔ a ∈ Γ :=
  decide_eq_true_iff

/-- Characterization of `PolyProver.trivial.refute`: it returns `true` exactly when `Γ` contains
both `eqZero p` and `neZero p` for some polynomial `p`. -/
theorem PolyProver.trivial_refute_iff {σ R : Type*} [CommRing R] [DecidableEq R] [DecidableEq σ]
    (Γ : PolyGuard σ R) :
    (PolyProver.trivial.refute Γ = true) ↔
      ∃ p, PolyAtom.eqZero p ∈ Γ ∧ PolyAtom.neZero p ∈ Γ := by
  simp only [PolyProver.trivial, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hc⟩
    cases a with
    | eqZero p => exact ⟨p, ha, of_decide_eq_true hc⟩
    | neZero p => exact ⟨p, of_decide_eq_true hc, ha⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨.eqZero p, h1, decide_eq_true h2⟩

private lemma eq_C_coeff_zero_of_support_subset {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : ∀ d ∈ p.support, d = 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · have hmem : d ∉ p.support := fun h ↦ hd (hp d h)
    rw [MvPolynomial.notMem_support_iff.mp hmem, MvPolynomial.coeff_C]
    simp [Ne.symm hd]

/-- Canonical computable `PolyProver` extending `PolyProver.trivial` by also certifying
vanishing and nonvanishing of constant polynomials `C c`. -/
@[expose] def PolyProver.basic {σ R : Type*} [CommRing R] [DecidableEq R] [DecidableEq σ] :
    PolyProver σ R where
  prove Γ a := match a with
    | .eqZero p => decide (PolyAtom.eqZero p ∈ Γ) || decide (p.support = ∅)
    | .neZero p => decide (PolyAtom.neZero p ∈ Γ) ||
        (decide (∀ d ∈ p.support, d = 0) && decide (p.coeff 0 ≠ 0))
  refute Γ := Γ.any fun
    | .eqZero p => decide (PolyAtom.neZero p ∈ Γ) ||
        (decide (∀ d ∈ p.support, d = 0) && decide (p.coeff 0 ≠ 0))
    | .neZero p => decide (PolyAtom.eqZero p ∈ Γ) || decide (p.support = ∅)
  sound_prove Γ a h v hv := by
    cases a with
    | eqZero p =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, MvPolynomial.support_eq_empty] at h
      rcases h with hmem | rfl
      · exact hv (.eqZero p) hmem
      · simp [PolyAtom.eval]
    | neZero p =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with hmem | ⟨hsupp, hc⟩
      · exact hv (.neZero p) hmem
      · rw [eq_C_coeff_zero_of_support_subset hsupp]
        simpa [PolyAtom.eval] using hc
  sound_refute Γ h v hv := by
    rw [List.any_eq_true] at h
    rcases h with ⟨a, ha, hcontra⟩
    cases a with
    | eqZero p =>
      have hp : MvPolynomial.eval v p = 0 := hv (.eqZero p) ha
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcontra
      rcases hcontra with hmem | ⟨hsupp, hc⟩
      · exact (hv (.neZero p) hmem) hp
      · rw [eq_C_coeff_zero_of_support_subset hsupp, MvPolynomial.eval_C] at hp
        exact hc hp
    | neZero p =>
      have hp : MvPolynomial.eval v p ≠ 0 := hv (.neZero p) ha
      simp only [Bool.or_eq_true, decide_eq_true_eq, MvPolynomial.support_eq_empty] at hcontra
      rcases hcontra with hmem | rfl
      · exact hp (hv (.eqZero p) hmem)
      · simp at hp
  mem_prove Γ a ha := by
    cases a <;> simp [ha]

@[simp, grind =]
theorem PolyProver.basic_prove_eqZero_iff {σ R : Type*} [CommRing R] [DecidableEq R]
    [DecidableEq σ] (Γ : PolyGuard σ R) (p : MvPolynomial σ R) :
    (PolyProver.basic.prove Γ (.eqZero p) = true) ↔ PolyAtom.eqZero p ∈ Γ ∨ p = 0 := by
  simp [PolyProver.basic, MvPolynomial.support_eq_empty]

@[simp, grind =]
theorem PolyProver.basic_prove_neZero_iff {σ R : Type*} [CommRing R] [DecidableEq R]
    [DecidableEq σ] (Γ : PolyGuard σ R) (p : MvPolynomial σ R) :
    (PolyProver.basic.prove Γ (.neZero p) = true) ↔
      PolyAtom.neZero p ∈ Γ ∨ ∃ c : R, c ≠ 0 ∧ p = MvPolynomial.C c := by
  simp only [PolyProver.basic, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  constructor
  · rintro (hmem | ⟨hsupp, hc⟩)
    · exact Or.inl hmem
    · exact Or.inr ⟨p.coeff 0, hc, eq_C_coeff_zero_of_support_subset hsupp⟩
  · rintro (hmem | ⟨c, hc, rfl⟩)
    · exact Or.inl hmem
    · refine Or.inr ⟨fun d hd ↦ ?_, by simpa using hc⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
      by_contra hd0
      have h0 : (0 : σ →₀ ℕ) = d := by by_contra h; simp [h] at hd
      exact hd0 h0.symm

/-- Specialization of `PolyProver.basic.prove` on vanishing of a constant polynomial `C c`. -/
theorem PolyProver.basic_prove_eqZero_C {σ R : Type*} [CommRing R] [DecidableEq R]
    [DecidableEq σ] (Γ : PolyGuard σ R) (c : R) :
    (PolyProver.basic.prove Γ (.eqZero (MvPolynomial.C c)) = true) ↔
      PolyAtom.eqZero (MvPolynomial.C c) ∈ Γ ∨ c = 0 := by
  simp

/-- Specialization of `PolyProver.basic.prove` on nonvanishing of a constant polynomial `C c`. -/
theorem PolyProver.basic_prove_neZero_C {σ R : Type*} [CommRing R] [DecidableEq R]
    [DecidableEq σ] (Γ : PolyGuard σ R) (c : R) :
    (PolyProver.basic.prove Γ (.neZero (MvPolynomial.C c)) = true) ↔
      PolyAtom.neZero (MvPolynomial.C c) ∈ Γ ∨ c ≠ 0 := by
  rw [PolyProver.basic_prove_neZero_iff]
  constructor
  · rintro (h | ⟨c', hc', hC⟩)
    · exact Or.inl h
    · exact Or.inr ((MvPolynomial.C_injective σ R hC).symm ▸ hc')
  · rintro (h | hc)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩

/-- `PolyProver.basic` strictly refines `PolyProver.trivial`: on the empty guard over `ℚ`,
`basic` proves `C 1 ≠ 0` while `trivial` does not. -/
theorem PolyProver.basic_strictly_stronger_witness :
    PolyProver.basic.prove ([] : PolyGuard Unit ℚ) (.neZero (MvPolynomial.C 1)) = true ∧
      PolyProver.trivial.prove ([] : PolyGuard Unit ℚ) (.neZero (MvPolynomial.C 1)) = false := by
  simp [PolyProver.basic, PolyProver.trivial]

end Prover

end MvPolynomial

namespace Matrix

/-! ### 2. Constructive parametric rank stratification -/

section ParametricRank

open MvPolynomial

private def tailPairs (m n p : ℕ) : List (Fin m × Fin n) :=
  ((List.finRange m).filter fun i ↦ decide (p ≤ i.1)).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (p ≤ j.1)).map fun j ↦ (i, j)

private lemma mem_tailPairs {m n p : ℕ} {i : Fin m} {j : Fin n} :
    (i, j) ∈ tailPairs m n p ↔ p ≤ i.1 ∧ p ≤ j.1 := by
  simp [tailPairs]

private noncomputable def tailNonzeroCount {σ R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) : ℕ :=
  (tailPairs m n p).countP fun ij ↦ (B ij.1 ij.2).support.card != 0

private noncomputable def setZeroAt {σ R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) (MvPolynomial σ R) :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 0 else B r c

private noncomputable def pivotStep {σ R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ)
    (hm : p < m) (hn : p < n) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) (MvPolynomial σ R) :=
  let pIdx : Fin m := ⟨p, hm⟩
  let qIdx : Fin n := ⟨p, hn⟩
  let B₂ := B.submatrix (Equiv.swap pIdx i) (Equiv.swap qIdx j)
  Matrix.of fun r c ↦
    if p < r.1 then B₂ pIdx qIdx * B₂ r c - B₂ r qIdx * B₂ pIdx c else B₂ r c

private lemma countP_le_countP_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, q x = true → p x = true) : l.countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hsub := ih fun y hy ↦ hpq y (by simp [hy])
    by_cases hqx : q x = true
    · have hpx := hpq x (by simp) hqx
      simp [hqx, hpx]; omega
    · simp [hqx]; omega

private lemma countP_lt_of_imp_of_mem {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, q x = true → p x = true)
    {a : α} (ha : a ∈ l) (hpa : p a = true) (hqa : q a = false) :
    l.countP q < l.countP p := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hsub := countP_le_countP_of_imp xs p q fun y hy ↦ hpq y (by simp [hy])
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp [hpa, hqa]; omega
    · have hrec := ih (fun y hy ↦ hpq y (by simp [hy])) hmem
      by_cases hqx : q x = true
      · have hpx := hpq x (by simp) hqx
        simp [hqx, hpx]; omega
      · simp [hqx]; omega

private lemma tailNonzeroCount_setZeroAt_lt {σ R : Type*} [CommRing R] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) {i : Fin m} {j : Fin n}
    (hi : p ≤ i.1) (hj : p ≤ j.1) (hne : B i j ≠ 0) :
    tailNonzeroCount (setZeroAt B i j) p < tailNonzeroCount B p := by
  refine countP_lt_of_imp_of_mem (tailPairs m n p) _ _ ?_
    (mem_tailPairs.mpr ⟨hi, hj⟩) ?_ ?_
  · intro ⟨r, c⟩ _ hq
    by_cases hrc : r = i ∧ c = j
    · simp [setZeroAt, hrc] at hq
    · simpa [setZeroAt, hrc] using hq
  · simpa [MvPolynomial.support_eq_empty] using hne
  · simp [setZeroAt]

private noncomputable def parametricRankAux {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) :
    List (PolyGuard σ R × ℕ) :=
  if prover.refute Γ then []
  else if h : p < m ∧ p < n then
    let cands := tailPairs m n p
    let opt1 := cands.find? fun ij ↦ prover.prove Γ (.neZero (B ij.1 ij.2))
    if h1 : opt1.isSome then
      let ij := opt1.get h1
      parametricRankAux prover Γ (pivotStep B p h.1 h.2 ij.1 ij.2) (p + 1)
    else
      let opt2 := cands.find? fun ij ↦
        (B ij.1 ij.2).support.card != 0 && !prover.prove Γ (.eqZero (B ij.1 ij.2))
      if h2 : opt2.isSome then
        let ij := opt2.get h2
        parametricRankAux prover (.neZero (B ij.1 ij.2) :: Γ)
          (pivotStep B p h.1 h.2 ij.1 ij.2) (p + 1) ++
        parametricRankAux prover (.eqZero (B ij.1 ij.2) :: Γ) (setZeroAt B ij.1 ij.2) p
      else [(Γ, p)]
  else [(Γ, p)]
termination_by (min m n - p, tailNonzeroCount B p)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hsome : opt2 = some (opt2.get h2) := (Option.some_get h2).symm
    have hmem : opt2.get h2 ∈ cands := List.mem_of_find?_eq_some hsome
    have hpred := List.find?_some hsome
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Finset.card_eq_zero,
      MvPolynomial.support_eq_empty] at hpred
    rw [mem_tailPairs] at hmem
    exact Prod.Lex.right _ (tailNonzeroCount_setZeroAt_lt B hmem.1 hmem.2 hpred.1)

/-- Constructive fraction-free parametric rank stratification of `A` with respect to a sound
polynomial guard prover `prover`. Returns a list of pairs `(Γ, r)` partitioning the parameter
space `σ → R` into disjoint polynomial guard loci on which `A.map (MvPolynomial.eval v)` has
constant rank `r`. -/
noncomputable def parametricRank {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) :
    List (PolyGuard σ R × ℕ) :=
  parametricRankAux prover [] A 0

private lemma parametricRankAux_locus_subset {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) :
    ∀ b ∈ parametricRankAux prover Γ B p, b.1.locus ⊆ Γ.locus := by
  fun_induction parametricRankAux prover Γ B p with
  | case1 => simp
  | case2 =>
    rename_i ih
    exact ih
  | case3 =>
    rename_i ih1 ih2
    intro b hb v hv
    rw [List.mem_append] at hb
    rcases hb with hb1 | hb2
    · exact ((PolyGuard.locus_cons _ _).subset (ih1 b hb1 hv)).2
    · exact ((PolyGuard.locus_cons _ _).subset (ih2 b hb2 hv)).2
  | case4 =>
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Set.Subset.rfl
  | case5 =>
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact Set.Subset.rfl

private lemma parametricRankAux_countP_locus {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) (v : σ → R)
    [DecidablePred fun b : PolyGuard σ R × ℕ ↦ v ∈ b.1.locus] :
    (v ∈ Γ.locus →
      (parametricRankAux prover Γ B p).countP (fun b ↦ decide (v ∈ b.1.locus)) = 1) ∧
    (v ∉ Γ.locus →
      (parametricRankAux prover Γ B p).countP (fun b ↦ decide (v ∈ b.1.locus)) = 0) := by
  fun_induction parametricRankAux prover Γ B p with
  | case1 Γ B p href =>
    refine ⟨fun hv ↦ (prover.sound_refute Γ href v hv).elim, fun _ ↦ by simp⟩
  | case2 =>
    rename_i ih
    exact ih
  | case3 =>
    rename_i Γ B p _href _h _cands _opt1 _h1 _opt2 _h2 ij ih1 ih2
    simp only [List.countP_append]
    constructor
    · intro hv
      by_cases hp : MvPolynomial.eval v (B ij.1 ij.2) = 0
      · have h1 : v ∉ PolyGuard.locus (PolyAtom.neZero (B ij.1 ij.2) :: Γ) := by simp [hp]
        have h2 : v ∈ PolyGuard.locus (PolyAtom.eqZero (B ij.1 ij.2) :: Γ) := by simp [hp, hv]
        rw [ih1.2 h1, ih2.1 h2]
      · have h1 : v ∈ PolyGuard.locus (PolyAtom.neZero (B ij.1 ij.2) :: Γ) := by simp [hp, hv]
        have h2 : v ∉ PolyGuard.locus (PolyAtom.eqZero (B ij.1 ij.2) :: Γ) := by simp [hp]
        rw [ih1.1 h1, ih2.2 h2]
    · intro hnv
      have h1 : v ∉ PolyGuard.locus (PolyAtom.neZero (B ij.1 ij.2) :: Γ) := by simp [hnv]
      have h2 : v ∉ PolyGuard.locus (PolyAtom.eqZero (B ij.1 ij.2) :: Γ) := by simp [hnv]
      rw [ih1.2 h1, ih2.2 h2]
  | case4 =>
    rename_i Γ B p _href _h _cands _opt1 _h1 _opt2 _h2
    exact ⟨fun hv ↦ by simp [hv], fun hnv ↦ by simp [hnv]⟩
  | case5 =>
    rename_i Γ B p _href _h
    exact ⟨fun hv ↦ by simp [hv], fun hnv ↦ by simp [hnv]⟩

private lemma existsUnique_fin_of_countP_eq_one {α : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (hc : l.countP (fun x ↦ decide (P x)) = 1) :
    ∃! idx : Fin l.length, P l[idx] := by
  induction l with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.countP_cons] at hc
    by_cases hx : P x
    · simp only [decide_eq_true hx, ↓reduceIte] at hc
      have hzero : xs.countP (fun y ↦ decide (P y)) = 0 := by omega
      have hnot : ∀ y ∈ xs, ¬ P y := by
        intro y hy
        have hfalse := List.countP_eq_zero.mp hzero y hy
        simpa using hfalse
      refine ⟨0, hx, fun j hj ↦ Fin.ext ?_⟩
      by_contra hj0
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hj0)
      exact hnot xs[k] (List.getElem_mem ..) hj
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, add_zero] at hc
      obtain ⟨k, hk, huniq⟩ := ih hc
      refine ⟨k.succ, hk, fun j hj ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (hx hj).elim
      · exact congrArg Fin.succ (huniq j' hj)

/-- **Disjoint cover of parameter space.** Every parameter point `v : σ → R` lies in the locus
`b.1.locus` of a unique branch `b` in `Matrix.parametricRank prover A`. -/
theorem parametricRank_disjoint_cover {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (v : σ → R) :
    ∃! idx : Fin (parametricRank prover A).length, v ∈ (parametricRank prover A)[idx].1.locus := by
  classical
  refine existsUnique_fin_of_countP_eq_one (parametricRank prover A)
    (fun b : PolyGuard σ R × ℕ ↦ v ∈ b.1.locus) ?_
  have hc := (parametricRankAux_countP_locus prover [] A 0 v).1 (by simp)
  simpa [parametricRank] using hc

/-- Every parameter point `v : σ → R` belongs to the locus of at least one branch of
`Matrix.parametricRank prover A`. -/
theorem parametricRank_exists_mem_locus {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (v : σ → R) :
    ∃ b ∈ parametricRank prover A, v ∈ b.1.locus := by
  obtain ⟨idx, hidx, -⟩ := parametricRank_disjoint_cover prover A v
  exact ⟨(parametricRank prover A)[idx], List.getElem_mem .., hidx⟩

/-- Distinct branch indices in `Matrix.parametricRank prover A` have disjoint guard loci. -/
theorem parametricRank_disjoint {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R))
    {i j : Fin (parametricRank prover A).length} {v : σ → R}
    (hi : v ∈ (parametricRank prover A)[i].1.locus)
    (hj : v ∈ (parametricRank prover A)[j].1.locus) : i = j := by
  obtain ⟨k, -, hk⟩ := parametricRank_disjoint_cover prover A v
  exact (hk i hi).trans (hk j hj).symm

private lemma parametricRankAux_rank_le_min {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) (hp : p ≤ min m n) :
    ∀ b ∈ parametricRankAux prover Γ B p, b.2 ≤ min m n := by
  fun_induction parametricRankAux prover Γ B p with
  | case1 => simp
  | case2 =>
    rename_i h _ _ _ _ ih
    exact ih (by omega)
  | case3 =>
    rename_i h _ _ _ _ _ _ ih1 ih2
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb1 | hb2
    · exact ih1 (by omega) b hb1
    · exact ih2 hp b hb2
  | case4 =>
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hp
  | case5 =>
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact hp

/-- Every branch rank emitted by `Matrix.parametricRank prover A` is at most `min m n`. -/
theorem parametricRank_rank_le_min {σ R : Type*} [CommRing R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R))
    {b : PolyGuard σ R × ℕ} (hb : b ∈ parametricRank prover A) :
    b.2 ≤ min m n := by
  unfold parametricRank at hb
  exact parametricRankAux_rank_le_min prover [] A 0 (Nat.zero_le _) b hb

private lemma parametricRankAux_isSemialgebraic {σ R : Type*} [CommRing R] [LinearOrder R]
    {m n : ℕ} (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ)
    (hΓ : TauCeti.IsSemialgebraic Γ.locus)
    {b : PolyGuard σ R × ℕ} (hb : b ∈ parametricRankAux prover Γ B p) :
    TauCeti.IsSemialgebraic b.1.locus := by
  fun_induction parametricRankAux prover Γ B p with
  | case1 => simp at hb
  | case2 =>
    rename_i ih
    exact ih hΓ hb
  | case3 =>
    rename_i _Γ _B _p _href _h _cands _opt1 _h1 _opt2 _h2 _ij ih1 ih2
    rw [List.mem_append] at hb
    rcases hb with hb1 | hb2
    · refine ih1 ?_ hb1
      rw [PolyGuard.locus_cons]
      exact (isSemialgebraic_polyAtom_eval (.neZero _)).inter hΓ
    · refine ih2 ?_ hb2
      rw [PolyGuard.locus_cons]
      exact (isSemialgebraic_polyAtom_eval (.eqZero _)).inter hΓ
  | case4 =>
    simp only [List.mem_singleton] at hb
    subst hb
    exact hΓ
  | case5 =>
    simp only [List.mem_singleton] at hb
    subst hb
    exact hΓ

/-- Every guard locus appearing in `Matrix.parametricRank prover A` is semialgebraic over any
linearly ordered commutative ring `R`. -/
theorem isSemialgebraic_of_mem_parametricRank {σ R : Type*} [CommRing R] [LinearOrder R]
    {m n : ℕ} (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R))
    {b : PolyGuard σ R × ℕ} (hb : b ∈ parametricRank prover A) :
    TauCeti.IsSemialgebraic b.1.locus := by
  unfold parametricRank at hb
  exact parametricRankAux_isSemialgebraic prover [] A 0
    (by rw [PolyGuard.locus_nil]; exact TauCeti.isSemialgebraic_univ) hb

private def PivotEchelonZeros {σ R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) : Prop :=
  ∀ (r : Fin m) (c : Fin n), c.1 < p → c.1 < r.1 → B r c = 0

private lemma pivotEchelonZeros_zero {σ R : Type*} [CommRing R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) : PivotEchelonZeros B 0 :=
  fun _ _ hc ↦ (Nat.not_lt_zero _ hc).elim

private lemma pivotEchelonZeros_setZeroAt {σ R : Type*} [CommRing R] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) {i : Fin m} {j : Fin n}
    (hj : p ≤ j.1) (hB : PivotEchelonZeros B p) :
    PivotEchelonZeros (setZeroAt B i j) p := by
  intro r c hcp hcr
  have hne : c ≠ j := Fin.ne_of_val_ne (by omega)
  simp [setZeroAt, hne, hB r c hcp hcr]

private lemma pivotEchelonZeros_pivotStep {σ R : Type*} [CommRing R] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (hm : p < m) (hn : p < n)
    {i : Fin m} {j : Fin n} (hi : p ≤ i.1) (hj : p ≤ j.1)
    (hB : PivotEchelonZeros B p) :
    PivotEchelonZeros (pivotStep B p hm hn i j) (p + 1) := by
  intro r c hcp hcr
  set pIdx : Fin m := ⟨p, hm⟩
  set qIdx : Fin n := ⟨p, hn⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hcp with hlt | heq
  · have hswap_c : Equiv.swap qIdx j c = c :=
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [qIdx]; omega))
        (Fin.ne_of_val_ne (by omega))
    have hswap_r_ge : ∀ r' : Fin m, p ≤ r'.1 → p ≤ (Equiv.swap pIdx i r').1 := by
      intro r' hr'
      by_cases h1 : r' = pIdx
      · subst h1; simpa using hi
      · by_cases h2 : r' = i
        · subst h2; simp [pIdx]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hr'
    by_cases hrp : p < r.1
    · have hpB2 : B i c = 0 := hB i c hlt (lt_of_lt_of_le hlt hi)
      have hrB2 : B (Equiv.swap pIdx i r) c = 0 :=
        hB (Equiv.swap pIdx i r) c hlt (lt_of_lt_of_le hlt (hswap_r_ge r hrp.le))
      simp only [pivotStep, Matrix.of_apply, hrp, ↓reduceIte, Matrix.submatrix_apply]
      change B (Equiv.swap pIdx i pIdx) (Equiv.swap qIdx j qIdx) *
            B (Equiv.swap pIdx i r) (Equiv.swap qIdx j c) -
          B (Equiv.swap pIdx i r) (Equiv.swap qIdx j qIdx) *
            B (Equiv.swap pIdx i pIdx) (Equiv.swap qIdx j c) = 0
      rw [Equiv.swap_apply_left, hswap_c, hrB2, hpB2]
      ring
    · by_cases hr_eq : r.1 = p
      · have hreq : r = pIdx := Fin.ext hr_eq
        have hpB2 : B i c = 0 := hB i c hlt (lt_of_lt_of_le hlt hi)
        simp only [pivotStep, Matrix.of_apply, hrp, ↓reduceIte, Matrix.submatrix_apply]
        subst hreq
        change B (Equiv.swap pIdx i pIdx) (Equiv.swap qIdx j c) = 0
        rw [Equiv.swap_apply_left, hswap_c, hpB2]
      · have hlt_r : r.1 < p := lt_of_le_of_ne (not_lt.mp hrp) hr_eq
        have hswap_r : Equiv.swap pIdx i r = r :=
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [pIdx]; omega))
            (Fin.ne_of_val_ne (by omega))
        simp only [pivotStep, Matrix.of_apply, hrp, ↓reduceIte, Matrix.submatrix_apply]
        change B (Equiv.swap pIdx i r) (Equiv.swap qIdx j c) = 0
        rw [hswap_r, hswap_c]
        exact hB r c hlt hcr
  · have hc_eq : c = qIdx := Fin.ext heq
    have hrp : p < r.1 := heq ▸ hcr
    subst hc_eq
    simp only [pivotStep, Matrix.of_apply, hrp, ↓reduceIte]
    ring

private lemma pivotStep_diag_lt {σ R : Type*} [CommRing R] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (hm : p < m) (hn : p < n)
    {i : Fin m} {j : Fin n} (hi : p ≤ i.1) (hj : p ≤ j.1)
    {k : ℕ} (hkm : k < m) (hkn : k < n) (hkp : k < p) :
    pivotStep B p hm hn i j ⟨k, hkm⟩ ⟨k, hkn⟩ = B ⟨k, hkm⟩ ⟨k, hkn⟩ := by
  have hswap_r : Equiv.swap ⟨p, hm⟩ i ⟨k, hkm⟩ = ⟨k, hkm⟩ :=
    Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  have hswap_c : Equiv.swap ⟨p, hn⟩ j ⟨k, hkn⟩ = ⟨k, hkn⟩ :=
    Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
  have hnot : ¬ p < (⟨k, hkm⟩ : Fin m).1 := by simp [hkp.not_gt]
  simp only [pivotStep, Matrix.of_apply, hnot, ↓reduceIte, Matrix.submatrix_apply]
  change B (Equiv.swap ⟨p, hm⟩ i ⟨k, hkm⟩) (Equiv.swap ⟨p, hn⟩ j ⟨k, hkn⟩) = _
  rw [hswap_r, hswap_c]

private lemma pivotStep_diag_eq {σ R : Type*} [CommRing R] {m n p : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (hm : p < m) (hn : p < n)
    (i : Fin m) (j : Fin n) :
    pivotStep B p hm hn i j ⟨p, hm⟩ ⟨p, hn⟩ = B i j := by
  simp [pivotStep]

private lemma rank_map_eval_pivotStep {σ R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) {p : ℕ}
    (hm : p < m) (hn : p < n) {i : Fin m} {j : Fin n} (v : σ → R)
    (hpiv : MvPolynomial.eval v (B i j) ≠ 0) :
    ((pivotStep B p hm hn i j).map (MvPolynomial.eval v)).rank =
      (B.map (MvPolynomial.eval v)).rank := by
  let pIdx : Fin m := ⟨p, hm⟩
  let qIdx : Fin n := ⟨p, hn⟩
  let B₂ := B.submatrix (Equiv.swap pIdx i) (Equiv.swap qIdx j)
  let M₂ := B₂.map (MvPolynomial.eval v)
  let c₀ := MvPolynomial.eval v (B i j)
  have hc₀ : c₀ ≠ 0 := hpiv
  have hB2_pq : B₂ pIdx qIdx = B i j := by simp [B₂]
  have hM2_pq : M₂ pIdx qIdx = c₀ := by simp [M₂, hB2_pq, c₀]
  let E : Matrix (Fin m) (Fin m) R := Matrix.of fun r s ↦
    if p < r.1 then (if s = r then c₀ else if s = pIdx then -M₂ r qIdx else 0)
    else (if s = r then 1 else 0)
  have hE_lower : E.IsLowerTriangular := by
    intro r s hrs
    have hrs' : r < s := OrderDual.toDual_lt_toDual.mp hrs
    simp only [E, Matrix.of_apply]
    by_cases h1 : p < r.1
    · have h2 : s ≠ r := hrs'.ne'
      have h3 : s ≠ pIdx := fun hs ↦ hrs'.not_gt (hs ▸ Fin.mk_lt_mk.mpr h1)
      simp [h1, h2, h3]
    · have h2 : s ≠ r := hrs'.ne'
      simp [h1, h2]
  have hE_diag : ∀ r, E.diag r ≠ 0 := by
    intro r
    simp only [Matrix.diag_apply, E, Matrix.of_apply]
    split_ifs
    · exact hc₀
    · exact one_ne_zero
  have hmul : (pivotStep B p hm hn i j).map (MvPolynomial.eval v) = E * M₂ := by
    ext r c
    simp only [Matrix.map_apply, pivotStep, Matrix.of_apply, Matrix.mul_apply, E]
    by_cases hrp : p < r.1
    · simp only [hrp, ↓reduceIte, map_sub, map_mul]
      have hrp_ne : pIdx ≠ r := Fin.ne_of_val_ne (by dsimp [pIdx]; omega)
      rw [Finset.sum_eq_add pIdx r hrp_ne]
      · simp only [hrp_ne, ↓reduceIte, neg_mul, M₂, B₂, Matrix.map_apply,
          Matrix.submatrix_apply, Equiv.swap_apply_left]
        change MvPolynomial.eval v (B i j) *
              MvPolynomial.eval v (B (Equiv.swap pIdx i r) (Equiv.swap qIdx j c)) -
            MvPolynomial.eval v (B (Equiv.swap pIdx i r) j) *
              MvPolynomial.eval v (B i (Equiv.swap qIdx j c)) =
          -(MvPolynomial.eval v (B (Equiv.swap pIdx i r) j) *
              MvPolynomial.eval v (B i (Equiv.swap qIdx j c))) +
            c₀ * MvPolynomial.eval v (B (Equiv.swap pIdx i r) (Equiv.swap qIdx j c))
        dsimp [c₀]; ring
      · intro s _ ⟨hs1, hs2⟩
        simp [hs1, hs2]
      · intro hp_nmem; exact (hp_nmem (Finset.mem_univ pIdx)).elim
      · intro hr_nmem; exact (hr_nmem (Finset.mem_univ r)).elim
    · simp only [hrp, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
      rfl
  rw [hmul, Matrix.rank_mul_eq_right_of_isLowerTriangular E M₂ hE_lower hE_diag]
  change ((B.map (MvPolynomial.eval v)).submatrix (Equiv.swap pIdx i) (Equiv.swap qIdx j)).rank = _
  exact Matrix.rank_submatrix _ _ _

private lemma rank_map_eval_eq_of_pivotEchelonZeros {σ R : Type*} [CommRing R] [IsDomain R]
    {m n p : ℕ} (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (hp : p ≤ min m n)
    (v : σ → R) (hzero : PivotEchelonZeros B p)
    (hdiag : ∀ k (hkm : k < m) (hkn : k < n), k < p →
      MvPolynomial.eval v (B ⟨k, hkm⟩ ⟨k, hkn⟩) ≠ 0)
    (htail : ∀ (r : Fin m) (c : Fin n), p ≤ r.1 → p ≤ c.1 → MvPolynomial.eval v (B r c) = 0) :
    (B.map (MvPolynomial.eval v)).rank = p := by
  have hpm : p ≤ m := le_trans hp (min_le_left _ _)
  have hpn : p ≤ n := le_trans hp (min_le_right _ _)
  let M := B.map (MvPolynomial.eval v)
  let rEmb : Fin p → Fin m := Fin.castLE hpm
  let cEmb : Fin p → Fin n := Fin.castLE hpn
  let T : Matrix (Fin p) (Fin p) R := M.submatrix rEmb cEmb
  have hT_upper : T.IsUpperTriangular := by
    intro a b hab
    change M (rEmb a) (cEmb b) = 0
    have hbc : (cEmb b).1 < p := b.isLt
    have hba : (cEmb b).1 < (rEmb a).1 := hab
    simp [M, hzero (rEmb a) (cEmb b) hbc hba]
  have hT_diag : ∀ k : Fin p, T.diag k ≠ 0 := fun k ↦ by
    change M (rEmb k) (cEmb k) ≠ 0
    exact hdiag k.1 (lt_of_lt_of_le k.isLt hpm) (lt_of_lt_of_le k.isLt hpn) k.isLt
  have hT_det : T.det ≠ 0 := hT_upper.det_ne_zero_iff.mpr hT_diag
  have hle_p : p ≤ M.rank := by
    calc p = Fintype.card (Fin p) := (Fintype.card_fin p).symm
      _ = T.rank := (Matrix.rank_of_det_ne_zero hT_det).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M rEmb cEmb
  let s : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.1 < p
  have hsupp : Function.support M.row ⊆ s := by
    intro r hr
    by_contra hns
    have hrp : p ≤ r.1 := by simpa [s] using hns
    apply hr
    ext c
    by_cases hcp : c.1 < p
    · have h0 : B r c = 0 := hzero r c hcp (lt_of_lt_of_le hcp hrp)
      simp [M, h0]
    · exact htail r c hrp (not_lt.mp hcp)
  have hcard : s.card ≤ p := by
    have hinj : ∀ r ∈ s, r.1 < p := fun r hr ↦ (Finset.mem_filter.mp hr).2
    have hmap : s ⊆ Finset.image rEmb Finset.univ := by
      intro r hr
      refine Finset.mem_image.mpr ⟨⟨r.1, hinj r hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
    calc s.card ≤ (Finset.image rEmb Finset.univ).card := Finset.card_le_card hmap
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := Fintype.card_fin p
  have hge_p : M.rank ≤ p := (Matrix.rank_le_card_of_support_subset M s hsupp).trans hcard
  exact le_antisymm hge_p hle_p

private lemma parametricRankAux_rank_eq {σ R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (prover : PolyProver σ R) (Γ : PolyGuard σ R)
    (B : Matrix (Fin m) (Fin n) (MvPolynomial σ R)) (p : ℕ) (hp : p ≤ min m n)
    (v : σ → R) (hzero : PivotEchelonZeros B p)
    (hdiag : ∀ k (hkm : k < m) (hkn : k < n), k < p →
      MvPolynomial.eval v (B ⟨k, hkm⟩ ⟨k, hkn⟩) ≠ 0) :
    ∀ b ∈ parametricRankAux prover Γ B p, v ∈ b.1.locus →
      (B.map (MvPolynomial.eval v)).rank = b.2 := by
  fun_induction parametricRankAux prover Γ B p with
  | case1 => simp
  | case2 =>
    rename_i Γ B p _href h cands opt1 h1 ij ih
    intro b hb hv
    have hsome : opt1 = some ij := (Option.some_get h1).symm
    have hmem : p ≤ ij.1.1 ∧ p ≤ ij.2.1 :=
      mem_tailPairs.mp (List.mem_of_find?_eq_some hsome)
    have hprove : prover.prove Γ (.neZero (B ij.1 ij.2)) = true := by
      simpa using List.find?_some hsome
    have hvΓ : v ∈ Γ.locus := parametricRankAux_locus_subset prover Γ _ (p + 1) b hb hv
    have hpiv : MvPolynomial.eval v (B ij.1 ij.2) ≠ 0 :=
      prover.sound_prove Γ _ hprove v hvΓ
    have hzero' : PivotEchelonZeros (pivotStep B p h.1 h.2 ij.1 ij.2) (p + 1) :=
      pivotEchelonZeros_pivotStep B h.1 h.2 hmem.1 hmem.2 hzero
    have hdiag' : ∀ k (hkm : k < m) (hkn : k < n), k < p + 1 →
        MvPolynomial.eval v (pivotStep B p h.1 h.2 ij.1 ij.2 ⟨k, hkm⟩ ⟨k, hkn⟩) ≠ 0 := by
      intro k hkm hkn hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · rw [pivotStep_diag_lt B h.1 h.2 hmem.1 hmem.2 hkm hkn hlt]
        exact hdiag k hkm hkn hlt
      · rw [pivotStep_diag_eq]
        exact hpiv
    rw [← rank_map_eval_pivotStep B h.1 h.2 v hpiv]
    exact ih (by omega) hzero' hdiag' b hb hv
  | case3 =>
    rename_i Γ B p _href h cands _opt1 _h1 opt2 h2 ij ih1 ih2
    intro b hb hv
    have hsome : opt2 = some ij := (Option.some_get h2).symm
    have hmem : p ≤ ij.1.1 ∧ p ≤ ij.2.1 :=
      mem_tailPairs.mp (List.mem_of_find?_eq_some hsome)
    rw [List.mem_append] at hb
    rcases hb with hb1 | hb2
    · have hv_ne : v ∈ PolyGuard.locus (PolyAtom.neZero (B ij.1 ij.2) :: Γ) :=
        parametricRankAux_locus_subset prover _ _ (p + 1) b hb1 hv
      have hpiv : MvPolynomial.eval v (B ij.1 ij.2) ≠ 0 :=
        ((PolyGuard.eval_cons _ _ _).mp hv_ne).1
      have hzero' : PivotEchelonZeros (pivotStep B p h.1 h.2 ij.1 ij.2) (p + 1) :=
        pivotEchelonZeros_pivotStep B h.1 h.2 hmem.1 hmem.2 hzero
      have hdiag' : ∀ k (hkm : k < m) (hkn : k < n), k < p + 1 →
          MvPolynomial.eval v (pivotStep B p h.1 h.2 ij.1 ij.2 ⟨k, hkm⟩ ⟨k, hkn⟩) ≠ 0 := by
        intro k hkm hkn hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [pivotStep_diag_lt B h.1 h.2 hmem.1 hmem.2 hkm hkn hlt]
          exact hdiag k hkm hkn hlt
        · rw [pivotStep_diag_eq]
          exact hpiv
      rw [← rank_map_eval_pivotStep B h.1 h.2 v hpiv]
      exact ih1 (by omega) hzero' hdiag' b hb1 hv
    · have hv_eq : v ∈ PolyGuard.locus (PolyAtom.eqZero (B ij.1 ij.2) :: Γ) :=
        parametricRankAux_locus_subset prover _ _ p b hb2 hv
      have h0 : MvPolynomial.eval v (B ij.1 ij.2) = 0 :=
        ((PolyGuard.eval_cons _ _ _).mp hv_eq).1
      have hzero' : PivotEchelonZeros (setZeroAt B ij.1 ij.2) p :=
        pivotEchelonZeros_setZeroAt B hmem.2 hzero
      have hdiag' : ∀ k (hkm : k < m) (hkn : k < n), k < p →
          MvPolynomial.eval v (setZeroAt B ij.1 ij.2 ⟨k, hkm⟩ ⟨k, hkn⟩) ≠ 0 := by
        intro k hkm hkn hk
        have hne : (⟨k, hkm⟩ : Fin m) ≠ ij.1 := Fin.ne_of_val_ne (by dsimp; omega)
        simpa [setZeroAt, hne] using hdiag k hkm hkn hk
      have hmap : (setZeroAt B ij.1 ij.2).map (MvPolynomial.eval v) =
          B.map (MvPolynomial.eval v) := by
        ext r c
        by_cases hrc : r = ij.1 ∧ c = ij.2
        · simp [setZeroAt, hrc, h0]
        · simp [setZeroAt, hrc]
      rw [← hmap]
      exact ih2 hp hzero' hdiag' b hb2 hv
  | case4 =>
    rename_i Γ B p _href h cands _opt1 _h1 opt2 h2
    intro b hb hv
    simp only [List.mem_singleton] at hb
    subst hb
    have hnone2 : opt2 = none := Option.not_isSome_iff_eq_none.mp h2
    refine rank_map_eval_eq_of_pivotEchelonZeros B hp v hzero hdiag fun r c hr hc ↦ ?_
    have hfalse := List.find?_eq_none.mp hnone2 (r, c) (mem_tailPairs.mpr ⟨hr, hc⟩)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Finset.card_eq_zero,
      MvPolynomial.support_eq_empty, Bool.not_eq_true'] at hfalse
    by_cases hB0 : B r c = 0
    · simp [hB0]
    · have hprove : prover.prove Γ (.eqZero (B r c)) = true := by
        by_contra hnp
        have hpf : prover.prove Γ (.eqZero (B r c)) = false := Bool.eq_false_iff.mpr hnp
        exact hfalse ⟨hB0, hpf⟩
      exact prover.sound_prove Γ (.eqZero (B r c)) hprove v hv
  | case5 =>
    rename_i Γ B p _href h
    intro b hb hv
    simp only [List.mem_singleton] at hb
    subst hb
    refine rank_map_eval_eq_of_pivotEchelonZeros B hp v hzero hdiag fun r c hr hc ↦ ?_
    exfalso
    exact h ⟨lt_of_le_of_lt hr r.isLt, lt_of_le_of_lt hc c.isLt⟩

/-- **Rank invariance on every stratum.** Over any integral domain `R`, on every branch `b` in
`Matrix.parametricRank prover A`, the specialized matrix `A.map (MvPolynomial.eval v)` has rank
equal to `b.2` for all `v ∈ b.1.locus`. -/
theorem parametricRank_rank_eq {σ R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (prover : PolyProver σ R) (A : Matrix (Fin m) (Fin n) (MvPolynomial σ R))
    {b : PolyGuard σ R × ℕ} (hb : b ∈ parametricRank prover A) {v : σ → R} (hv : v ∈ b.1.locus) :
    (A.map (MvPolynomial.eval v)).rank = b.2 := by
  unfold parametricRank at hb
  exact parametricRankAux_rank_eq prover [] A 0 (Nat.zero_le _) v
    (pivotEchelonZeros_zero A) (fun _ _ _ hk ↦ (Nat.not_lt_zero _ hk).elim) b hb hv

end ParametricRank

/-! ### 3. Block-stack full-column-rank criterion -/

section BlockStackRank

open Module

/-- **Exact rank defect identity for stacked matrices under kernel-range matching.** Let `F` be a
field and `J : Matrix m₁ n F`, `C : Matrix m₂ n F`, `S : Matrix n r F` satisfy `C * S = 0` and
`LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin`. Then
`(fromRows J C).rank + S.rank = Fintype.card n + (J * S).rank`. -/
theorem rank_fromRows_add_rank_eq_card_add_rank_mul {F m₁ m₂ n r : Type*} [Field F]
    [Fintype n] [Fintype r] (J : Matrix m₁ n F) (C : Matrix m₂ n F) (S : Matrix n r F)
    (hCS : C * S = 0) (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin) :
    (fromRows J C).rank + S.rank = Fintype.card n + (J * S).rank := by
  have hker_eq : LinearMap.ker C.mulVecLin = LinearMap.range S.mulVecLin := by
    refine le_antisymm hker ?_
    rintro _ ⟨y, rfl⟩
    simp [LinearMap.mem_ker, Matrix.mulVec_mulVec, hCS]
  let W := LinearMap.range S.mulVecLin
  let f : W →ₗ[F] (m₁ → F) := J.mulVecLin.domRestrict W
  have hrange : LinearMap.range f = LinearMap.range (J * S).mulVecLin := by
    ext x
    simp only [f, W, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, by simp [Matrix.mulVec_mulVec]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨S *ᵥ y, ⟨y, rfl⟩, by simp [Matrix.mulVec_mulVec]⟩
  have hker_iso : LinearMap.ker (fromRows J C).mulVecLin =
      Submodule.map W.subtype (LinearMap.ker f) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
      Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, W]
    constructor
    · intro hv
      have hvJ : J *ᵥ v = 0 := congrArg (fun g ↦ g ∘ Sum.inl) hv
      have hvC : C *ᵥ v = 0 := congrArg (fun g ↦ g ∘ Sum.inr) hv
      have hvW : v ∈ W := hker (by simpa [LinearMap.mem_ker] using hvC)
      exact ⟨v, hvW, hvJ, rfl⟩
    · rintro ⟨w, hwW, hwJ, rfl⟩
      have hwC : C *ᵥ w = 0 := by
        have hwker : w ∈ LinearMap.ker C.mulVecLin := hker_eq.symm ▸ hwW
        simpa [LinearMap.mem_ker] using hwker
      change Sum.elim (J *ᵥ w) (C *ᵥ w) = 0
      rw [hwC]
      ext (i | i)
      · exact congrFun hwJ i
      · rfl
  have hfin_ker : Module.finrank F (LinearMap.ker (fromRows J C).mulVecLin) =
      Module.finrank F (LinearMap.ker f) := by
    rw [hker_iso]
    exact (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq.symm
  have hdim_stack := (fromRows J C).mulVecLin.finrank_range_add_finrank_ker
  have hdim_f := f.finrank_range_add_finrank_ker
  have hcard : Module.finrank F (n → F) = Fintype.card n := by simp
  have hrank_stack : (fromRows J C).rank =
      Module.finrank F (LinearMap.range (fromRows J C).mulVecLin) := rfl
  have hrank_S : S.rank = Module.finrank F W := rfl
  have hrank_JS : (J * S).rank = Module.finrank F (LinearMap.range f) := by
    rw [Matrix.rank, hrange]
  omega

/-- **Block-stack full-column-rank criterion (general index types).** Over a field `F`, if
`C * S = 0` and `LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin`, then the vertically
stacked matrix `fromRows J C` has full column rank `Fintype.card n` if and only if
`(J * S).rank = S.rank`. -/
theorem rank_fromRows_eq_card_iff_rank_mul {F m₁ m₂ n r : Type*} [Field F]
    [Fintype n] [Fintype r] (J : Matrix m₁ n F) (C : Matrix m₂ n F) (S : Matrix n r F)
    (hCS : C * S = 0) (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin) :
    (fromRows J C).rank = Fintype.card n ↔ (J * S).rank = S.rank := by
  have hid := rank_fromRows_add_rank_eq_card_add_rank_mul J C S hCS hker
  omega

/-- **Block-stack full-column-rank criterion.** Over a field `F`, for
`J : Matrix (Fin k) (Fin n) F`, `S : Matrix (Fin n) (Fin r) F`, and
`C : Matrix (Fin s) (Fin n) F` with `C * S = 0` and
`LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin` (equivalently
`LinearMap.ker C.mulVecLin = LinearMap.range S.mulVecLin`), the stacked matrix
`fromRows J C` (definitionally `Matrix.of (Sum.elim J C)`) has full column rank `n` if and only
if `(J * S).rank = S.rank`. -/
theorem rank_fromRows_eq_iff_rank_mul {F : Type*} [Field F] {k n r s : ℕ}
    (J : Matrix (Fin k) (Fin n) F) (S : Matrix (Fin n) (Fin r) F)
    (C : Matrix (Fin s) (Fin n) F) (hCS : C * S = 0)
    (hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin) :
    (fromRows J C).rank = n ↔ (J * S).rank = S.rank := by
  simpa only [Fintype.card_fin] using rank_fromRows_eq_card_iff_rank_mul J C S hCS hker

end BlockStackRank

/-! ### 4. Concrete witnesses over `ℚ` -/

section Witnesses

open MvPolynomial

/-- Non-vacuity witness for `Matrix.parametricRank` over `ℚ`: on the `2 × 2` parametric matrix
`![![X (), 1], ![1, X ()]]` with `PolyProver.basic`, parametric reduction pivots immediately on
the constant entry `1`, branches once on `1 - X () * X ()`, produces two semialgebraic constant-rank
strata of ranks `2` and `1`, and matches specialized ranks at `v () = 0` (rank `2`) and
`v () = 1` (rank `1`). -/
theorem parametricRank_rat_witness :
    let A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ) :=
      Matrix.of ![![X (), 1], ![1, X ()]]
    let p₀ : MvPolynomial Unit ℚ := 1 - X () * X ()
    let strata := parametricRank PolyProver.basic A
    strata = [([.neZero p₀], 2), ([.eqZero p₀], 1)] ∧
      (∀ b ∈ strata, TauCeti.IsSemialgebraic b.1.locus) ∧
      (A.map (eval (fun _ ↦ (0 : ℚ)))).rank = 2 ∧
      (A.map (eval (fun _ ↦ (1 : ℚ)))).rank = 1 := by
  let A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ) :=
    Matrix.of ![![X (), 1], ![1, X ()]]
  let p₀ : MvPolynomial Unit ℚ := 1 - X () * X ()
  have hnot_cX : ¬ (∀ d ∈ (X () : MvPolynomial Unit ℚ).support, d = 0) := by
    intro h
    have hmem : Finsupp.single () 1 ∈ (X () : MvPolynomial Unit ℚ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_same]
      exact one_ne_zero
    have h1 := h (Finsupp.single () 1) hmem
    have h0 := Finsupp.ext_iff.mp h1 ()
    simp at h0
  have hp0_ne : p₀ ≠ 0 := by
    intro h
    have hev := congrArg (MvPolynomial.eval (fun _ : Unit ↦ (0 : ℚ))) h
    simp [p₀] at hev
  have hnot_cp0 : ¬ (∀ d ∈ p₀.support, d = 0) := by
    intro h
    have hev0 := eq_C_coeff_zero_of_support_subset h
    have h0 : (1 : ℚ) = p₀.coeff 0 := by
      simpa [p₀] using congrArg (MvPolynomial.eval (fun _ : Unit ↦ (0 : ℚ))) hev0
    have h1 : (0 : ℚ) = p₀.coeff 0 := by
      simpa [p₀] using congrArg (MvPolynomial.eval (fun _ : Unit ↦ (1 : ℚ))) hev0
    exact one_ne_zero (h0.trans h1.symm)
  have hprove_X : PolyProver.basic.prove ([] : PolyGuard Unit ℚ) (.neZero (X ())) = false := by
    rw [PolyProver.basic]
    simp [decide_eq_false hnot_cX]
  have hprove_one :
      PolyProver.basic.prove ([] : PolyGuard Unit ℚ)
        (.neZero (1 : MvPolynomial Unit ℚ)) = true := by
    simpa using (PolyProver.basic_prove_neZero_C ([] : PolyGuard Unit ℚ) (1 : ℚ)).mpr
      (Or.inr one_ne_zero)
  have hstep0 : pivotStep A 0 (by decide) (by decide) 0 1 =
      Matrix.of ![![1, X ()], ![0, p₀]] := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [pivotStep, A, p₀, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hp0_prove_ne : PolyProver.basic.prove ([] : PolyGuard Unit ℚ) (.neZero p₀) = false := by
    rw [PolyProver.basic]
    simp [decide_eq_false hnot_cp0]
  have hp0_prove_eq : PolyProver.basic.prove ([] : PolyGuard Unit ℚ) (.eqZero p₀) = false := by
    simp [PolyProver.basic, MvPolynomial.support_eq_empty, hp0_ne]
  have href_nil : PolyProver.basic.refute ([] : PolyGuard Unit ℚ) = false := by
    simp [PolyProver.basic]
  have href_ne : PolyProver.basic.refute [.neZero p₀] = false := by
    simp [PolyProver.basic, MvPolynomial.support_eq_empty, hp0_ne]
  have href_eq : PolyProver.basic.refute [.eqZero p₀] = false := by
    rw [PolyProver.basic]
    simp [decide_eq_false hnot_cp0]
  have hstrata : parametricRank PolyProver.basic A =
      [([.neZero p₀], 2), ([.eqZero p₀], 1)] := by
    rw [parametricRank]
    conv_lhs =>
      unfold parametricRankAux
      simp only [href_nil, Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self, Nat.zero_lt_succ,
        and_self, tailPairs]
    have hopt1_0 : ([((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)].find? fun ij ↦
        PolyProver.basic.prove [] (.neZero (A ij.1 ij.2))) = some (0, 1) := by
      simp [A, hprove_X, hprove_one]
    have hcands0 : ((List.finRange 2).filter fun i ↦ decide (0 ≤ i.1)).flatMap (fun i ↦
        ((List.finRange 2).filter fun j ↦ decide (0 ≤ j.1)).map fun j ↦ (i, j)) =
        [((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0), (1, 1)] := by decide
    let B₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ) := Matrix.of ![![1, X ()], ![0, p₀]]
    let B₂ : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ) := Matrix.of ![![1, X ()], ![0, 0]]
    have hstep0' : pivotStep A 0 (by decide) (by decide) 0 1 = B₁ := hstep0
    simp only [hcands0, hopt1_0, Option.isSome_some, ↓reduceDIte, Option.get_some, hstep0',
      Nat.zero_add]
    conv_lhs =>
      unfold parametricRankAux
      simp only [href_nil, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) < 2 ∧ (1 : ℕ) < 2 from ⟨by decide, by decide⟩, tailPairs]
    have hcands1 : ((List.finRange 2).filter fun i ↦ decide (1 ≤ i.1)).flatMap (fun i ↦
        ((List.finRange 2).filter fun j ↦ decide (1 ≤ j.1)).map fun j ↦ (i, j)) =
        [((1 : Fin 2), (1 : Fin 2))] := by decide
    have hopt1_1 : ([((1 : Fin 2), (1 : Fin 2))].find? fun ij ↦
        PolyProver.basic.prove [] (.neZero (B₁ ij.1 ij.2))) = none := by
      simp [B₁, hp0_prove_ne]
    have hopt2_1 : ([((1 : Fin 2), (1 : Fin 2))].find? fun ij ↦
        ((B₁ ij.1 ij.2).support.card != 0 &&
          !PolyProver.basic.prove [] (.eqZero (B₁ ij.1 ij.2)))) = some (1, 1) := by
      simp [B₁, MvPolynomial.support_eq_empty, hp0_ne, hp0_prove_eq]
    simp only [hcands1, hopt1_1, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte,
      hopt2_1, Option.isSome_some, Option.get_some, show B₁ 1 1 = p₀ from rfl,
      show (1 : ℕ) + 1 = 2 from rfl]
    have hleft : parametricRankAux PolyProver.basic [.neZero p₀]
        (pivotStep B₁ 1 (by decide) (by decide) 1 1) 2 = [([.neZero p₀], 2)] := by
      unfold parametricRankAux
      simp [href_ne]
    have hset0 : setZeroAt B₁ 1 1 = B₂ := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [setZeroAt, B₁, B₂]
    have hright : parametricRankAux PolyProver.basic [.eqZero p₀]
        (setZeroAt B₁ 1 1) 1 = [([.eqZero p₀], 1)] := by
      rw [hset0]
      unfold parametricRankAux
      simp only [href_eq, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) < 2 ∧ (1 : ℕ) < 2 from ⟨by decide, by decide⟩, tailPairs, hcands1]
      have ha : ([((1 : Fin 2), (1 : Fin 2))].find? fun ij ↦
          PolyProver.basic.prove [.eqZero p₀] (.neZero (B₂ ij.1 ij.2))) = none := by
        simp [B₂, PolyProver.basic]
      have hb : ([((1 : Fin 2), (1 : Fin 2))].find? fun ij ↦
          ((B₂ ij.1 ij.2).support.card != 0 &&
            !PolyProver.basic.prove [.eqZero p₀] (.eqZero (B₂ ij.1 ij.2)))) = none := by
        simp [B₂]
      simp [ha, hb]
    simp only [and_self, ↓reduceDIte, hleft, hright]
    rfl
  refine ⟨hstrata, fun b hb ↦ isSemialgebraic_of_mem_parametricRank PolyProver.basic A hb, ?_, ?_⟩
  · have hb0 : ([.neZero p₀], 2) ∈ parametricRank PolyProver.basic A := by
      rw [hstrata]; simp
    have hv0 : (fun _ : Unit ↦ (0 : ℚ)) ∈ PolyGuard.locus [.neZero p₀] := by
      simp [p₀]
    exact parametricRank_rank_eq PolyProver.basic A hb0 hv0
  · have hb1 : ([.eqZero p₀], 1) ∈ parametricRank PolyProver.basic A := by
      rw [hstrata]; simp
    have hv1 : (fun _ : Unit ↦ (1 : ℚ)) ∈ PolyGuard.locus [.eqZero p₀] := by
      simp [p₀]
    exact parametricRank_rank_eq PolyProver.basic A hb1 hv1

/-- Sharpness witness over `ℚ` showing that `J.rank = S.rank` together with every row of `J * S`
being nonzero does not imply full column rank `(fromRows J C).rank = 3` (even when `C * S = 0` and
`LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin`). Here `J` is `3 × 3` of rank `2`, `S` is
`3 × 2` of rank `2`, `C` is `1 × 3` of rank `1`, every row of `J * S` is `![1, 1] ≠ 0`, yet
`(J * S).rank = 1 < 2 = S.rank` and `(fromRows J C).rank = 2 ≠ 3`. -/
theorem exists_fromRows_rank_lt_witness_rat :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℚ) (S : Matrix (Fin 3) (Fin 2) ℚ)
      (C : Matrix (Fin 1) (Fin 3) ℚ),
      C * S = 0 ∧
      LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin ∧
      J.rank = S.rank ∧
      (∀ i : Fin 3, (J * S) i ≠ 0) ∧
      (Matrix.of (Sum.elim J C)).rank ≠ 3 := by
  let J : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 1, 0], ![1, 1, 0], ![1, 1, 1]]
  let S : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let C : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![0, 0, 1]]
  have hCS : C * S = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [C, S, Matrix.mul_apply, Fin.sum_univ_three]
  have hker : LinearMap.ker C.mulVecLin ≤ LinearMap.range S.mulVecLin := by
    intro v hv
    have hv2 : v 2 = 0 := by
      simpa [C, LinearMap.mem_ker, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv
    refine ⟨![v 0, v 1], ?_⟩
    ext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv2]
  have hS_rank : S.rank = 2 := by
    refine le_antisymm (by simpa using S.rank_le_card_width) ?_
    have hsub : S.submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3) id = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℚ).rank := by simp
      _ = (S.submatrix (Fin.castLE (by decide) : Fin 2 → Fin 3) id).rank := by rw [hsub]
      _ ≤ S.rank := Matrix.rank_submatrix_le _ _ _
  have hJ_rank : J.rank = 2 := by
    let L : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 0], ![1, 1]]
    let R : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 1, 0], ![0, 0, 1]]
    have hfac : J = L * R := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, L, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hle : J.rank ≤ 2 := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
    have hsub : (J.submatrix (![0, 2] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3)).det ≠ 0 := by
      rw [Matrix.det_fin_two]; norm_num [J]
    have hge : 2 ≤ J.rank := by
      calc 2 = Fintype.card (Fin 2) := by decide
        _ = (J.submatrix (![0, 2] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3)).rank :=
            (Matrix.rank_of_det_ne_zero hsub).symm
        _ ≤ J.rank := Matrix.rank_submatrix_le _ _ _
    exact le_antisymm hle hge
  have hJS_rows : ∀ i : Fin 3, (J * S) i ≠ 0 := by
    intro i hi
    have h0 : (J * S) i 0 = 1 := by
      fin_cases i <;> simp [J, S, Matrix.mul_apply, Fin.sum_univ_three]
    have hzero : (J * S) i 0 = 0 := congrFun hi 0
    norm_num [h0] at hzero
  have hstack_ne : (Matrix.of (Sum.elim J C)).rank ≠ 3 := by
    intro hrank
    have hinj : Function.Injective (fromRows J C).mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
      exact hrank
    have hv : (fromRows J C) *ᵥ (![1, -1, 0] : Fin 3 → ℚ) = (fromRows J C) *ᵥ 0 := by
      ext (i | i)
      · fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · fin_cases i; simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hvec : (![1, -1, 0] : Fin 3 → ℚ) = 0 := hinj hv
    have h0 : (![1, -1, 0] : Fin 3 → ℚ) 0 = 0 := congrFun hvec 0
    norm_num at h0
  exact ⟨J, S, C, hCS, hker, hJ_rank.trans hS_rank.symm, hJS_rows, hstack_ne⟩

end Witnesses

end Matrix
