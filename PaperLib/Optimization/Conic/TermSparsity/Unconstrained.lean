module

public import PaperLib.Optimization.Conic.TermSparsity.BlockClosure
public import PaperLib.Optimization.Conic.TermSparsity.NewtonPolytope

import PaperLib.Optimization.Conic.Duality
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Unconstrained TSSOS Hierarchy and Conic Duality

This module develops the unconstrained term-sparsity sum-of-squares (TSSOS) hierarchy, its
monotonicity, finite-step stabilization, and exactness against the dense basis SOS cone, together
with strong conic duality and attainment for block-diagonal sparse SOS/moment relaxations over
`ℝ`. All results are proved under standard Lean axioms, and two internal `private` witnesses verify
non-vacuity and empty-feasibility sharpness in two variables.

## Main definitions

- `PaperLib.Optimization.SumOfSquares.tssosSupportExtMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosNextSupport`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconInitSupport`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconState`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconStabilized`: unconstrained TSSOS iteration.
- `PaperLib.Optimization.SumOfSquares.rieszSeqLin`,
  `PaperLib.Optimization.SumOfSquares.sparseSOSFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.sparseSOSOptVal`,
  `PaperLib.Optimization.SumOfSquares.sparseMomentFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.sparseMomentOptVal`: Riesz functional and sparse programs.

## Main results

- `PaperLib.Optimization.SumOfSquares.exists_stabilizes_tssosUnconMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosUnconMatrix_eq_stabilized`,
  `PaperLib.Optimization.SumOfSquares.isSparseSOS_tssosUnconMatrix_mono`,
  `PaperLib.Optimization.SumOfSquares.isSparseSOS_tssosUnconStabilized_iff`: stabilization and
  exactness.
- `PaperLib.Optimization.SumOfSquares.sparseSOSOptVal_le_sparseMomentOptVal`,
  `PaperLib.Optimization.SumOfSquares.sparseMomentFeasibleSet_nonempty`,
  `PaperLib.Optimization.SumOfSquares.sparseMomentOptVal_mono`,
  `PaperLib.Optimization.SumOfSquares.sparseMomentOptVal_mono_of_le`,
  `PaperLib.Optimization.SumOfSquares.exists_posDef_basisMomentMatrix`,
  `PaperLib.Optimization.SumOfSquares.exists_isMax_sparseSOS_and_eq_sparseMomentOptVal`:
  weak duality, monotonicity, Slater moments, and strong conic duality with attainment.

## References

- Wang, Magron, Lasserre (2021), *TSSOS: A Moment-SOS Hierarchy That Exploits Term Sparsity*,
  DOI `10.1137/19m1307871`.
- Lasserre (2001), *Global Optimization with Polynomials and the Problem of Moments*,
  DOI `10.1137/s1052623400366802`.
- Parrilo (2003), *Semidefinite programming relaxations for semialgebraic problems*,
  DOI `10.1007/s10107-003-0387-5`.
- Lasserre (2009), *Moments, Positive Polynomials and Their Applications*, DOI `10.1142/p665`.
- Boyd, Vandenberghe (2004), *Convex Optimization*, DOI `10.1017/cbo9780511804441`.
-/

public section

open _root_.MvPolynomial PaperLib.MvPolynomial
open scoped Matrix

namespace PaperLib.Optimization.SumOfSquares

/-! ### Unconstrained TSSOS iteration and stabilization -/

section UnconstrainedIteration

variable {σ : Type*}

/-- The support-extension adjacency matrix `C_S` indexed by a finite exponent basis `B`, having
`(β, γ)`-entry `1` when `β + γ ∈ S` and `0` otherwise. -/
noncomputable def tssosSupportExtMatrix (S B : Finset (σ →₀ ℕ)) : Matrix B B ℝ := by
  classical exact Matrix.of fun β γ ↦ if β.1 + γ.1 ∈ S then 1 else 0

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosSupportExtMatrix`. -/
lemma tssosSupportExtMatrix_def (S B : Finset (σ →₀ ℕ)) :
    tssosSupportExtMatrix S B =
      by classical exact Matrix.of fun β γ ↦ if β.1 + γ.1 ∈ S then 1 else 0 := by rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.tssosSupportExtMatrix`. -/
@[grind =] lemma tssosSupportExtMatrix_apply (S B : Finset (σ →₀ ℕ)) (β γ : B) :
    tssosSupportExtMatrix S B β γ =
      by classical exact if β.1 + γ.1 ∈ S then 1 else 0 := by rfl

/-- Entry `(β, γ)` of `tssosSupportExtMatrix S B` equals `1` if and only if `β.1 + γ.1 ∈ S`. -/
theorem tssosSupportExtMatrix_apply_eq_one_iff (S B : Finset (σ →₀ ℕ)) (β γ : B) :
    tssosSupportExtMatrix S B β γ = 1 ↔ β.1 + γ.1 ∈ S := by
  classical simp only [tssosSupportExtMatrix_apply]; split_ifs with h <;> simp [h]

/-- Entry `(β, γ)` of `tssosSupportExtMatrix S B` equals `0` if and only if `β.1 + γ.1 ∉ S`. -/
theorem tssosSupportExtMatrix_apply_eq_zero_iff (S B : Finset (σ →₀ ℕ)) (β γ : B) :
    tssosSupportExtMatrix S B β γ = 0 ↔ β.1 + γ.1 ∉ S := by
  classical simp only [tssosSupportExtMatrix_apply]; split_ifs with h <;> simp [h]

/-- Every support-extension matrix `tssosSupportExtMatrix S B` is symmetric. -/
theorem isSymm_tssosSupportExtMatrix (S B : Finset (σ →₀ ℕ)) :
    (tssosSupportExtMatrix S B).IsSymm := by
  ext β γ; classical simp only [Matrix.transpose_apply, tssosSupportExtMatrix_apply, add_comm]

/-- Every support-extension matrix `tssosSupportExtMatrix S B` is binary (`{0, 1}`-valued). -/
theorem isBinaryMatrix_tssosSupportExtMatrix (S B : Finset (σ →₀ ℕ)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosSupportExtMatrix S B) := fun β γ ↦ by
  classical simp only [tssosSupportExtMatrix_apply]; split_ifs <;> simp

/-- Support monotonicity of `tssosSupportExtMatrix`: if `S₁ ⊆ S₂`, every `1`-entry of
`tssosSupportExtMatrix S₁ B` is `1` in `tssosSupportExtMatrix S₂ B`. -/
theorem tssosSupportExtMatrix_mono {S₁ S₂ B : Finset (σ →₀ ℕ)} (hS : S₁ ⊆ S₂) {β γ : B}
    (h1 : tssosSupportExtMatrix S₁ B β γ = 1) :
    tssosSupportExtMatrix S₂ B β γ = 1 :=
  (tssosSupportExtMatrix_apply_eq_one_iff S₂ B β γ).mpr
    (hS ((tssosSupportExtMatrix_apply_eq_one_iff S₁ B β γ).mp h1))

/-- The exponent support `{β + γ | M β γ = 1}` induced by a matrix `M : Matrix B B ℝ`. -/
noncomputable def tssosNextSupport (B : Finset (σ →₀ ℕ)) (M : Matrix B B ℝ) :
    Finset (σ →₀ ℕ) := by
  classical exact (Finset.univ.filter fun p : B × B ↦ M p.1 p.2 = 1).image fun p ↦ p.1.1 + p.2.1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosNextSupport`. -/
lemma tssosNextSupport_def (B : Finset (σ →₀ ℕ)) (M : Matrix B B ℝ) :
    tssosNextSupport B M = by
      classical exact
        (Finset.univ.filter fun p : B × B ↦ M p.1 p.2 = 1).image fun p ↦ p.1.1 + p.2.1 := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.tssosNextSupport`. -/
@[grind =] theorem mem_tssosNextSupport_iff {B : Finset (σ →₀ ℕ)} {M : Matrix B B ℝ}
    {α : σ →₀ ℕ} :
    α ∈ tssosNextSupport B M ↔ ∃ β γ : B, M β γ = 1 ∧ β.1 + γ.1 = α := by
  classical
  simp only [tssosNextSupport_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]

/-- Support monotonicity of `tssosNextSupport` under entrywise `1`-inclusion. -/
theorem tssosNextSupport_mono {B : Finset (σ →₀ ℕ)} {M₁ M₂ : Matrix B B ℝ}
    (hM : ∀ β γ, M₁ β γ = 1 → M₂ β γ = 1) :
    tssosNextSupport B M₁ ⊆ tssosNextSupport B M₂ := fun α hα ↦ by
  obtain ⟨β, γ, h1, rfl⟩ := mem_tssosNextSupport_iff.mp hα
  exact mem_tssosNextSupport_iff.mpr ⟨β, γ, hM β γ h1, rfl⟩

/-- The initial unconstrained TSSOS support `A ∪ (2 • B)`. -/
noncomputable def tssosUnconInitSupport (A B : Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) := by
  classical exact A ∪ B.image (2 • ·)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosUnconInitSupport`. -/
lemma tssosUnconInitSupport_def (A B : Finset (σ →₀ ℕ)) :
    tssosUnconInitSupport A B = by classical exact A ∪ B.image (2 • ·) := by rfl

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.tssosUnconInitSupport`. -/
@[grind =] theorem mem_tssosUnconInitSupport_iff {A B : Finset (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ tssosUnconInitSupport A B ↔ α ∈ A ∨ ∃ β ∈ B, 2 • β = α := by
  classical simp [tssosUnconInitSupport_def]

/-- The support `A` is contained in `tssosUnconInitSupport A B`. -/
theorem subset_tssosUnconInitSupport (A B : Finset (σ →₀ ℕ)) :
    A ⊆ tssosUnconInitSupport A B := fun _ hα ↦ mem_tssosUnconInitSupport_iff.mpr (Or.inl hα)

/-- Every doubled basis exponent `2 • β` (`β ∈ B`) lies in `tssosUnconInitSupport A B`. -/
theorem two_nsmul_mem_tssosUnconInitSupport (A : Finset (σ →₀ ℕ)) {B : Finset (σ →₀ ℕ)}
    {β : σ →₀ ℕ} (hβ : β ∈ B) : 2 • β ∈ tssosUnconInitSupport A B :=
  mem_tssosUnconInitSupport_iff.mpr (Or.inr ⟨β, hβ, rfl⟩)

/-- Recursive state `(S^(k), B^(k))` of the unconstrained TSSOS hierarchy: at `k = 0` we set
`(tssosUnconInitSupport A B, 1)`, and at `k + 1` we form `B^(k+1) = blockClosure C^(k+1)` from
`S^(k)` and update `S^(k+1) = tssosNextSupport B B^(k+1)`. -/
noncomputable def tssosUnconState (A B : Finset (σ →₀ ℕ)) :
    ℕ → Finset (σ →₀ ℕ) × Matrix B B ℝ
  | 0 => (tssosUnconInitSupport A B, by classical exact 1)
  | k + 1 =>
    let S_prev := (tssosUnconState A B k).1
    let Bmat := PaperLib.Matrix.blockClosure (tssosSupportExtMatrix S_prev B)
    (tssosNextSupport B Bmat, Bmat)

/-- Definitional recurrence for `PaperLib.Optimization.SumOfSquares.tssosUnconState`. -/
lemma tssosUnconState_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosUnconState A B k = match k with
      | 0 => (tssosUnconInitSupport A B, by classical exact 1)
      | k + 1 =>
        let Bmat := PaperLib.Matrix.blockClosure (tssosSupportExtMatrix (tssosUnconState A B k).1 B)
        (tssosNextSupport B Bmat, Bmat) := by cases k <;> rfl

/-- The `k`-th support `S^(k)` of the unconstrained TSSOS hierarchy. -/
noncomputable def tssosUnconSupp (A B : Finset (σ →₀ ℕ)) (k : ℕ) : Finset (σ →₀ ℕ) :=
  (tssosUnconState A B k).1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosUnconSupp`. -/
lemma tssosUnconSupp_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosUnconSupp A B k = (tssosUnconState A B k).1 := by rfl

/-- The `k`-th block-closure matrix `B^(k)` of the unconstrained TSSOS hierarchy. -/
noncomputable def tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) : Matrix B B ℝ :=
  (tssosUnconState A B k).2

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosUnconMatrix`. -/
lemma tssosUnconMatrix_def (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosUnconMatrix A B k = (tssosUnconState A B k).2 := by rfl

/-- Base equation `tssosUnconSupp A B 0 = tssosUnconInitSupport A B`. -/
@[simp] lemma tssosUnconSupp_zero (A B : Finset (σ →₀ ℕ)) :
    tssosUnconSupp A B 0 = tssosUnconInitSupport A B := by rfl

/-- Base equation `tssosUnconMatrix A B 0 = 1`. -/
@[simp] lemma tssosUnconMatrix_zero (A B : Finset (σ →₀ ℕ)) :
    tssosUnconMatrix A B 0 = by classical exact 1 := by rfl

/-- Step equation for `tssosUnconMatrix A B (k + 1)`. -/
lemma tssosUnconMatrix_succ (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosUnconMatrix A B (k + 1) =
      PaperLib.Matrix.blockClosure (tssosSupportExtMatrix (tssosUnconSupp A B k) B) := by rfl

/-- Step equation for `tssosUnconSupp A B (k + 1)`. -/
lemma tssosUnconSupp_succ (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    tssosUnconSupp A B (k + 1) = tssosNextSupport B (tssosUnconMatrix A B (k + 1)) := by rfl

/-- Every matrix `tssosUnconMatrix A B k` in the unconstrained TSSOS hierarchy is symmetric. -/
theorem isSymm_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    (tssosUnconMatrix A B k).IsSymm := by
  cases k with
  | zero => rw [tssosUnconMatrix_zero]; classical exact Matrix.isSymm_one
  | succ k =>
    rw [tssosUnconMatrix_succ]
    exact PaperLib.Matrix.isSymm_blockClosure (isSymm_tssosSupportExtMatrix _ _)

/-- Every matrix `tssosUnconMatrix A B k` in the unconstrained TSSOS hierarchy is binary. -/
theorem isBinaryMatrix_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosUnconMatrix A B k) := by
  cases k with
  | zero =>
    intro β γ; rw [tssosUnconMatrix_zero]; classical
    by_cases h : β = γ
    · right; subst h; exact Matrix.one_apply_eq β
    · left; exact Matrix.one_apply_ne h
  | succ k => rw [tssosUnconMatrix_succ]; exact PaperLib.Matrix.isBinaryMatrix_blockClosure _

/-- Every matrix `tssosUnconMatrix A B k` has all-ones diagonal. -/
theorem diag_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) (α : B) :
    tssosUnconMatrix A B k α α = 1 := by
  induction k with
  | zero => rw [tssosUnconMatrix_zero]; classical exact Matrix.one_apply_eq α
  | succ k ih =>
    rw [tssosUnconMatrix_succ]; refine PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one ?_
    rw [tssosSupportExtMatrix_apply_eq_one_iff]
    cases k with
    | zero => rw [tssosUnconSupp_zero, ← two_nsmul]; exact two_nsmul_mem_tssosUnconInitSupport A α.2
    | succ k => rw [tssosUnconSupp_succ]; exact mem_tssosNextSupport_iff.mpr ⟨α, α, ih, rfl⟩

/-- Every matrix `tssosUnconMatrix A B k` equals its own block closure. -/
theorem blockClosure_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    PaperLib.Matrix.blockClosure (tssosUnconMatrix A B k) = tssosUnconMatrix A B k := by
  cases k with
  | zero =>
    refine PaperLib.Matrix.blockClosure_eq_of_isBinaryMatrix_trans
      (isBinaryMatrix_tssosUnconMatrix A B 0) fun β γ δ hβγ hγδ ↦ ?_
    rw [tssosUnconMatrix_zero] at hβγ hγδ ⊢; classical
    have h1 : β = γ := by_contra fun hne ↦ by simp [hne] at hβγ
    have h2 : γ = δ := by_contra fun hne ↦ by simp [hne] at hγδ
    subst h1 h2; simp
  | succ k => rw [tssosUnconMatrix_succ]; exact PaperLib.Matrix.blockClosure_blockClosure _

/-- Every matrix `tssosUnconMatrix A B k` is positive semidefinite. -/
theorem posSemidef_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) (k : ℕ) :
    (tssosUnconMatrix A B k).PosSemidef := by
  rw [← blockClosure_tssosUnconMatrix A B k]
  exact PaperLib.Matrix.posSemidef_blockClosure (isSymm_tssosUnconMatrix A B k)

private lemma tssosUnconMatrix_step_mono (A B : Finset (σ →₀ ℕ)) (k : ℕ) {β γ : B}
    (h1 : tssosUnconMatrix A B k β γ = 1) :
    tssosUnconMatrix A B (k + 1) β γ = 1 := by
  cases k with
  | zero =>
    rw [tssosUnconMatrix_zero] at h1; classical
    have hβγ : β = γ := by_contra fun hne ↦ by simp [hne] at h1
    subst hβγ; exact diag_tssosUnconMatrix A B 1 β
  | succ k =>
    rw [tssosUnconMatrix_succ]; refine PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one ?_
    rw [tssosSupportExtMatrix_apply_eq_one_iff, tssosUnconSupp_succ]
    exact mem_tssosNextSupport_iff.mpr ⟨β, γ, h1, rfl⟩

/-- Monotonicity of `1`-entries in the unconstrained TSSOS matrix hierarchy: if `k₁ ≤ k₂` and
`tssosUnconMatrix A B k₁ β γ = 1`, then `tssosUnconMatrix A B k₂ β γ = 1`. -/
theorem tssosUnconMatrix_apply_eq_one_of_le (A B : Finset (σ →₀ ℕ)) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {β γ : B} (h1 : tssosUnconMatrix A B k₁ β γ = 1) :
    tssosUnconMatrix A B k₂ β γ = 1 := by
  induction hk with | refl => exact h1 | step _ ih => exact tssosUnconMatrix_step_mono A B _ ih

/-- Entrywise `≤` monotonicity of `tssosUnconMatrix A B k` in `k`. -/
theorem tssosUnconMatrix_le_of_le (A B : Finset (σ →₀ ℕ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (β γ : B) :
    tssosUnconMatrix A B k₁ β γ ≤ tssosUnconMatrix A B k₂ β γ := by
  rcases isBinaryMatrix_tssosUnconMatrix A B k₁ β γ with h0 | h1
  · rcases isBinaryMatrix_tssosUnconMatrix A B k₂ β γ with h0' | h1'
    · rw [h0, h0']
    · rw [h0, h1']; exact zero_le_one
  · rw [h1, tssosUnconMatrix_apply_eq_one_of_le A B hk h1]

/-- Support monotonicity of `tssosUnconSupp A B k` for `1 ≤ k₁ ≤ k₂`. -/
theorem tssosUnconSupp_mono (A B : Finset (σ →₀ ℕ)) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    tssosUnconSupp A B k₁ ⊆ tssosUnconSupp A B k₂ := by
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₁ ≠ 0)
  obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
  rw [tssosUnconSupp_succ, tssosUnconSupp_succ]
  exact tssosNextSupport_mono fun β γ h1 ↦ tssosUnconMatrix_apply_eq_one_of_le A B hk h1

/-- The stabilized unconstrained TSSOS block-closure matrix `B^(*)` evaluated at step
`B.card * B.card + 1`. -/
noncomputable def tssosUnconStabilized (A B : Finset (σ →₀ ℕ)) : Matrix B B ℝ :=
  tssosUnconMatrix A B (B.card * B.card + 1)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosUnconStabilized`. -/
lemma tssosUnconStabilized_def (A B : Finset (σ →₀ ℕ)) :
    tssosUnconStabilized A B = tssosUnconMatrix A B (B.card * B.card + 1) := by rfl

private lemma tssosUnconMatrix_eq_of_eq_succ (A B : Finset (σ →₀ ℕ)) {k : ℕ} (hk : 1 ≤ k)
    (heq : tssosUnconMatrix A B k = tssosUnconMatrix A B (k + 1)) :
    ∀ m, k ≤ m → tssosUnconMatrix A B m = tssosUnconMatrix A B k := by
  have hstep : ∀ n, tssosUnconMatrix A B (k + n) = tssosUnconMatrix A B k ∧
      tssosUnconMatrix A B (k + n + 1) = tssosUnconMatrix A B k := fun n ↦ by
    induction n with
    | zero => exact ⟨rfl, heq.symm⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + n ≠ 0)
      rw [Nat.succ_eq_add_one] at hr
      have hsupp : tssosUnconSupp A B (k + n) = tssosUnconSupp A B (k + n + 1) := by
        rw [hr, show r + 1 + 1 = (r + 1) + 1 from rfl,
          tssosUnconSupp_succ, tssosUnconSupp_succ, ← hr, ih.1, ih.2]
      refine ⟨ih.2, ?_⟩
      rw [show k + (n + 1) + 1 = (k + n + 1) + 1 from by omega, tssosUnconMatrix_succ, ← hsupp,
        ← tssosUnconMatrix_succ]
      exact ih.2
  exact fun m hm ↦ let ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm; hn ▸ (hstep n).1

private lemma eq_of_isBinaryMatrix_iff {ι : Type*} {M₁ M₂ : Matrix ι ι ℝ}
    (h1 : PaperLib.UnitCommitment.IsBinaryMatrix M₁)
    (h2 : PaperLib.UnitCommitment.IsBinaryMatrix M₂)
    (hiff : ∀ β γ, M₁ β γ = 1 ↔ M₂ β γ = 1) : M₁ = M₂ := by
  ext β γ
  rcases h1 β γ with h0 | hone
  · rcases h2 β γ with h0' | hone'
    · rw [h0, h0']
    · exact absurd (h0.symm.trans ((hiff β γ).mpr hone')) zero_ne_one
  · rw [hone, (hiff β γ).mp hone]

/-- Finite-step stabilization of the unconstrained TSSOS matrix sequence at step
`B.card * B.card + 1`. -/
theorem tssosUnconMatrix_eq_stabilized (A B : Finset (σ →₀ ℕ)) {k : ℕ}
    (hk : B.card * B.card + 1 ≤ k) :
    tssosUnconMatrix A B k = tssosUnconStabilized A B := by
  classical
  by_cases hB : B.Nonempty
  · let ones : ℕ → Finset (B × B) := fun m ↦
      Finset.univ.filter fun p : B × B ↦ tssosUnconMatrix A B m p.1 p.2 = 1
    have hones_card : 1 ≤ (ones 1).card :=
      let ⟨α, hα⟩ := hB
      Finset.card_pos.mpr ⟨(⟨α, hα⟩, ⟨α, hα⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, diag_tssosUnconMatrix A B 1 ⟨α, hα⟩⟩⟩
    have hex : ∃ m, 1 ≤ m ∧ m ≤ B.card * B.card + 1 ∧
        tssosUnconMatrix A B m = tssosUnconMatrix A B (m + 1) := by
      by_contra hno; push Not at hno
      have hinc : ∀ n, n ≤ B.card * B.card → 1 + n ≤ (ones (1 + n)).card := fun n hn ↦ by
        induction n with
        | zero => simpa using hones_card
        | succ n ih =>
          have hsub : ones (1 + n) ⊆ ones (1 + n + 1) := fun p hp ↦ by
            simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact tssosUnconMatrix_apply_eq_one_of_le A B (Nat.le_succ _) hp
          have hne : ones (1 + n) ≠ ones (1 + n + 1) := fun heq ↦
            hno (1 + n) (by omega) (by omega) (eq_of_isBinaryMatrix_iff
              (isBinaryMatrix_tssosUnconMatrix A B (1 + n))
              (isBinaryMatrix_tssosUnconMatrix A B (1 + n + 1)) fun β γ ↦ by
                simpa [ones] using Finset.ext_iff.mp heq (β, γ))
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          have ih' := ih (by omega)
          rw [show 1 + (n + 1) = 1 + n + 1 from by omega]; omega
      have hcard := hinc (B.card * B.card) le_rfl
      have hle : (ones (1 + B.card * B.card)).card ≤ B.card * B.card :=
        (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_coe])
      omega
    obtain ⟨m, hm1, hmle, hmeq⟩ := hex
    exact (tssosUnconMatrix_eq_of_eq_succ A B hm1 hmeq k (hmle.trans hk)).trans
      (tssosUnconMatrix_eq_of_eq_succ A B hm1 hmeq (B.card * B.card + 1) hmle).symm
  · have hEmpty : IsEmpty B := ⟨fun α ↦ hB ⟨α.1, α.2⟩⟩
    ext β; exact isEmptyElim β

/-- Existential stabilization statement for the unconstrained TSSOS matrix sequence. -/
theorem exists_stabilizes_tssosUnconMatrix (A B : Finset (σ →₀ ℕ)) :
    ∃ K, 1 ≤ K ∧ ∀ k, K ≤ k → tssosUnconMatrix A B k = tssosUnconMatrix A B K :=
  ⟨B.card * B.card + 1, by omega, fun _ hk ↦ tssosUnconMatrix_eq_stabilized A B hk⟩

/-- The stabilized matrix `tssosUnconStabilized A B` is symmetric. -/
theorem isSymm_tssosUnconStabilized (A B : Finset (σ →₀ ℕ)) :
    (tssosUnconStabilized A B).IsSymm := isSymm_tssosUnconMatrix A B _

/-- The stabilized matrix `tssosUnconStabilized A B` is binary. -/
theorem isBinaryMatrix_tssosUnconStabilized (A B : Finset (σ →₀ ℕ)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosUnconStabilized A B) :=
  isBinaryMatrix_tssosUnconMatrix A B _

/-- The stabilized matrix `tssosUnconStabilized A B` has all-ones diagonal. -/
theorem diag_tssosUnconStabilized (A B : Finset (σ →₀ ℕ)) (α : B) :
    tssosUnconStabilized A B α α = 1 := diag_tssosUnconMatrix A B _ α

/-- The stabilized matrix `tssosUnconStabilized A B` equals its own block closure. -/
theorem blockClosure_tssosUnconStabilized (A B : Finset (σ →₀ ℕ)) :
    PaperLib.Matrix.blockClosure (tssosUnconStabilized A B) = tssosUnconStabilized A B :=
  blockClosure_tssosUnconMatrix A B _

/-- Hierarchy monotonicity of the unconstrained TSSOS sparse SOS cones `IsSparseSOS`. -/
theorem isSparseSOS_tssosUnconMatrix_mono {A B : Finset (σ →₀ ℕ)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {p : MvPolynomial σ ℝ} (hp : IsSparseSOS A B (tssosUnconMatrix A B k₁) p) :
    IsSparseSOS A B (tssosUnconMatrix A B k₂) p :=
  hp.mono_pattern (fun _ _ h1 ↦ tssosUnconMatrix_apply_eq_one_of_le A B hk h1)
    (isBinaryMatrix_tssosUnconMatrix A B k₁)

private lemma coeff_basisGramPoly {σ : Type*} [DecidableEq σ] {B : Finset (σ →₀ ℕ)}
    (Q : Matrix B B ℝ) (α : σ →₀ ℕ) :
    (basisGramPoly Q).coeff α = ∑ β : B, ∑ γ : B, if β.1 + γ.1 = α then Q β γ else 0 := by
  rw [basisGramPoly_def, coeff_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [coeff_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [coeff_C_mul, coeff_monomial]; split_ifs <;> simp

/-- **Exactness of the stabilized unconstrained TSSOS cone**: for any polynomial `f` supported in
`A`, `f` belongs to the stabilized sparse SOS cone `IsSparseSOS A B (tssosUnconStabilized A B)` if
and only if `f` belongs to the dense basis SOS cone `IsSparseSOS A B (Matrix.of 1)`. -/
theorem isSparseSOS_tssosUnconStabilized_iff {A B : Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℝ}
    (hf : f.support ⊆ A) :
    IsSparseSOS A B (tssosUnconStabilized A B) f ↔ IsSparseSOS A B (Matrix.of 1) f := by
  classical
  refine ⟨fun h ↦ h.mono_pattern (fun _ _ _ ↦ rfl) (isBinaryMatrix_tssosUnconStabilized A B),
    fun h ↦ ?_⟩
  obtain ⟨_, Q, hQ, _, hgram⟩ := isSparseSOS_iff.mp h
  let K : ℕ := B.card * B.card + 1
  let Bstar : Matrix B B ℝ := tssosUnconStabilized A B
  have hBstar_eq : tssosUnconMatrix A B (K + 1) = Bstar :=
    tssosUnconMatrix_eq_stabilized A B (by omega)
  have hQ'_psd : (Bstar ⊙ Q).PosSemidef := by
    dsimp only [Bstar]; rw [← blockClosure_tssosUnconStabilized A B]
    exact PaperLib.Matrix.posSemidef_hadamard_blockClosure (isSymm_tssosUnconStabilized A B) hQ
  refine isSparseSOS_iff.mpr ⟨hf, Bstar ⊙ Q, hQ'_psd,
    by rw [← Matrix.hadamard_assoc, (isBinaryMatrix_tssosUnconStabilized A B).hadamard_self], ?_⟩
  ext α; rw [coeff_basisGramPoly]
  by_cases hα : α ∈ tssosUnconSupp A B K
  · rw [← hgram, coeff_basisGramPoly]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    split_ifs with hadd
    · have h1 : tssosUnconMatrix A B (K + 1) β γ = 1 := by
        rw [tssosUnconMatrix_succ]
        exact PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one
          ((tssosSupportExtMatrix_apply_eq_one_iff _ _ _ _).mpr (hadd ▸ hα))
      rw [hBstar_eq] at h1; simp [Matrix.hadamard_apply, h1]
    · rfl
  · have hzero : ∀ β γ : B, β.1 + γ.1 = α → Bstar β γ = 0 := fun β γ hadd ↦
      (isBinaryMatrix_tssosUnconStabilized A B β γ).resolve_right
        fun h1 ↦ hα (mem_tssosNextSupport_iff.mpr ⟨β, γ, h1, hadd⟩)
    have hsum0 : (∑ β : B, ∑ γ : B, if β.1 + γ.1 = α then (Bstar ⊙ Q) β γ else 0) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        split_ifs with hadd <;> simp [hzero, hadd]
    have hf0 : f.coeff α = 0 := by
      by_contra hne
      have hαA : α ∈ A := hf (mem_support_iff.mpr hne)
      rw [← hgram, coeff_basisGramPoly] at hne
      have hex : ∃ β γ : B, β.1 + γ.1 = α := by
        by_contra hno
        exact hne <| Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
          split_ifs with hadd <;> [exact False.elim (hno ⟨β, γ, hadd⟩); rfl]
      obtain ⟨β, γ, hadd⟩ := hex
      refine hα (tssosUnconSupp_mono A B le_rfl (by omega) ?_)
      rw [tssosUnconSupp_succ]; refine mem_tssosNextSupport_iff.mpr ⟨β, γ, ?_, hadd⟩
      rw [tssosUnconMatrix_succ]
      exact PaperLib.Matrix.apply_eq_one_blockClosure_of_eq_one
        ((tssosSupportExtMatrix_apply_eq_one_iff _ _ _ _).mpr
          (hadd ▸ subset_tssosUnconInitSupport A B hαA))
    rw [hsum0, hf0]

end UnconstrainedIteration

/-! ### Riesz sequence functional, sparse SOS/moment programs, and conic duality -/

section SparsePrograms

variable {σ : Type*}

/-- The Riesz linear functional `L_y : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated with a moment
sequence `y : (σ →₀ ℕ) → ℝ`, mapping `∑ α, c_α X^α` to `∑ α, c_α y_α`. -/
noncomputable def rieszSeqLin (y : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := (AddMonoidAlgebra.coeff p).sum fun α c ↦ c * y α
  map_add' p q := by
    classical
    exact Finsupp.sum_add_index (by simp) (by simp [add_mul])
  map_smul' r p := by
    classical
    change (r • AddMonoidAlgebra.coeff p).sum (fun α c ↦ c * y α) =
      r * (AddMonoidAlgebra.coeff p).sum fun α c ↦ c * y α
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp_rw [smul_eq_mul, mul_assoc]
    rw [← Finsupp.mul_sum]

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.rieszSeqLin`. -/
lemma rieszSeqLin_def (y : (σ →₀ ℕ) → ℝ) :
    ⇑(rieszSeqLin y) = fun p ↦ (AddMonoidAlgebra.coeff p).sum fun α c ↦ c * y α := by rfl

/-- Evaluation formula for `PaperLib.Optimization.SumOfSquares.rieszSeqLin`. -/
lemma rieszSeqLin_apply (y : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) :
    rieszSeqLin y p = ∑ α ∈ p.support, p.coeff α * y α := by
  change (AddMonoidAlgebra.coeff p).sum (fun α c ↦ c * y α) = _
  exact MvPolynomial.sum_def

/-- Evaluation of `rieszSeqLin y` on a monomial `monomial α c`. -/
@[simp, grind =] lemma rieszSeqLin_monomial (y : (σ →₀ ℕ) → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    rieszSeqLin y (monomial α c) = c * y α := by
  classical
  change (AddMonoidAlgebra.coeff (monomial α c)).sum (fun β r ↦ r * y β) = c * y α
  have hsingle : AddMonoidAlgebra.coeff (monomial α c : MvPolynomial σ ℝ) = Finsupp.single α c :=
    rfl
  rw [hsingle]
  exact Finsupp.sum_single_index (zero_mul (y α))

/-- Evaluation of `rieszSeqLin y` at the constant polynomial `1`. -/
@[simp] lemma rieszSeqLin_one (y : (σ →₀ ℕ) → ℝ) : rieszSeqLin y 1 = y 0 := by
  rw [← MvPolynomial.C_1, C_apply, rieszSeqLin_monomial, one_mul]

/-- Evaluation of `rieszSeqLin y` at a constant polynomial `C c`. -/
@[simp] lemma rieszSeqLin_C (y : (σ →₀ ℕ) → ℝ) (c : ℝ) : rieszSeqLin y (C c) = c * y 0 := by
  rw [C_apply, rieszSeqLin_monomial]

private lemma rieszSeqLin_eq_eval {x : σ → ℝ} {y : (σ →₀ ℕ) → ℝ} {p : MvPolynomial σ ℝ}
    (hy : ∀ α ∈ p.support, y α = eval x (monomial α 1)) :
    rieszSeqLin y p = eval x p := by
  rw [rieszSeqLin_apply]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [show monomial α (p.coeff α) = C (p.coeff α) * monomial α 1 by
    rw [C_mul_monomial, mul_one], map_mul, eval_C, hy α hα]

private lemma rieszSeqLin_eq_sum_of_zero_outside {T : Finset (σ →₀ ℕ)} {y : (σ →₀ ℕ) → ℝ}
    (hy : ∀ α, α ∉ T → y α = 0) (p : MvPolynomial σ ℝ) :
    rieszSeqLin y p = ∑ α ∈ T, p.coeff α * y α := by
  classical
  rw [rieszSeqLin_apply]
  calc ∑ α ∈ p.support, p.coeff α * y α
    _ = ∑ α ∈ p.support ∩ T, p.coeff α * y α := by
        refine (Finset.sum_subset Finset.inter_subset_left fun α _ hα ↦ ?_).symm
        rw [Finset.mem_inter, not_and] at hα
        simp [hy α (hα (by assumption))]
    _ = ∑ α ∈ T, p.coeff α * y α := by
        refine Finset.sum_subset Finset.inter_subset_right fun α _ hα ↦ ?_
        rw [Finset.mem_inter, not_and] at hα
        simp [notMem_support_iff.mp fun hs ↦ hα hs (by assumption)]

/-- The dual sparse SOS feasible set
`{λ ∈ ℝ | IsSparseSOS (insert 0 f.support) B S (f - C λ)}`. -/
def sparseSOSFeasibleSet (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    Set ℝ := by
  classical exact {lam | IsSparseSOS (insert 0 f.support) B S (f - MvPolynomial.C lam)}

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.sparseSOSFeasibleSet`. -/
lemma sparseSOSFeasibleSet_def (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    (S : Matrix B B ℝ) :
    sparseSOSFeasibleSet f B S =
      by classical exact {lam | IsSparseSOS (insert 0 f.support) B S (f - MvPolynomial.C lam)} := by
  rfl

private lemma support_sub_C_subset [DecidableEq (σ →₀ ℕ)] (f : MvPolynomial σ ℝ) (lam : ℝ) :
    (f - MvPolynomial.C lam).support ⊆ insert 0 f.support := by
  intro α hα
  rw [MvPolynomial.mem_support_iff] at hα
  by_cases h0 : α = 0
  · subst h0; exact Finset.mem_insert_self 0 f.support
  · exact Finset.mem_insert_of_mem (MvPolynomial.mem_support_iff.mpr
      (by simpa [MvPolynomial.coeff_C_of_ne_zero h0] using hα))

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.sparseSOSFeasibleSet`. -/
@[grind =] theorem mem_sparseSOSFeasibleSet_iff {f : MvPolynomial σ ℝ}
    {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} {lam : ℝ} :
    lam ∈ sparseSOSFeasibleSet f B S ↔
      ∃ Q : Matrix B B ℝ, Q.PosSemidef ∧ S ⊙ Q = Q ∧ basisGramPoly Q = f - MvPolynomial.C lam := by
  classical
  simp only [sparseSOSFeasibleSet_def, Set.mem_ofPred_eq, isSparseSOS_iff]
  exact ⟨fun ⟨_, hQ⟩ ↦ hQ, fun hQ ↦ ⟨support_sub_C_subset f lam, hQ⟩⟩

/-- The dual sparse SOS optimal value `sup (P^S)^*` in `EReal` (`⊥` when infeasible). -/
noncomputable def sparseSOSOptVal (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    (S : Matrix B B ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' sparseSOSFeasibleSet f B S)

/-- Definitional `sSup` formula for `PaperLib.Optimization.SumOfSquares.sparseSOSOptVal`. -/
lemma sparseSOSOptVal_def (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    sparseSOSOptVal f B S = sSup ((fun lam : ℝ ↦ (lam : EReal)) '' sparseSOSFeasibleSet f B S) := by
  rfl

/-- When the sparse SOS feasible set is empty, `sparseSOSOptVal` equals `⊥`. -/
theorem sparseSOSOptVal_eq_bot_of_empty {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (h : sparseSOSFeasibleSet f B S = ∅) :
    sparseSOSOptVal f B S = ⊥ := by simp [sparseSOSOptVal_def, h]

/-- Universal upper-bound characterization of
`PaperLib.Optimization.SumOfSquares.sparseSOSOptVal`. -/
theorem sparseSOSOptVal_le_iff {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    {v : EReal} :
    sparseSOSOptVal f B S ≤ v ↔ ∀ lam ∈ sparseSOSFeasibleSet f B S, (lam : EReal) ≤ v := by
  rw [sparseSOSOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Every sparse SOS feasible scalar lower-bounds `sparseSOSOptVal`. -/
theorem le_sparseSOSOptVal_of_mem {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    {lam : ℝ} (hlam : lam ∈ sparseSOSFeasibleSet f B S) :
    (lam : EReal) ≤ sparseSOSOptVal f B S :=
  le_sSup ⟨lam, hlam, rfl⟩

/-- Nonemptiness of `sparseSOSFeasibleSet` implies `⊥ < sparseSOSOptVal`. -/
theorem bot_lt_sparseSOSOptVal_of_nonempty {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (hne : (sparseSOSFeasibleSet f B S).Nonempty) :
    ⊥ < sparseSOSOptVal f B S :=
  let ⟨lam, hlam⟩ := hne
  (EReal.bot_lt_coe lam).trans_le (le_sparseSOSOptVal_of_mem hlam)

/-- The primal sparse moment feasible set
`{y : (σ →₀ ℕ) → ℝ | y 0 = 1 ∧ (S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosSemidef}`. -/
def sparseMomentFeasibleSet (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    Set ((σ →₀ ℕ) → ℝ) :=
  {y | y 0 = 1 ∧ (S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosSemidef}

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.sparseMomentFeasibleSet`. -/
lemma sparseMomentFeasibleSet_def (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    sparseMomentFeasibleSet B S =
      {y | y 0 = 1 ∧ (S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosSemidef} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.sparseMomentFeasibleSet`. -/
@[grind =] theorem mem_sparseMomentFeasibleSet_iff {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} {y : (σ →₀ ℕ) → ℝ} :
    y ∈ sparseMomentFeasibleSet B S ↔
      y 0 = 1 ∧ (S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosSemidef := by
  exact Iff.rfl

/-- Whenever `S` has nonnegative diagonal entries, the sparse moment feasible set is nonempty
(witnessed by the Dirac moment sequence at `0`). -/
theorem sparseMomentFeasibleSet_nonempty {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    (hS : ∀ α : B, 0 ≤ S α α) : (sparseMomentFeasibleSet B S).Nonempty := by
  classical
  let y₀ : (σ →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 1 else 0
  refine ⟨y₀, mem_sparseMomentFeasibleSet_iff.mpr ⟨rfl, ?_⟩⟩
  by_cases h0 : (0 : σ →₀ ℕ) ∈ B
  · let α₀ : B := ⟨0, h0⟩
    let u : B → ℝ := fun α ↦ if α = α₀ then 1 else 0
    have hmat : S ⊙ basisMomentMatrix B (rieszSeqLin y₀) = S α₀ α₀ • Matrix.vecMulVec u u := by
      ext β γ
      simp only [Matrix.hadamard_apply, basisMomentMatrix_apply, rieszSeqLin_monomial, one_mul,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, y₀, u]
      by_cases hβ : β = α₀ <;> by_cases hγ : γ = α₀
      · subst hβ hγ; simp [α₀]
      · subst hβ
        have hne : α₀.1 + γ.1 ≠ 0 := fun hadd ↦ hγ (Subtype.ext (add_eq_zero.mp hadd).2)
        simp [hγ, hne]
      · subst hγ
        have hne : β.1 + α₀.1 ≠ 0 := fun hadd ↦ hβ (Subtype.ext (add_eq_zero.mp hadd).1)
        simp [hβ, hne]
      · have hne : β.1 + γ.1 ≠ 0 := fun hadd ↦ hβ (Subtype.ext (add_eq_zero.mp hadd).1)
        simp [hβ, hne]
    rw [hmat]
    have hu : (Matrix.vecMulVec u u).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
    exact hu.smul (hS α₀)
  · have hmat : S ⊙ basisMomentMatrix B (rieszSeqLin y₀) = 0 := by
      ext β γ
      have hne : β.1 + γ.1 ≠ 0 := fun hadd ↦ h0 ((add_eq_zero.mp hadd).1 ▸ β.2)
      simp [Matrix.hadamard_apply, basisMomentMatrix_apply, y₀, hne]
    rw [hmat]; exact Matrix.PosSemidef.zero

/-- The primal sparse moment optimal value `inf (P^S)` in `EReal` (`⊤` when infeasible). -/
noncomputable def sparseMomentOptVal (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    (S : Matrix B B ℝ) : EReal :=
  sInf ((fun y ↦ (rieszSeqLin y f : EReal)) '' sparseMomentFeasibleSet B S)

/-- Definitional `sInf` formula for `PaperLib.Optimization.SumOfSquares.sparseMomentOptVal`. -/
lemma sparseMomentOptVal_def (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    sparseMomentOptVal f B S =
      sInf ((fun y ↦ (rieszSeqLin y f : EReal)) '' sparseMomentFeasibleSet B S) := by
  rfl

/-- Every sparse moment feasible sequence upper-bounds `sparseMomentOptVal`. -/
theorem sparseMomentOptVal_le_of_mem {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} {y : (σ →₀ ℕ) → ℝ} (hy : y ∈ sparseMomentFeasibleSet B S) :
    sparseMomentOptVal f B S ≤ (rieszSeqLin y f : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- Universal lower-bound characterization of
`PaperLib.Optimization.SumOfSquares.sparseMomentOptVal`. -/
theorem le_sparseMomentOptVal_iff {f : MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} {v : EReal} :
    v ≤ sparseMomentOptVal f B S ↔
      ∀ y ∈ sparseMomentFeasibleSet B S, v ≤ (rieszSeqLin y f : EReal) := by
  rw [sparseMomentOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- When `S` has nonnegative diagonal entries, `sparseMomentOptVal < ⊤`. -/
theorem sparseMomentOptVal_lt_top_of_nonempty (f : MvPolynomial σ ℝ) {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (hS : ∀ α : B, 0 ≤ S α α) :
    sparseMomentOptVal f B S < ⊤ :=
  let ⟨y, hy⟩ := sparseMomentFeasibleSet_nonempty hS
  (sparseMomentOptVal_le_of_mem hy).trans_lt (EReal.coe_lt_top (rieszSeqLin y f))

private lemma trace_hadamard_left {ι : Type*} [Fintype ι] {S Q M : Matrix ι ι ℝ}
    (hsym : S.IsSymm) (hSQ : S ⊙ Q = Q) :
    (Q * (S ⊙ M)).trace = (Q * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hQ : S α β * Q α β = Q α β := congrFun (congrFun hSQ α) β
  rw [hsym.apply α β, ← mul_assoc, mul_comm (Q α β) (S α β), hQ]

/-- **Weak duality for sparse SOS/moment programs**: whenever `S` is symmetric,
`sparseSOSOptVal f B S ≤ sparseMomentOptVal f B S`. -/
theorem sparseSOSOptVal_le_sparseMomentOptVal (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ))
    {S : Matrix B B ℝ} (hsym : S.IsSymm) :
    sparseSOSOptVal f B S ≤ sparseMomentOptVal f B S := by
  refine sparseSOSOptVal_le_iff.mpr fun lam hlam ↦ le_sparseMomentOptVal_iff.mpr fun y hy ↦ ?_
  obtain ⟨Q, hQ, hSQ, hgram⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam
  obtain ⟨hy0, hy_psd⟩ := mem_sparseMomentFeasibleSet_iff.mp hy
  have hgap : rieszSeqLin y f - lam = (Q * (S ⊙ basisMomentMatrix B (rieszSeqLin y))).trace := by
    calc rieszSeqLin y f - lam
      _ = rieszSeqLin y f - rieszSeqLin y (MvPolynomial.C lam) := by
          rw [rieszSeqLin_C, hy0, mul_one]
      _ = rieszSeqLin y (f - MvPolynomial.C lam) := (map_sub _ _ _).symm
      _ = rieszSeqLin y (basisGramPoly Q) := by rw [hgram]
      _ = (Q * basisMomentMatrix B (rieszSeqLin y)).trace :=
          rieszLinearMap_basisGramPoly_eq_trace_mul (rieszSeqLin y) Q
      _ = (Q * (S ⊙ basisMomentMatrix B (rieszSeqLin y))).trace :=
          (trace_hadamard_left hsym hSQ).symm
  exact EReal.coe_le_coe_iff.mpr (sub_nonneg.mp (hgap ▸ hQ.trace_mul_nonneg hy_psd))

/-- Refinement monotonicity of `sparseMomentOptVal` over finite partitions of `B`: if `P₁ ≤ P₂`,
then `sparseMomentOptVal f B (blockMatrixOfFinpartition P₁) ≤
sparseMomentOptVal f B (blockMatrixOfFinpartition P₂)`. -/
theorem sparseMomentOptVal_mono (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) [DecidableEq B]
    {P₁ P₂ : Finpartition (Finset.univ : Finset B)} (hle : P₁ ≤ P₂) :
    sparseMomentOptVal f B (PaperLib.Matrix.blockMatrixOfFinpartition P₁) ≤
      sparseMomentOptVal f B (PaperLib.Matrix.blockMatrixOfFinpartition P₂) := by
  refine le_sparseMomentOptVal_iff.mpr fun y hy ↦ sparseMomentOptVal_le_of_mem ?_
  obtain ⟨hy0, hy_psd⟩ := mem_sparseMomentFeasibleSet_iff.mp hy
  exact mem_sparseMomentFeasibleSet_iff.mpr
    ⟨hy0, PaperLib.Matrix.posSemidef_hadamard_blockMatrixOfFinpartition_of_le hle hy_psd⟩

/-- Entrywise monotonicity of `sparseMomentOptVal` for block-closed symmetric binary patterns
`S₁ ≤ S₂`. -/
theorem sparseMomentOptVal_mono_of_le (f : MvPolynomial σ ℝ) {B : Finset (σ →₀ ℕ)}
    {S₁ S₂ : Matrix B B ℝ} (hsym₁ : S₁.IsSymm)
    (hbin₁ : PaperLib.UnitCommitment.IsBinaryMatrix S₁)
    (hbin₂ : PaperLib.UnitCommitment.IsBinaryMatrix S₂)
    (hbc₁ : PaperLib.Matrix.blockClosure S₁ = S₁) (hle : ∀ α β, S₁ α β ≤ S₂ α β) :
    sparseMomentOptVal f B S₁ ≤ sparseMomentOptVal f B S₂ := by
  have hhad : S₁ ⊙ S₂ = S₁ := by
    ext α β; rw [Matrix.hadamard_apply]
    rcases hbin₁ α β with h0 | h1
    · rw [h0, zero_mul]
    · rcases hbin₂ α β with h0' | h1'
      · exfalso; linarith [hle α β]
      · rw [h1, h1', mul_one]
  have hS₁_psd : S₁.PosSemidef := hbc₁ ▸ PaperLib.Matrix.posSemidef_blockClosure hsym₁
  refine le_sparseMomentOptVal_iff.mpr fun y hy ↦ sparseMomentOptVal_le_of_mem ?_
  obtain ⟨hy0, hy_psd⟩ := mem_sparseMomentFeasibleSet_iff.mp hy
  refine mem_sparseMomentFeasibleSet_iff.mpr ⟨hy0, ?_⟩
  rw [← hhad, Matrix.hadamard_assoc]
  exact hS₁_psd.hadamard hy_psd

/-- Monotonicity of `sparseMomentOptVal` along the unconstrained TSSOS hierarchy. -/
theorem sparseMomentOptVal_tssosUnconMatrix_mono (f : MvPolynomial σ ℝ) (A B : Finset (σ →₀ ℕ))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sparseMomentOptVal f B (tssosUnconMatrix A B k₁) ≤
      sparseMomentOptVal f B (tssosUnconMatrix A B k₂) :=
  sparseMomentOptVal_mono_of_le f (isSymm_tssosUnconMatrix A B k₁)
    (isBinaryMatrix_tssosUnconMatrix A B k₁) (isBinaryMatrix_tssosUnconMatrix A B k₂)
    (blockClosure_tssosUnconMatrix A B k₁) (tssosUnconMatrix_le_of_le A B hk)

/-- Monotonicity of `sparseSOSOptVal` along the unconstrained TSSOS hierarchy. -/
theorem sparseSOSOptVal_tssosUnconMatrix_mono (f : MvPolynomial σ ℝ) (A B : Finset (σ →₀ ℕ))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sparseSOSOptVal f B (tssosUnconMatrix A B k₁) ≤
      sparseSOSOptVal f B (tssosUnconMatrix A B k₂) := by
  refine sparseSOSOptVal_le_iff.mpr fun lam hlam ↦ le_sparseSOSOptVal_of_mem ?_
  obtain ⟨Q, hQ, hSQ, hgram⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam
  exact mem_sparseSOSFeasibleSet_iff.mpr (isSparseSOS_iff.mp (IsSparseSOS.mono_pattern
    (fun _ _ h1 ↦ tssosUnconMatrix_apply_eq_one_of_le A B hk h1)
    (isBinaryMatrix_tssosUnconMatrix A B k₁)
    (isSparseSOS_iff.mpr ⟨Finset.Subset.rfl, Q, hQ, hSQ, hgram⟩))).2

/-! ### Positive-definite Slater moment sequences -/

/-- **Slater positive-definite moment lemma**: for any variable type `σ` and any finite exponent
basis `B : Finset (σ →₀ ℕ)`, there exists a moment sequence `y : (σ →₀ ℕ) → ℝ` normalized by
`y 0 = 1` whose basis moment matrix `basisMomentMatrix B (rieszSeqLin y)` is strictly positive
definite. -/
theorem exists_posDef_basisMomentMatrix (B : Finset (σ →₀ ℕ)) :
    ∃ y : (σ →₀ ℕ) → ℝ, y 0 = 1 ∧ (basisMomentMatrix B (rieszSeqLin y)).PosDef := by
  classical
  by_cases hB : B.Nonempty
  · let V := EuclideanSpace ℝ B
    let phi : (σ → ℝ) → V := fun x ↦ WithLp.toLp 2 (basisMonomialVec B x)
    have hspan : Submodule.span ℝ (Set.range phi) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
      let p : MvPolynomial σ ℝ := ∑ α : B, C (c.ofLp α) * monomial α.1 1
      have hp0 : p = 0 := MvPolynomial.funext fun x ↦ by
        have hinner := (Submodule.mem_orthogonal' (Submodule.span ℝ (Set.range phi)) c).mp hc
          (phi x) (Submodule.subset_span ⟨x, rfl⟩)
        rw [PiLp.inner_apply] at hinner; simp only [map_sum, map_mul, eval_C, p]
        calc ∑ α : B, c.ofLp α * eval x (monomial α.1 1)
          _ = ∑ α : B, (phi x).ofLp α * c.ofLp α :=
              Finset.sum_congr rfl fun _ _ ↦ by
                simp only [phi, basisMonomialVec_apply, mul_comm]
          _ = 0 := by simpa [RCLike.inner_apply, conj_trivial] using hinner
      ext α
      have hcalc : p.coeff α.1 = c.ofLp α := by
        simp only [p, coeff_sum, coeff_C_mul, coeff_monomial]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα; simp [hβα]
        · intro hnot; exact absurd (Finset.mem_univ α) hnot
      simpa only [WithLp.ofLp_zero, Pi.zero_apply] using
        hcalc.symm.trans (by rw [hp0]; simp)
    obtain ⟨s, hs_sub, hs_span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
      (hspan ▸ Module.Finite.fg_top (R := ℝ) (M := V))
    rw [hspan] at hs_span
    have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hs0 ↦ by
      subst hs0; simp only [Finset.coe_empty, Submodule.span_empty] at hs_span
      obtain ⟨α₀, hα₀⟩ := hB
      have he0 : EuclideanSpace.single (⟨α₀, hα₀⟩ : B) (1 : ℝ) ≠ 0 := fun h0 ↦ by
        simpa using congrArg (fun v : V ↦ v.ofLp ⟨α₀, hα₀⟩) h0
      exact he0 ((Submodule.mem_bot ℝ).mp (hs_span ▸ Submodule.mem_top))
    let pts : s → (σ → ℝ) := fun v ↦ (hs_sub v.2).choose
    let y : (σ →₀ ℕ) → ℝ := fun α ↦ (1 / (s.card : ℝ)) * ∑ v : s, eval (pts v) (monomial α 1)
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨y, ?_, Matrix.PosDef.of_dotProduct_mulVec_pos
        (basisMomentMatrix_isHermitian B _) fun c hc ↦ ?_⟩
    · simp only [y, monomial_zero', map_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one, one_div]; exact inv_mul_cancel₀ hcard_pos.ne'
    · rw [star_trivial, dotProduct_basisMomentMatrix_mulVec]
      let p : MvPolynomial σ ℝ := ∑ α : B, C (c α) * monomial α.1 1
      have hry : rieszSeqLin y (p ^ 2) = (1 / (s.card : ℝ)) * ∑ v : s, eval (pts v) (p ^ 2) := by
        rw [rieszSeqLin_apply]; simp_rw [y, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← rieszSeqLin_eq_eval (x := pts v) (y := fun α ↦ eval (pts v) (monomial α 1))
          fun _ _ ↦ rfl, rieszSeqLin_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsq : ∀ v : s, eval (pts v) (p ^ 2) = (inner ℝ v.1 (WithLp.toLp 2 c : V)) ^ 2 := by
        intro v; rw [map_pow]; congr 1; rw [← (hs_sub v.2).choose_spec, PiLp.inner_apply]
        simp only [p, map_sum, map_mul, eval_C, phi, basisMonomialVec_apply,
          RCLike.inner_apply, conj_trivial, pts]
      rw [hry]; simp_rw [hsq]
      have hvc : ∃ v₀ : s, inner ℝ v₀.1 (WithLp.toLp 2 c : V) ≠ 0 := by
        by_contra hno; push Not at hno
        have hmem_orth : (WithLp.toLp 2 c : V) ∈ (⊤ : Submodule ℝ V)ᗮ := by
          rw [hs_span, Submodule.mem_orthogonal']; intro w hw
          refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
            (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
            (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
          rw [real_inner_comm]; exact hno ⟨z, hz⟩
        have hc0 : (WithLp.toLp 2 c : V) = 0 := by simpa using hmem_orth
        exact hc (funext fun α ↦ congrArg (fun v : V ↦ v.ofLp α) hc0)
      obtain ⟨v₀, hv₀⟩ := hvc
      exact mul_pos (one_div_pos.mpr hcard_pos)
        (Finset.sum_pos' (fun v _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩)
  · have hEmpty : IsEmpty B := ⟨fun α ↦ hB ⟨α.1, α.2⟩⟩
    refine ⟨fun _ ↦ 1, rfl, Matrix.PosDef.of_dotProduct_mulVec_pos
      (basisMomentMatrix_isHermitian B _) fun c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩

private lemma posDef_hadamard_of_blockClosure {ι : Type*} [Finite ι] {S M : Matrix ι ι ℝ}
    (hsym : S.IsSymm) (hdiag : ∀ i, S i i = 1) (hbc : PaperLib.Matrix.blockClosure S = S)
    (hM : M.PosDef) : (S ⊙ M).PosDef := by
  classical
  cases nonempty_fintype ι
  have hsym_SM : (S ⊙ M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.hadamard_apply, hsym.apply i j,
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).apply i j]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym_SM fun x hx ↦ ?_
  let P := PaperLib.Matrix.finpartitionOfBlockClosure S hsym hdiag
  have hsum := PaperLib.Matrix.blockMatrixOfFinpartition_eq_sum_vecMulVec P
  rw [PaperLib.Matrix.blockMatrixOfFinpartition_finpartitionOfBlockClosure, hbc] at hsum
  have hquad : star x ⬝ᵥ ((S ⊙ M) *ᵥ x) = ∑ p ∈ P.parts,
      (fun i ↦ if i ∈ p then x i else 0) ⬝ᵥ (M *ᵥ fun i ↦ if i ∈ p then x i else 0) := by
    rw [star_trivial]; conv_lhs =>
      rw [hsum]; simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i ∈ p <;> by_cases hj : j ∈ p <;> simp [hi, hj, mul_comm, mul_left_comm]
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by by_contra hno; push Not at hno; exact hx (funext hno)
  let p₀ := P.part i₀
  have hv₀ : (fun i ↦ if i ∈ p₀ then x i else 0) ≠ 0 := fun h0 ↦ by
    have hmem : i₀ ∈ p₀ := P.mem_part_self.mpr (Finset.mem_univ i₀)
    have hx0 := congrFun h0 i₀; simp [hmem, hi₀] at hx0
  exact Finset.sum_pos' (fun _ _ ↦ by simpa only [star_trivial] using
    hM.posSemidef.dotProduct_mulVec_nonneg _) ⟨p₀, P.part_mem.mpr (Finset.mem_univ i₀),
      by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv₀⟩

/-- Masked positive-definite Slater moment sequence: whenever `S` is symmetric, has all-ones
diagonal, and satisfies `blockClosure S = S`, there exists `y` with `y 0 = 1` and
`(S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosDef`. -/
theorem exists_posDef_hadamard_basisMomentMatrix {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (hsym : S.IsSymm) (hdiag : ∀ α : B, S α α = 1)
    (hbc : PaperLib.Matrix.blockClosure S = S) :
    ∃ y : (σ →₀ ℕ) → ℝ, y 0 = 1 ∧ (S ⊙ basisMomentMatrix B (rieszSeqLin y)).PosDef := by
  obtain ⟨y, hy0, hpd⟩ := exists_posDef_basisMomentMatrix B
  exact ⟨y, hy0, posDef_hadamard_of_blockClosure hsym hdiag hbc hpd⟩

end SparsePrograms

/-! ### Strong conic duality and attainment -/

section StrongDuality

variable {σ : Type*}

private lemma sSup_coe_sub_image (r₀ : ℝ) {T : Set ℝ} (hT : T.Nonempty) :
    sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T) =
      (r₀ : EReal) - sInf ((fun x : ℝ ↦ (x : EReal)) '' T) := by
  refine le_antisymm (sSup_le_iff.mpr <| Set.forall_mem_image.mpr fun x hx ↦
      EReal.sub_le_sub le_rfl (sInf_le ⟨x, hx, rfl⟩)) ?_
  have hne_bot : sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T) ≠ ⊥ :=
    let ⟨x₀, hx₀⟩ := hT
    ne_of_gt ((EReal.bot_lt_coe (r₀ - x₀)).trans_le
      (by rw [EReal.coe_sub]; exact le_sSup ⟨x₀, hx₀, rfl⟩))
  have hinf_bound : ∀ a : ℝ, sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T) = (a : EReal) →
      ((r₀ - a : ℝ) : EReal) ≤ sInf ((fun x : ℝ ↦ (x : EReal)) '' T) := fun a ha ↦
    le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun x hx ↦ by
      have hle_a : ((r₀ - x : ℝ) : EReal) ≤ (a : EReal) := by
        rw [EReal.coe_sub]; exact ha ▸ le_sSup ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hle_a])
  cases hinf : sInf ((fun x : ℝ ↦ (x : EReal)) '' T) using EReal.rec with
  | bot =>
    rw [EReal.coe_sub_bot]; by_contra hlt
    have hlt_top : sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ hlt (htop ▸ le_rfl)
    have hle := hinf_bound _ (EReal.coe_toReal hlt_top.ne hne_bot).symm
    rw [hinf] at hle; exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    obtain ⟨x₀, hx₀⟩ := hT
    exact absurd (hinf ▸ sInf_le ⟨x₀, hx₀, rfl⟩) (not_le_of_gt (EReal.coe_lt_top x₀))
  | coe b =>
    rw [← EReal.coe_sub]; by_contra hlt; push Not at hlt
    let a := (sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T)).toReal
    have ha : sSup ((fun x : ℝ ↦ (r₀ : EReal) - (x : EReal)) '' T) = (a : EReal) :=
      (EReal.coe_toReal (hlt.trans (EReal.coe_lt_top _)).ne hne_bot).symm
    have hle := hinf_bound a ha; rw [hinf, EReal.coe_le_coe_iff] at hle
    linarith [EReal.coe_lt_coe_iff.mp (ha ▸ hlt)]

private lemma sparseSOS_duality_of_not_mem (f : MvPolynomial σ ℝ) {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (hsym : S.IsSymm) (h0B : (0 : σ →₀ ℕ) ∉ B)
    (hne : (sparseSOSFeasibleSet f B S).Nonempty) :
    (∃ lamStar ∈ sparseSOSFeasibleSet f B S,
      ∀ lam ∈ sparseSOSFeasibleSet f B S, lam ≤ lamStar) ∧
      sparseSOSOptVal f B S = sparseMomentOptVal f B S := by
  classical
  have huniq : ∀ lam ∈ sparseSOSFeasibleSet f B S, lam = f.coeff 0 := fun lam hlam ↦ by
    obtain ⟨Q, _, _, hgram⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam
    have hcoeff0 : (basisGramPoly Q).coeff 0 = 0 := by
      rw [coeff_basisGramPoly]
      refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
      simp [show β.1 + γ.1 ≠ 0 from fun h ↦ h0B ((add_eq_zero.mp h).1 ▸ β.2)]
    have hsub : (f - MvPolynomial.C lam).coeff 0 = 0 := hgram ▸ hcoeff0
    have hsub' : f.coeff 0 - lam = 0 := by simpa using hsub
    linarith
  obtain ⟨lam₀, hlam₀⟩ := hne
  have hf0_mem : f.coeff 0 ∈ sparseSOSFeasibleSet f B S := (huniq lam₀ hlam₀) ▸ hlam₀
  have hsos_val : sparseSOSOptVal f B S = (f.coeff 0 : EReal) :=
    le_antisymm (sparseSOSOptVal_le_iff.mpr fun lam hlam ↦
      EReal.coe_le_coe_iff.mpr (huniq lam hlam).le) (le_sparseSOSOptVal_of_mem hf0_mem)
  let y₀ : (σ →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 1 else 0
  have hy₀_mem : y₀ ∈ sparseMomentFeasibleSet B S := by
    refine mem_sparseMomentFeasibleSet_iff.mpr ⟨rfl, ?_⟩
    have hmat : S ⊙ basisMomentMatrix B (rieszSeqLin y₀) = 0 := by
      ext β γ
      simp [Matrix.hadamard_apply, basisMomentMatrix_apply, y₀,
        show β.1 + γ.1 ≠ 0 from fun h ↦ h0B ((add_eq_zero.mp h).1 ▸ β.2)]
    rw [hmat]; exact Matrix.PosSemidef.zero
  have hy₀_val : rieszSeqLin y₀ f = f.coeff 0 := by
    rw [rieszSeqLin_eq_sum_of_zero_outside (T := ({0} : Finset (σ →₀ ℕ)))
      fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.notMem_singleton.mp hα h)]; simp
  exact ⟨⟨f.coeff 0, hf0_mem, fun lam hlam ↦ (huniq lam hlam).le⟩,
    le_antisymm (sparseSOSOptVal_le_sparseMomentOptVal f B hsym)
      ((hy₀_val ▸ sparseMomentOptVal_le_of_mem hy₀_mem).trans hsos_val.symm.le)⟩

private lemma support_subset_tssosNextSupport_of_nonempty {f : MvPolynomial σ ℝ}
    {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S)
    (hdiag : ∀ α : B, S α α = 1) (h0B : (0 : σ →₀ ℕ) ∈ B)
    (hne : (sparseSOSFeasibleSet f B S).Nonempty) :
    f.support ⊆ tssosNextSupport B S := by
  classical
  obtain ⟨_, hlam₀⟩ := hne
  obtain ⟨Q₀, _, hSQ₀, hgram₀⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam₀
  intro α hα
  by_cases hα0 : α = 0
  · exact hα0 ▸ mem_tssosNextSupport_iff.mpr ⟨⟨0, h0B⟩, ⟨0, h0B⟩, hdiag ⟨0, h0B⟩, add_zero 0⟩
  · have hne_coeff : (basisGramPoly Q₀).coeff α ≠ 0 := by
      rw [hgram₀]; simpa [MvPolynomial.coeff_C_of_ne_zero hα0] using mem_support_iff.mp hα
    rw [coeff_basisGramPoly] at hne_coeff
    have hex : ∃ β γ : B, β.1 + γ.1 = α ∧ Q₀ β γ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hne_coeff <| Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        split_ifs with hadd <;> [exact hno β γ hadd; rfl]
    obtain ⟨β, γ, hadd, hQ₀⟩ := hex
    rcases hbin β γ with h0 | h1
    · have hmul := congrFun (congrFun hSQ₀ β) γ
      simp only [Matrix.hadamard_apply, h0, zero_mul] at hmul; exact absurd hmul.symm hQ₀
    · exact mem_tssosNextSupport_iff.mpr ⟨β, γ, h1, hadd⟩

private def maskedSubmodule (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    Submodule ℝ (Matrix.SymmFrobenius B) where
  carrier := {Q | S ⊙ Q.toMatrix = Q.toMatrix}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢; rw [Matrix.hadamard_add, hX, hY]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, Matrix.hadamard_zero]
  smul_mem' r {X} hX := by
    simp only [Set.mem_ofPred_eq, map_smul] at hX ⊢; rw [Matrix.hadamard_smul, hX]

private lemma innerDual_maskedCone {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    (hsym : S.IsSymm) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S)
    (hbc : PaperLib.Matrix.blockClosure S = S) :
    let V := maskedSubmodule B S
    have := FiniteDimensional.completeSpace ℝ V
    let K : ProperCone ℝ V := (ProperCone.psdCone B).comap V.subtypeL
    ProperCone.innerDual (K : Set V) = K := by
  intro V _ K; ext Q; rw [ProperCone.mem_innerDual]
  refine ⟨fun hQ ↦ ?_, fun hQ X hX ↦ ?_⟩
  · change Q.1.toMatrix.PosSemidef
    rw [(Matrix.SymmFrobenius.isSymm_toMatrix Q.1).posSemidef_iff_forall_trace_mul_nonneg]
    intro M hM
    have hM'_sym : (S ⊙ M).IsSymm := by
      ext β γ; simp only [Matrix.transpose_apply, Matrix.hadamard_apply, hsym.apply β γ,
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).apply β γ]
    let X : V := ⟨Matrix.SymmFrobenius.ofIsSymm (S ⊙ M) hM'_sym, by
      change S ⊙ (S ⊙ M) = S ⊙ M; rw [← Matrix.hadamard_assoc, hbin.hadamard_self]⟩
    have hXK : X ∈ K := by
      change (S ⊙ M).PosSemidef; rw [← hbc]
      exact PaperLib.Matrix.posSemidef_hadamard_blockClosure hsym hM
    have hnn := hQ hXK
    rw [Submodule.coe_inner, Matrix.SymmFrobenius.inner_eq_trace_mul] at hnn
    have htr : (X.1.toMatrix * Q.1.toMatrix).trace = (Q.1.toMatrix * M).trace := by
      rw [Matrix.trace_mul_comm]; exact trace_hadamard_left hsym Q.2
    exact htr ▸ hnn
  · rw [Submodule.coe_inner, Matrix.SymmFrobenius.inner_eq_trace_mul]
    exact Matrix.PosSemidef.trace_mul_nonneg hX hQ

private noncomputable def maskedMomentElem {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    (hsym : S.IsSymm) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S) (y : (σ →₀ ℕ) → ℝ) :
    maskedSubmodule B S :=
  ⟨Matrix.SymmFrobenius.ofIsSymm (S ⊙ basisMomentMatrix B (rieszSeqLin y)) (by
    ext β γ; change (S ⊙ _) γ β = (S ⊙ _) β γ
    rw [Matrix.hadamard_apply, Matrix.hadamard_apply, hsym.apply β γ,
      (basisMomentMatrix_isSymm B _).apply β γ]),
    by
      change S ⊙ (S ⊙ basisMomentMatrix B (rieszSeqLin y)) =
        S ⊙ basisMomentMatrix B (rieszSeqLin y)
      rw [← Matrix.hadamard_assoc, hbin.hadamard_self]⟩

private lemma inner_maskedMomentElem {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    (hsym : S.IsSymm) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S)
    (Q : maskedSubmodule B S) (y : (σ →₀ ℕ) → ℝ) :
    inner ℝ Q (maskedMomentElem hsym hbin y) = rieszSeqLin y (basisGramPoly Q.1.toMatrix) := by
  rw [Submodule.coe_inner, Matrix.SymmFrobenius.inner_eq_trace_mul]
  change (Q.1.toMatrix * (S ⊙ basisMomentMatrix B (rieszSeqLin y))).trace = _
  rw [trace_hadamard_left hsym Q.2, rieszLinearMap_basisGramPoly_eq_trace_mul]

private noncomputable def maskedGramEvalMap (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ)
    (suppT₀ : Finset (σ →₀ ℕ)) : maskedSubmodule B S →L[ℝ] EuclideanSpace ℝ suppT₀ :=
  LinearMap.toContinuousLinearMap
    { toFun Q := WithLp.toLp 2 fun α : suppT₀ ↦ (basisGramPoly Q.1.toMatrix).coeff α.1
      map_add' Q₁ Q₂ := by ext α; simp [Submodule.coe_add, basisGramPoly_add]
      map_smul' r Q := by ext α; simp [basisGramPoly_smul] }

private lemma adjoint_maskedGramEvalMap {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    (hsym : S.IsSymm) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S) (suppT₀ : Finset (σ →₀ ℕ))
    (y : EuclideanSpace ℝ suppT₀) :
    (maskedGramEvalMap B S suppT₀).adjoint y = maskedMomentElem hsym hbin (fun α ↦ by
      classical exact if h : α ∈ suppT₀ then y.ofLp ⟨α, h⟩ else 0) := by
  classical
  refine ext_inner_left ℝ fun Q ↦ ?_
  let yExt : (σ →₀ ℕ) → ℝ := fun α ↦ if h : α ∈ suppT₀ then y.ofLp ⟨α, h⟩ else 0
  rw [ContinuousLinearMap.adjoint_inner_right, inner_maskedMomentElem hsym hbin,
    rieszSeqLin_eq_sum_of_zero_outside (T := suppT₀)
      fun α hα ↦ dite_eq_right_iff.mpr fun h ↦ False.elim (hα h),
    PiLp.inner_apply, ← Finset.sum_coe_sort suppT₀]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change y.ofLp α * (basisGramPoly Q.1.toMatrix).coeff α.1 =
    (basisGramPoly Q.1.toMatrix).coeff α.1 * yExt α.1
  simp [yExt, α.2, mul_comm]

private lemma rieszSeqLin_eq_coeff_zero_sub_inner [DecidableEq (σ →₀ ℕ)] {f : MvPolynomial σ ℝ}
    {suppT : Finset (σ →₀ ℕ)} (hf : f.support ⊆ suppT) (h0T : (0 : σ →₀ ℕ) ∈ suppT)
    {w : (σ →₀ ℕ) → ℝ} (hw0 : w 0 = 1) {y : EuclideanSpace ℝ (suppT.erase 0)}
    (hy : ∀ α : suppT.erase 0, y.ofLp α = -w α.1) :
    rieszSeqLin w f =
      f.coeff 0 - inner ℝ (WithLp.toLp 2 fun α : suppT.erase 0 ↦ f.coeff α.1) y := by
  rw [rieszSeqLin_apply]
  calc ∑ α ∈ f.support, f.coeff α * w α
    _ = ∑ α ∈ suppT, f.coeff α * w α :=
        Finset.sum_subset hf fun α _ hα ↦ by simp [notMem_support_iff.mp hα]
    _ = f.coeff 0 * w 0 + ∑ α ∈ suppT.erase 0, f.coeff α * w α :=
        (Finset.add_sum_erase suppT (fun α ↦ f.coeff α * w α) h0T).symm
    _ = f.coeff 0 - inner ℝ (WithLp.toLp 2 fun α : suppT.erase 0 ↦ f.coeff α.1) y := by
        rw [hw0, mul_one, PiLp.inner_apply, ← Finset.sum_coe_sort (suppT.erase 0)]
        have hneg : ∑ α : suppT.erase 0, f.coeff α.1 * w α.1 = -∑ α : suppT.erase 0, inner ℝ
            ((WithLp.toLp 2 fun α : suppT.erase 0 ↦ f.coeff α.1).ofLp α) (y.ofLp α) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp [hy α, RCLike.inner_apply, conj_trivial]; ring
        linarith

private lemma sparseSOS_duality_hsos_img [DecidableEq (σ →₀ ℕ)] (f : MvPolynomial σ ℝ)
    {B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} (hsym : S.IsSymm)
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S) (hf_sub : f.support ⊆ tssosNextSupport B S) :
    let suppT₀ := (tssosNextSupport B S).erase 0
    let A := maskedGramEvalMap B S suppT₀
    let b : EuclideanSpace ℝ suppT₀ := WithLp.toLp 2 fun α : suppT₀ ↦ f.coeff α.1
    let c := maskedMomentElem hsym hbin fun α ↦ if α = 0 then 1 else 0
    let K : ProperCone ℝ (maskedSubmodule B S) :=
      (ProperCone.psdCone B).comap (maskedSubmodule B S).subtypeL
    (fun lam : ℝ ↦ (lam : EReal)) '' sparseSOSFeasibleSet f B S =
      (fun x : ℝ ↦ (f.coeff 0 : EReal) - (x : EReal)) ''
        ((fun Q : maskedSubmodule B S ↦ inner ℝ c Q) '' K.primalFeasible A b) ∧
      ∀ {lam : ℝ} {Q_mat : Matrix B B ℝ}, Q_mat.PosSemidef → S ⊙ Q_mat = Q_mat →
        basisGramPoly Q_mat = f - MvPolynomial.C lam →
        ∃ Q ∈ K.primalFeasible A b, Q.1.toMatrix = Q_mat := by
  classical
  intro suppT₀ A b c K
  have hinner_c : ∀ Q : maskedSubmodule B S,
      inner ℝ c Q = (basisGramPoly Q.1.toMatrix).coeff 0 := fun Q ↦ by
    rw [real_inner_comm, inner_maskedMomentElem hsym hbin, rieszSeqLin_eq_sum_of_zero_outside
      (T := ({0} : Finset (σ →₀ ℕ))) fun α hα ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (Finset.notMem_singleton.mp hα h)]; simp
  have hprimal_iff : ∀ Q : maskedSubmodule B S, Q ∈ K.primalFeasible A b ↔
      Q.1.toMatrix.PosSemidef ∧
        (∀ α ∈ suppT₀, (basisGramPoly Q.1.toMatrix).coeff α = f.coeff α) := fun Q ↦ by
    rw [ProperCone.mem_primalFeasible_iff]; refine and_congr Iff.rfl ⟨fun hAQ α hα ↦ ?_,
      fun hall ↦ ?_⟩
    · simpa [A, maskedGramEvalMap, b] using
        congrArg (fun v : EuclideanSpace ℝ suppT₀ ↦ v.ofLp ⟨α, hα⟩) hAQ
    · ext α; simpa [A, maskedGramEvalMap, b] using hall α.1 α.2
  have hmk : ∀ {lam : ℝ} {Q_mat : Matrix B B ℝ}, Q_mat.PosSemidef → S ⊙ Q_mat = Q_mat →
      basisGramPoly Q_mat = f - MvPolynomial.C lam →
      ∃ Q ∈ K.primalFeasible A b, Q.1.toMatrix = Q_mat := by
    intro lam Q_mat hQ_psd hSQ hgram
    refine ⟨⟨Matrix.SymmFrobenius.ofIsSymm Q_mat
      (Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian), hSQ⟩, ?_, rfl⟩
    rw [hprimal_iff]; refine ⟨hQ_psd, fun α hα ↦ ?_⟩
    change (basisGramPoly Q_mat).coeff α = f.coeff α
    rw [hgram]; simp [MvPolynomial.coeff_C_of_ne_zero (Finset.mem_erase.mp hα).1]
  refine ⟨?_, hmk⟩
  ext z; constructor
  · rintro ⟨lam, hlam, rfl⟩
    obtain ⟨Q_mat, hQ_psd, hSQ, hgram⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam
    obtain ⟨Q, hQ_feas, hQ_eq⟩ := hmk hQ_psd hSQ hgram
    have hinner_val : inner ℝ c Q = f.coeff 0 - lam := by rw [hinner_c, hQ_eq, hgram]; simp
    refine ⟨inner ℝ c Q, ⟨Q, hQ_feas, rfl⟩, ?_⟩
    dsimp only; rw [← EReal.coe_sub]; exact congrArg (fun r : ℝ ↦ (r : EReal)) (by linarith)
  · rintro ⟨x, ⟨Q, hQ_feas, rfl⟩, rfl⟩
    obtain ⟨hQ_psd, hall⟩ := (hprimal_iff Q).mp hQ_feas
    refine ⟨f.coeff 0 - inner ℝ c Q, mem_sparseSOSFeasibleSet_iff.mpr
      ⟨Q.1.toMatrix, hQ_psd, Q.2, ?_⟩, (EReal.coe_sub _ _).symm⟩
    ext α; by_cases hα0 : α = 0
    · subst hα0; rw [hinner_c]; simp
    · conv_rhs => simp [MvPolynomial.coeff_C_of_ne_zero hα0]
      by_cases hαT : α ∈ tssosNextSupport B S
      · exact hall α (Finset.mem_erase.mpr ⟨hα0, hαT⟩)
      · have hf0 : f.coeff α = 0 := notMem_support_iff.mp fun hs ↦ hαT (hf_sub hs)
        have hgram0 : (basisGramPoly Q.1.toMatrix).coeff α = 0 := by
          rw [coeff_basisGramPoly]
          refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
          split_ifs with hadd
          · rcases hbin β γ with h0 | h1
            · have hQ0 := congrFun (congrFun Q.2 β) γ
              simp only [Matrix.hadamard_apply, h0, zero_mul] at hQ0; exact hQ0.symm
            · exact False.elim (hαT (mem_tssosNextSupport_iff.mpr ⟨β, γ, h1, hadd⟩))
          · rfl
        rw [hf0, hgram0]

private lemma sparseSOS_duality_of_mem (f : MvPolynomial σ ℝ) {B : Finset (σ →₀ ℕ)}
    {S : Matrix B B ℝ} (hsym : S.IsSymm) (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S)
    (hdiag : ∀ α : B, S α α = 1) (hbc : PaperLib.Matrix.blockClosure S = S)
    (h0B : (0 : σ →₀ ℕ) ∈ B) (hne : (sparseSOSFeasibleSet f B S).Nonempty) :
    (∃ lamStar ∈ sparseSOSFeasibleSet f B S,
      ∀ lam ∈ sparseSOSFeasibleSet f B S, lam ≤ lamStar) ∧
      sparseSOSOptVal f B S = sparseMomentOptVal f B S := by
  classical
  let suppT : Finset (σ →₀ ℕ) := tssosNextSupport B S
  let suppT₀ : Finset (σ →₀ ℕ) := suppT.erase 0
  have h0T : (0 : σ →₀ ℕ) ∈ suppT :=
    mem_tssosNextSupport_iff.mpr ⟨⟨0, h0B⟩, ⟨0, h0B⟩, hdiag ⟨0, h0B⟩, add_zero 0⟩
  have hf_sub : f.support ⊆ suppT := support_subset_tssosNextSupport_of_nonempty hbin hdiag h0B hne
  let V := maskedSubmodule B S
  have := FiniteDimensional.completeSpace ℝ V
  let K : ProperCone ℝ V := (ProperCone.psdCone B).comap V.subtypeL
  have hK_dual : ProperCone.innerDual (K : Set V) = K := innerDual_maskedCone hsym hbin hbc
  let A := maskedGramEvalMap B S suppT₀
  let b : EuclideanSpace ℝ suppT₀ := WithLp.toLp 2 fun α : suppT₀ ↦ f.coeff α.1
  let e₀ : (σ →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 1 else 0
  let c : V := maskedMomentElem hsym hbin e₀
  let yExt (y : EuclideanSpace ℝ suppT₀) : (σ →₀ ℕ) → ℝ :=
    fun α ↦ if h : α ∈ suppT₀ then y.ofLp ⟨α, h⟩ else 0
  have hc_sub_adj : ∀ y : EuclideanSpace ℝ suppT₀,
      (c - A.adjoint y).1.toMatrix = S ⊙ basisMomentMatrix B (rieszSeqLin (e₀ - yExt y)) := by
    intro y; rw [adjoint_maskedGramEvalMap hsym hbin suppT₀ y]
    ext β γ; rw [Submodule.coe_sub, map_sub, Matrix.sub_apply]
    change (S ⊙ basisMomentMatrix B (rieszSeqLin e₀)) β γ -
      (S ⊙ basisMomentMatrix B (rieszSeqLin (yExt y))) β γ = _
    simp only [Matrix.hadamard_apply, basisMomentMatrix_apply, rieszSeqLin_monomial, one_mul,
      Pi.sub_apply]; ring
  have hmat_neg : ∀ w : (σ →₀ ℕ) → ℝ, w 0 = 1 →
      (c - A.adjoint (WithLp.toLp 2 fun α : suppT₀ ↦ -w α.1)).1.toMatrix =
        S ⊙ basisMomentMatrix B (rieszSeqLin w) := by
    intro w hw0; rw [hc_sub_adj]; ext β γ
    simp only [Matrix.hadamard_apply, basisMomentMatrix_apply, rieszSeqLin_monomial, one_mul]
    rcases hbin β γ with h0 | h1
    · simp [h0]
    · have hmem : β.1 + γ.1 ∈ suppT := mem_tssosNextSupport_iff.mpr ⟨β, γ, h1, rfl⟩
      by_cases h0eq : β.1 + γ.1 = 0
      · have hnot : (0 : σ →₀ ℕ) ∉ suppT₀ := Finset.notMem_erase 0 suppT
        simp [h0eq, e₀, yExt, hnot, hw0]
      · have hmem₀ : β.1 + γ.1 ∈ suppT₀ := Finset.mem_erase.mpr ⟨h0eq, hmem⟩
        simp [e₀, yExt, h0eq, hmem₀]
  have hDualSlater : K.HasDualSlater A c := by
    obtain ⟨y_sl, hy_sl0, hy_sl_pd⟩ := exists_posDef_hadamard_basisMomentMatrix hsym hdiag hbc
    let ybar : EuclideanSpace ℝ suppT₀ := WithLp.toLp 2 fun α : suppT₀ ↦ -y_sl α.1
    refine ⟨ybar, ?_⟩; rw [hK_dual]
    have hsub_int : V.subtypeL (c - A.adjoint ybar) ∈
        interior (ProperCone.psdCone B : Set (Matrix.SymmFrobenius B)) := by
      rw [ProperCone.mem_interior_psdCone_iff]
      change (c - A.adjoint ybar).1.toMatrix.PosDef
      rw [hmat_neg y_sl hy_sl0]; exact hy_sl_pd
    exact interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage V.subtypeL.continuous) hsub_int
  obtain ⟨hsos_img, hmk_primal⟩ := sparseSOS_duality_hsos_img f hsym hbin hf_sub
  have hP_ne : (K.primalFeasible A b).Nonempty :=
    let ⟨_, hlam₀⟩ := hne
    let ⟨_, hQ_psd, hSQ, hgram⟩ := mem_sparseSOSFeasibleSet_iff.mp hlam₀
    let ⟨Q, hQ_feas, _⟩ := hmk_primal hQ_psd hSQ hgram; ⟨Q, hQ_feas⟩
  have hdual_img : (fun y : EuclideanSpace ℝ suppT₀ ↦ (inner ℝ b y : EReal)) '' K.dualFeasible A c =
      (fun x : ℝ ↦ (f.coeff 0 : EReal) - (x : EReal)) ''
        ((fun w ↦ rieszSeqLin w f) '' sparseMomentFeasibleSet B S) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [ProperCone.mem_dualFeasible_iff, hK_dual] at hy
      let w : (σ →₀ ℕ) → ℝ := e₀ - yExt y
      have hnot : (0 : σ →₀ ℕ) ∉ suppT₀ := Finset.notMem_erase 0 suppT
      have hw0 : w 0 = 1 := by simp [w, e₀, yExt, hnot]
      have hw_val := rieszSeqLin_eq_coeff_zero_sub_inner hf_sub h0T hw0 (y := y) fun α ↦ by
        simp [w, e₀, yExt, (Finset.mem_erase.mp α.2).1]
      refine ⟨rieszSeqLin w f, ⟨w, mem_sparseMomentFeasibleSet_iff.mpr
        ⟨hw0, (hc_sub_adj y) ▸ hy⟩, rfl⟩, ?_⟩
      dsimp only; rw [← EReal.coe_sub]
      exact congrArg (fun r : ℝ ↦ (r : EReal)) (by linarith)
    · rintro ⟨_, ⟨w, hw_mem, rfl⟩, rfl⟩
      obtain ⟨hw0, hw_psd⟩ := mem_sparseMomentFeasibleSet_iff.mp hw_mem
      let y : EuclideanSpace ℝ suppT₀ := WithLp.toLp 2 fun α : suppT₀ ↦ -w α.1
      have hy_feas : y ∈ K.dualFeasible A c := by
        rw [ProperCone.mem_dualFeasible_iff, hK_dual]
        change (c - A.adjoint y).1.toMatrix.PosSemidef; rw [hmat_neg w hw0]; exact hw_psd
      have hy_val := rieszSeqLin_eq_coeff_zero_sub_inner hf_sub h0T hw0 (y := y) fun _ ↦ rfl
      refine ⟨y, hy_feas, ?_⟩
      change (inner ℝ b y : EReal) = (f.coeff 0 : EReal) - (rieszSeqLin w f : EReal)
      rw [show inner ℝ b y = f.coeff 0 - rieszSeqLin w f by linarith, ← EReal.coe_sub]
  obtain ⟨Qstar, hQstar_opt, _⟩ :=
    hDualSlater.exists_isPrimalOptimal_of_primalFeasible_nonempty hP_ne
  let lamStar : ℝ := f.coeff 0 - inner ℝ c Qstar
  have hlamStar_mem : lamStar ∈ sparseSOSFeasibleSet f B S := by
    obtain ⟨lam', hlam', heq⟩ := (hsos_img ▸ ⟨inner ℝ c Qstar, ⟨Qstar, hQstar_opt.1, rfl⟩,
      (EReal.coe_sub _ _).symm⟩ :
      (lamStar : EReal) ∈ (fun lam : ℝ ↦ (lam : EReal)) '' sparseSOSFeasibleSet f B S)
    exact EReal.coe_eq_coe_iff.mp heq ▸ hlam'
  have hlamStar_max : ∀ lam ∈ sparseSOSFeasibleSet f B S, lam ≤ lamStar := fun lam hlam ↦ by
    obtain ⟨_, ⟨Q, hQ_feas, rfl⟩, heq⟩ := (hsos_img ▸ ⟨lam, hlam, rfl⟩ :
      (lam : EReal) ∈ (fun x : ℝ ↦ (f.coeff 0 : EReal) - (x : EReal)) ''
        ((fun Q : V ↦ inner ℝ c Q) '' K.primalFeasible A b))
    dsimp only at heq; rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    linarith [hQstar_opt.2 Q hQ_feas]
  have hsos_opt : sparseSOSOptVal f B S = (lamStar : EReal) :=
    le_antisymm (sparseSOSOptVal_le_iff.mpr fun lam hlam ↦
      EReal.coe_le_coe_iff.mpr (hlamStar_max lam hlam)) (le_sparseSOSOptVal_of_mem hlamStar_mem)
  have hmom_ne : ((fun w ↦ rieszSeqLin w f) '' sparseMomentFeasibleSet B S).Nonempty :=
    let ⟨w, hw⟩ := sparseMomentFeasibleSet_nonempty (B := B) (S := S) fun α ↦ by
      rw [hdiag α]; exact zero_le_one
    ⟨rieszSeqLin w f, w, hw, rfl⟩
  have hsub_eq : (f.coeff 0 : EReal) - sparseMomentOptVal f B S =
      ((f.coeff 0 - lamStar : ℝ) : EReal) := by
    have hdual_opt : K.dualOptVal A b c = (f.coeff 0 : EReal) - sparseMomentOptVal f B S := by
      rw [ProperCone.dualOptVal_def, hdual_img, sSup_coe_sub_image (f.coeff 0) hmom_ne,
        sparseMomentOptVal_def, Set.image_image]
    have hprimal_opt : K.primalOptVal A b c = ((f.coeff 0 - lamStar : ℝ) : EReal) := by
      rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hQstar_opt).2]
      exact congrArg (fun r : ℝ ↦ (r : EReal)) (by dsimp [lamStar]; ring)
    exact hdual_opt.symm.trans ((hDualSlater.dualOptVal_eq_primalOptVal (b := b)).trans hprimal_opt)
  have hmom_eq : sparseMomentOptVal f B S = (lamStar : EReal) := by
    cases hmom : sparseMomentOptVal f B S using EReal.rec with
    | bot => rw [hmom, EReal.coe_sub_bot] at hsub_eq; exact absurd hsub_eq (EReal.top_ne_coe _)
    | top => rw [hmom, EReal.sub_top] at hsub_eq; exact absurd hsub_eq (EReal.bot_ne_coe _)
    | coe r =>
      rw [hmom, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hsub_eq
      exact congrArg (fun x : ℝ ↦ (x : EReal)) (by linarith)
  exact ⟨⟨lamStar, hlamStar_mem, hlamStar_max⟩, hsos_opt.trans hmom_eq.symm⟩

/-- **Strong Conic Duality and Attainment for Block-Diagonal Sparse SOS/Moment Programs**:
given a symmetric binary block-closed sparsity pattern `S : Matrix B B ℝ` with all-ones diagonal,
if the sparse SOS program `(P^S)^*` is feasible, then `(P^S)^*` attains its supremum at some
`lamStar ∈ sparseSOSFeasibleSet f B S` and there is zero duality gap
`sparseSOSOptVal f B S = sparseMomentOptVal f B S`. -/
theorem exists_isMax_sparseSOS_and_eq_sparseMomentOptVal (f : MvPolynomial σ ℝ)
    (B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) (hsym : S.IsSymm)
    (hbin : PaperLib.UnitCommitment.IsBinaryMatrix S) (hdiag : ∀ α : B, S α α = 1)
    (hbc : PaperLib.Matrix.blockClosure S = S) (hne : (sparseSOSFeasibleSet f B S).Nonempty) :
    (∃ lamStar ∈ sparseSOSFeasibleSet f B S,
      ∀ lam ∈ sparseSOSFeasibleSet f B S, lam ≤ lamStar) ∧
      sparseSOSOptVal f B S = sparseMomentOptVal f B S := by
  classical
  by_cases h0B : (0 : σ →₀ ℕ) ∈ B
  · exact sparseSOS_duality_of_mem f hsym hbin hdiag hbc h0B hne
  · exact sparseSOS_duality_of_not_mem f hsym h0B hne

/-- Strong conic duality and attainment specialized to any step `k` of the unconstrained TSSOS
matrix hierarchy `tssosUnconMatrix A B k`. -/
theorem exists_isMax_sparseSOS_and_eq_sparseMomentOptVal_tssosUnconMatrix
    (f : MvPolynomial σ ℝ) (A B : Finset (σ →₀ ℕ)) (k : ℕ)
    (hne : (sparseSOSFeasibleSet f B (tssosUnconMatrix A B k)).Nonempty) :
    (∃ lamStar ∈ sparseSOSFeasibleSet f B (tssosUnconMatrix A B k),
      ∀ lam ∈ sparseSOSFeasibleSet f B (tssosUnconMatrix A B k), lam ≤ lamStar) ∧
      sparseSOSOptVal f B (tssosUnconMatrix A B k) =
        sparseMomentOptVal f B (tssosUnconMatrix A B k) :=
  exists_isMax_sparseSOS_and_eq_sparseMomentOptVal f B (tssosUnconMatrix A B k)
    (isSymm_tssosUnconMatrix A B k) (isBinaryMatrix_tssosUnconMatrix A B k)
    (diag_tssosUnconMatrix A B k) (blockClosure_tssosUnconMatrix A B k) hne

/-- Strong conic duality and attainment specialized to the block matrix
`PaperLib.Matrix.blockMatrixOfFinpartition P` of any finite partition `P` of `B`. -/
theorem exists_isMax_sparseSOS_and_eq_sparseMomentOptVal_blockMatrixOfFinpartition
    (f : MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) [DecidableEq B]
    (P : Finpartition (Finset.univ : Finset B))
    (hne : (sparseSOSFeasibleSet f B (PaperLib.Matrix.blockMatrixOfFinpartition P)).Nonempty) :
    (∃ lamStar ∈ sparseSOSFeasibleSet f B (PaperLib.Matrix.blockMatrixOfFinpartition P),
      ∀ lam ∈ sparseSOSFeasibleSet f B (PaperLib.Matrix.blockMatrixOfFinpartition P),
        lam ≤ lamStar) ∧
      sparseSOSOptVal f B (PaperLib.Matrix.blockMatrixOfFinpartition P) =
        sparseMomentOptVal f B (PaperLib.Matrix.blockMatrixOfFinpartition P) :=
  exists_isMax_sparseSOS_and_eq_sparseMomentOptVal f B
    (PaperLib.Matrix.blockMatrixOfFinpartition P)
    (PaperLib.Matrix.isSymm_blockMatrixOfFinpartition P)
    (PaperLib.Matrix.isBinaryMatrix_blockMatrixOfFinpartition P)
    (fun α ↦ congrFun (PaperLib.Matrix.diag_blockMatrixOfFinpartition P) α)
    (PaperLib.Matrix.blockClosure_blockMatrixOfFinpartition P) hne

end StrongDuality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity and exactness witness: for `f = X 0 ^ 4 + X 1 ^ 4 + 1`,
`B = boundedDegreeFinset (Fin 2) 2`, and `A = insert 0 f.support`, the stabilized unconstrained
TSSOS matrix `tssosUnconStabilized A B` is strictly block-sparse (`≠ Matrix.of 1`), achieves
exact sparse SOS equivalence with the dense basis cone, and satisfies strong duality with
`sparseSOSOptVal = sparseMomentOptVal = 1`. -/
private theorem unconstrained_tssos_quartic_finTwo_witness :
    let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 1 ^ 4 + 1
    let B : Finset (Fin 2 →₀ ℕ) := boundedDegreeFinset (Fin 2) 2
    let A : Finset (Fin 2 →₀ ℕ) := insert 0 f.support
    tssosUnconStabilized A B ≠ Matrix.of 1 ∧
      (sparseSOSFeasibleSet f B (tssosUnconStabilized A B)).Nonempty ∧
      (IsSparseSOS A B (tssosUnconStabilized A B) f ↔ IsSparseSOS A B (Matrix.of 1) f) ∧
      sparseSOSOptVal f B (tssosUnconStabilized A B) = 1 ∧
      sparseMomentOptVal f B (tssosUnconStabilized A B) = 1 := by
  classical
  intro f B A
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hX0_2 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 = monomial (2 • e0) 1 := by
    rw [X, monomial_pow, one_pow]
  have hX1_2 : (X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 = monomial (2 • e1) 1 := by
    rw [X, monomial_pow, one_pow]
  have hX0_4 : (X 0 : MvPolynomial (Fin 2) ℝ) ^ 4 = monomial (4 • e0) 1 := by
    rw [X, monomial_pow, one_pow]
  have hX1_4 : (X 1 : MvPolynomial (Fin 2) ℝ) ^ 4 = monomial (4 • e1) 1 := by
    rw [X, monomial_pow, one_pow]
  have he0_deg : e0.degree = 1 := Finsupp.degree_single 0 1
  have he1_deg : e1.degree = 1 := Finsupp.degree_single 1 1
  have h0B : (0 : Fin 2 →₀ ℕ) ∈ B := mem_boundedDegreeFinset_iff.mpr (by simp)
  have he0B : e0 ∈ B := mem_boundedDegreeFinset_iff.mpr (by omega)
  have hA_par : ∀ α ∈ A, parityType α = 0 := fun α hα ↦ by
    rcases Finset.mem_insert.mp hα with rfl | hαf
    · exact parityType_zero
    · rw [mem_support_iff] at hαf
      by_cases h1 : α = 4 • e0
      · subst h1; rw [show 4 • e0 = 2 • (2 • e0) by rw [← mul_nsmul], parityType_two_nsmul]
      · by_cases h2 : α = 4 • e1
        · subst h2; rw [show 4 • e1 = 2 • (2 • e1) by rw [← mul_nsmul], parityType_two_nsmul]
        · have h3 : α = 0 := by_contra fun h3 ↦ hαf <| by
            simp [f, hX0_4, hX1_4, Ne.symm h1, Ne.symm h2]
            simpa only [C_1] using coeff_C_of_ne_zero (R := ℝ) (a := 1) h3
          subst h3; exact parityType_zero
  have hpar_inv : ∀ k : ℕ, (∀ α ∈ tssosUnconSupp A B k, parityType α = 0) ∧
      (∀ β γ : B, tssosUnconMatrix A B k β γ = 1 → parityType β.1 = parityType γ.1) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun α hα ↦ ?_, fun β γ h1 ↦ ?_⟩
      · rcases mem_tssosUnconInitSupport_iff.mp hα with hαA | ⟨β, _, rfl⟩
        · exact hA_par α hαA
        · exact parityType_two_nsmul β
      · rw [tssosUnconMatrix_zero] at h1
        have hβγ : β = γ := by_contra fun hne ↦ by simp [hne] at h1
        subst hβγ; rfl
    | succ k ih =>
      have hstep : ∀ {β γ : B}, β.1 + γ.1 ∈ tssosUnconSupp A B k →
          parityType β.1 = parityType γ.1 := fun {β γ} hmem ↦ by
        have hsum := ih.1 _ hmem; rw [parityType_add] at hsum; ext i
        have hi : (parityType _ i : ZMod 2) + parityType _ i = 0 := congrFun hsum i
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        exact (eq_neg_of_add_eq_zero_left hi).trans (hneg _)
      have hmat : ∀ β γ : B, tssosUnconMatrix A B (k + 1) β γ = 1 →
          parityType β.1 = parityType γ.1 := fun β γ h1 ↦ by
        rw [tssosUnconMatrix_succ, PaperLib.Matrix.blockClosure_apply_eq_one_iff] at h1
        induction h1 with
        | single h => exact hstep ((tssosSupportExtMatrix_apply_eq_one_iff _ _ _ _).mp h)
        | tail _ hbc ih' =>
          exact ih'.trans (hstep ((tssosSupportExtMatrix_apply_eq_one_iff _ _ _ _).mp hbc))
      refine ⟨fun α hα ↦ ?_, hmat⟩
      rw [tssosUnconSupp_succ, mem_tssosNextSupport_iff] at hα
      obtain ⟨β, γ, h1, rfl⟩ := hα
      rw [parityType_add, hmat β γ h1, ← parityType_add, ← two_nsmul, parityType_two_nsmul]
  have hne_ones : tssosUnconStabilized A B ≠ Matrix.of 1 := fun heq ↦ by
    have h1 : tssosUnconMatrix A B (B.card * B.card + 1) ⟨0, h0B⟩ ⟨e0, he0B⟩ = 1 := by
      simpa [tssosUnconStabilized_def] using congrFun (congrFun heq ⟨0, h0B⟩) ⟨e0, he0B⟩
    have h0 := congrFun ((hpar_inv (B.card * B.card + 1)).2 ⟨0, h0B⟩ ⟨e0, he0B⟩ h1) 0
    simp [parityType_apply, e0] at h0
  have h1_mem : (1 : ℝ) ∈ sparseSOSFeasibleSet f B (tssosUnconStabilized A B) := by
    have hsub1 : (f - MvPolynomial.C (1 : ℝ)).support ⊆ A := support_sub_C_subset f 1
    have hdense : IsSparseSOS A B (Matrix.of 1) (f - MvPolynomial.C (1 : ℝ)) := by
      refine isSparseSOS_of_sum_sq_support_subset hsub1 (k := 2)
        (h := fun j : Fin 2 ↦ if j = 0 then X 0 ^ 2 else X 1 ^ 2)
        (by simp [Fin.sum_univ_two, f]; ring) fun j α hα ↦ ?_
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, mem_support_iff, hX0_2, coeff_monomial] at hα
        have hαeq : 2 • e0 = α := by_contra fun hne ↦ by simp [hne] at hα
        rw [← hαeq, mem_boundedDegreeFinset_iff, two_nsmul, map_add]; omega
      · simp only [hj, ↓reduceIte, mem_support_iff, hX1_2, coeff_monomial] at hα
        have hαeq : 2 • e1 = α := by_contra fun hne ↦ by simp [hne] at hα
        rw [← hαeq, mem_boundedDegreeFinset_iff, two_nsmul, map_add]; omega
    exact mem_sparseSOSFeasibleSet_iff.mpr
      (isSparseSOS_iff.mp ((isSparseSOS_tssosUnconStabilized_iff hsub1).mpr hdense)).2
  have hne : (sparseSOSFeasibleSet f B (tssosUnconStabilized A B)).Nonempty := ⟨1, h1_mem⟩
  have hsos_eq : sparseSOSOptVal f B (tssosUnconStabilized A B) = 1 := by
    refine le_antisymm (sparseSOSOptVal_le_iff.mpr fun lam hlam ↦ ?_)
      (le_sparseSOSOptVal_of_mem h1_mem)
    have hsos : IsSparseSOS A B (tssosUnconStabilized A B) (f - MvPolynomial.C lam) :=
      isSparseSOS_iff.mpr ⟨support_sub_C_subset f lam, mem_sparseSOSFeasibleSet_iff.mp hlam⟩
    have hev := hsos.eval_nonneg 0
    simp only [map_sub, map_add, map_pow, eval_X, map_one, eval_C, Pi.zero_apply, f] at hev
    norm_num at hev; exact EReal.coe_le_coe_iff.mpr hev
  have hdual := exists_isMax_sparseSOS_and_eq_sparseMomentOptVal_tssosUnconMatrix
    f A B (B.card * B.card + 1) hne
  exact ⟨hne_ones, hne, isSparseSOS_tssosUnconStabilized_iff (Finset.subset_insert 0 _),
    hsos_eq, hdual.2.symm.trans hsos_eq⟩

/-- Sharpness witness for empty sparse SOS feasibility: for `f = X 0`,
`B = boundedDegreeFinset (Fin 2) 1`, and `S = tssosUnconStabilized (insert 0 f.support) B`,
`sparseSOSFeasibleSet f B S = ∅` and both `sparseSOSOptVal` and `sparseMomentOptVal` equal `⊥`. -/
private theorem unconstrained_tssos_linear_empty_finTwo_witness :
    let f : MvPolynomial (Fin 2) ℝ := X 0
    let B : Finset (Fin 2 →₀ ℕ) := boundedDegreeFinset (Fin 2) 1
    let S : Matrix B B ℝ := tssosUnconStabilized (insert 0 f.support) B
    sparseSOSFeasibleSet f B S = ∅ ∧ sparseSOSOptVal f B S = ⊥ ∧ sparseMomentOptVal f B S = ⊥ := by
  classical
  intro f B S
  have hempty : sparseSOSFeasibleSet f B S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦ by
      have hsos : IsSparseSOS (insert 0 f.support) B S (f - MvPolynomial.C lam) :=
        isSparseSOS_iff.mpr ⟨support_sub_C_subset f lam, mem_sparseSOSFeasibleSet_iff.mp hlam⟩
      have hev := hsos.eval_nonneg ![lam - 1, 0]
      simp only [map_sub, eval_X, eval_C, Matrix.cons_val_zero, f] at hev; linarith
  have hmom_le : ∀ R : ℝ, sparseMomentOptVal f B S ≤ ((-R : ℝ) : EReal) := fun R ↦ by
    let xR : Fin 2 → ℝ := ![-R, 0]
    let yR : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ eval xR (monomial α 1)
    have hyR_mem : yR ∈ sparseMomentFeasibleSet B S := by
      refine mem_sparseMomentFeasibleSet_iff.mpr ⟨by simp [yR], ?_⟩
      have hmat : basisMomentMatrix B (rieszSeqLin yR) =
          Matrix.vecMulVec (basisMonomialVec B xR) (basisMonomialVec B xR) := by
        ext β γ; rw [basisMomentMatrix_apply, rieszSeqLin_monomial, one_mul, Matrix.vecMulVec_apply,
          basisMonomialVec_mul_basisMonomialVec]
      rw [hmat, ← show star (basisMonomialVec B xR) = _ from funext fun _ ↦ star_trivial _]
      exact (posSemidef_tssosUnconMatrix _ _ _).hadamard (Matrix.posSemidef_vecMulVec_self_star _)
    rw [← show rieszSeqLin yR f = -R by rw [rieszSeqLin_eq_eval fun _ _ ↦ rfl]; simp [f, xR]]
    exact sparseMomentOptVal_le_of_mem hyR_mem
  have hmom_bot : sparseMomentOptVal f B S = ⊥ := by
    cases hmom : sparseMomentOptVal f B S using EReal.rec with
    | bot => rfl | top => have h0 := hmom ▸ hmom_le 0; norm_num at h0
    | coe r => have hle := hmom ▸ hmom_le (1 - r); rw [EReal.coe_le_coe_iff] at hle; linarith
  exact ⟨hempty, sparseSOSOptVal_eq_bot_of_empty hempty, hmom_bot⟩

end Witnesses

end PaperLib.Optimization.SumOfSquares
