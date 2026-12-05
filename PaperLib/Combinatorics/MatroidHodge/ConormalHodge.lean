module

public import PaperLib.Combinatorics.MatroidHodge.BinomialShift
public import PaperLib.Combinatorics.MatroidHodge.ChowHodge
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.MatroidHodge.ConormalDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conormal Fan Hodge Theory, Brylawski, Dawson, and Welsh–Mason Inequalities

Develops the canonical conormal Kähler realization predicate `Matroid.HasConormalKahlerAlgebra`
with its (under standard Lean axioms) window extraction
(`Matroid.HasConormalKahlerAlgebra.reducedWhitneyCount_props`),
(under standard Lean axioms) uniform base cases (`U_{1,2}`, `U_{2,3}`), Boolean boundary witness
(`freeOn`), sharpness
counterexamples for the loopless, coloopless, and nonempty hypotheses, and (Lean with standard
axioms) internal
zero-freeness of independent-set counts (`Matroid.hasNoInternalZerosFin_indepCount`). Proves the
Ardila–Denham–Huh conormal Kähler package theorem (`Matroid.conormal_critical_hodge`) and
derives the Brylawski inequalities for reduced Whitney counts, top-heaviness and flawlessness of
unsigned Whitney numbers of the first kind, Dawson's inequalities for independent-set `h`-vectors,
and the Welsh–Mason log-concavity, unimodality, top-heaviness, and flawlessness theorems for all
finite matroids.

## Main declarations
- `Matroid.HasConormalKahlerAlgebra`, `Matroid.hasConormalKahlerAlgebra_def`,
  `Matroid.hasConormalKahlerAlgebra_iff`,
  `Matroid.HasConormalKahlerAlgebra.reducedWhitneyCount_props`.
- `Matroid.hasConormalKahlerAlgebra_unif_one_two`,
  `Matroid.hasConormalKahlerAlgebra_unif_two_three`,
  `Matroid.reducedWhitneyCount_freeOn_props`,
  `Matroid.not_hasConormalKahlerAlgebra_loop_pair`,
  `Matroid.not_hasConormalKahlerAlgebra_freeOn_two`,
  `Matroid.not_hasConormalKahlerAlgebra_emptyOn`,
  `Matroid.hasNoInternalZerosFin_indepCount`.
- `Matroid.conormal_critical_hodge`.
- `Matroid.reducedWhitneyCount_nonneg`, `Matroid.isLogConcaveFin_reducedWhitneyCount`,
  `Matroid.hasNoInternalZerosFin_reducedWhitneyCount`,
  `Matroid.isUnimodalFin_reducedWhitneyCount`.
- `Matroid.isTopHeavyFin_unsignedWhitneyFirst`, `Matroid.isFlawlessFin_unsignedWhitneyFirst`.
- `Matroid.indepHVector_nonneg`, `Matroid.isLogConcaveFin_indepHVector`,
  `Matroid.hasNoInternalZerosFin_indepHVector`, `Matroid.isUnimodalFin_indepHVector`.
- `Matroid.isLogConcaveFin_indepCount`, `Matroid.isUnimodalFin_indepCount`,
  `Matroid.isTopHeavyFin_indepCount`, `Matroid.isFlawlessFin_indepCount`.
-/

@[expose] public section

open Set Finset Polynomial

namespace Matroid

/-! ### 1. standard Lean axioms Conormal Kähler Algebra Predicate and Window Extraction -/

section StandardAxiomsConormal
variable {α : Type*}
/-- A matroid `M` admits a **conormal Kähler algebra** if `2 ≤ M.E.ncard` and there exists a
nontrivial finite-piece internally `ℕ`-graded commutative `ℝ`-algebra `(A, 𝒜)` vanishing in degree
`|E(M)| - 1`, equipped with an orientation `deg : 𝒜 (|E(M)| - 2) →ₗ[ℝ] ℝ` and an ample class
`ℓ ∈ 𝒜 1` satisfying the Kähler package, together with a Lorentzian nef pair `(δ, γ)` in `𝒜 1`
whose mixed intersection numbers equal `[X^{|E(M)| - 1 - k}] T_M(X, 0)` for
`0 ≤ k ≤ |E(M)| - 2`. -/
def HasConormalKahlerAlgebra (M : Matroid α) : Prop :=
  2 ≤ M.E.ncard ∧
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
    (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
    (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
    (deg : 𝒜 (M.E.ncard - 2) →ₗ[ℝ] ℝ)
    (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
    (δ γ : A) (hδ : δ ∈ 𝒜 1) (hγ : γ ∈ 𝒜 1),
    𝒜 (M.E.ncard - 2 + 1) = ⊥ ∧
    GradedAlgebra.SatisfiesKahlerPackage 𝒜 (M.E.ncard - 2) deg hℓ ∧
    GradedAlgebra.IsLorentzianNefPair 𝒜 (M.E.ncard - 2) deg hδ hγ ∧
    ∀ (k : ℕ) (hk : k ≤ M.E.ncard - 2),
      GradedAlgebra.mixedIntersection 𝒜 (M.E.ncard - 2) deg hδ hγ k hk =
        ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
          (M.E.ncard - 1 - k) : ℝ)

/-- Definitional unfolding of `Matroid.HasConormalKahlerAlgebra`. -/
lemma hasConormalKahlerAlgebra_def (M : Matroid α) :
    M.HasConormalKahlerAlgebra =
      (2 ≤ M.E.ncard ∧
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
        (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
        (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
        (deg : 𝒜 (M.E.ncard - 2) →ₗ[ℝ] ℝ)
        (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
        (δ γ : A) (hδ : δ ∈ 𝒜 1) (hγ : γ ∈ 𝒜 1),
        𝒜 (M.E.ncard - 2 + 1) = ⊥ ∧
        GradedAlgebra.SatisfiesKahlerPackage 𝒜 (M.E.ncard - 2) deg hℓ ∧
        GradedAlgebra.IsLorentzianNefPair 𝒜 (M.E.ncard - 2) deg hδ hγ ∧
        ∀ (k : ℕ) (hk : k ≤ M.E.ncard - 2),
          GradedAlgebra.mixedIntersection 𝒜 (M.E.ncard - 2) deg hδ hγ k hk =
            ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
              (M.E.ncard - 1 - k) : ℝ)) := rfl

/-- Unfolding equivalence for `Matroid.HasConormalKahlerAlgebra`. -/
@[simp, grind =]
lemma hasConormalKahlerAlgebra_iff {M : Matroid α} :
    M.HasConormalKahlerAlgebra ↔
      2 ≤ M.E.ncard ∧
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℝ A) (_ : Nontrivial A)
        (𝒜 : ℕ → Submodule ℝ A) (_ : GradedAlgebra 𝒜)
        (_ : ∀ k, FiniteDimensional ℝ (𝒜 k))
        (deg : 𝒜 (M.E.ncard - 2) →ₗ[ℝ] ℝ)
        (ℓ : A) (hℓ : ℓ ∈ 𝒜 1)
        (δ γ : A) (hδ : δ ∈ 𝒜 1) (hγ : γ ∈ 𝒜 1),
        𝒜 (M.E.ncard - 2 + 1) = ⊥ ∧
        GradedAlgebra.SatisfiesKahlerPackage 𝒜 (M.E.ncard - 2) deg hℓ ∧
        GradedAlgebra.IsLorentzianNefPair 𝒜 (M.E.ncard - 2) deg hδ hγ ∧
        ∀ (k : ℕ) (hk : k ≤ M.E.ncard - 2),
          GradedAlgebra.mixedIntersection 𝒜 (M.E.ncard - 2) deg hδ hγ k hk =
            ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
              (M.E.ncard - 1 - k) : ℝ) := Iff.rfl

private lemma one_le_rank_of_nonempty_loopless (M : Matroid α) [M.Finite] [M.Nonempty]
    [M.Loopless] : 1 ≤ M.rank := by
  obtain ⟨e, he⟩ := M.ground_nonempty
  have hnl : M.IsNonloop e :=
    isNonloop_of_not_isLoop he (loopless_iff_forall_not_isLoop.mp ‹M.Loopless› e he)
  have hle := M.rk_le_rank {e}
  rwa [hnl.indep.rk_eq_ncard, ncard_singleton] at hle

/-- Under standard Lean axioms, window extraction: if a finite nonempty loopless coloopless
matroid `M` satisfies
`M.HasConormalKahlerAlgebra`, then its reduced Whitney counts `(w'_0(M), …, w'_{r(M) - 1}(M))` on
`Fin M.rank` are nonnegative, log-concave, and free of internal zeros. -/
theorem HasConormalKahlerAlgebra.reducedWhitneyCount_props {M : Matroid α} [M.Finite]
    [M.Nonempty] [M.Loopless] [M.dual.Loopless] (h : M.HasConormalKahlerAlgebra) :
    (∀ i : Fin M.rank, 0 ≤ M.reducedWhitneyCount i.1) ∧
    IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) ∧
    HasNoInternalZerosFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) := by
  have hdual_ne : M✶.Nonempty := ⟨by rw [dual_ground]; exact M.ground_nonempty⟩
  have hr1 : 1 ≤ M.rank := one_le_rank_of_nonempty_loopless M
  have hrd1 : 1 ≤ M✶.rank := one_le_rank_of_nonempty_loopless M✶
  have hsum := M.rank_add_dual_rank
  have hrlt : M.rank < M.E.ncard := by omega
  rcases h with ⟨hcard, A, _, _, _, 𝒜, _, _, deg, ℓ, hℓ, δ, γ, hδ, hγ, _, _, hLNP, hmix⟩
  let d : ℕ := M.E.ncard - 2
  let offset : ℕ := M.E.ncard - 1 - M.rank
  have hbound : offset + M.rank ≤ d + 1 := by omega
  have hwin_eq : ∀ i : Fin M.rank,
      GradedAlgebra.mixedIntersection 𝒜 d deg hδ hγ (offset + i.1)
        (Nat.lt_succ_iff.mp (show offset + i.1 < d + 1 by omega)) =
        (M.reducedWhitneyCount i.1 : ℝ) := fun i ↦ by
    rw [hmix (offset + i.1) (by omega), reducedWhitneyCount_def, ite_eq_left i.2.le]
    congr 2; omega
  have hlc_win := hLNP.isLogConcaveFin_mixedIntersection.window offset M.rank hbound
  have hnoz_win := hLNP.hasNoInternalZerosFin_mixedIntersection.window offset M.rank hbound
  refine ⟨fun i ↦ ?_, fun k hk ↦ ?_, fun i j k hij hjk hai hak ↦ ?_⟩
  · have hnn := hLNP.mixedIntersection_nonneg (offset + i.1) (by omega)
    rw [hwin_eq i] at hnn; exact_mod_cast hnn
  · have hstep := hlc_win k hk; dsimp only at hstep ⊢
    rw [hwin_eq ⟨k, by omega⟩, hwin_eq ⟨k + 2, hk⟩, hwin_eq ⟨k + 1, by omega⟩] at hstep
    exact_mod_cast hstep
  · have hpos := hnoz_win hij hjk
      (by dsimp only; rw [hwin_eq i]; exact_mod_cast hai)
      (by dsimp only; rw [hwin_eq k]; exact_mod_cast hak)
    dsimp only at hpos; rw [hwin_eq j] at hpos; exact_mod_cast hpos

/-! ### 2. Base Cases (under standard Lean axioms), Sharpness Counterexamples, and Internal
Zero-Freeness -/

private lemma nontrivial_truncPoly (d : ℕ) : Nontrivial (GradedAlgebra.TruncPoly ℝ d) :=
  ⟨0, 1, fun h01 ↦ zero_ne_one (α := ℝ) <| by
    have hc := congrArg (GradedAlgebra.truncPolyCoeff ℝ d 0 (Nat.zero_le d)) h01
    rwa [map_zero, show (1 : GradedAlgebra.TruncPoly ℝ d) =
      Ideal.Quotient.mk (GradedAlgebra.truncPolyIdeal ℝ d) 1 from rfl,
      GradedAlgebra.truncPolyCoeff_mk, AddMonoidAlgebra.coeff_one_zero (M := ℕ)] at hc⟩

private lemma finiteDimensional_truncPolyPiece (d k : ℕ) :
    FiniteDimensional ℝ (GradedAlgebra.truncPolyPiece ℝ d k) := by
  by_cases hk : k ≤ d
  · exact (GradedAlgebra.truncPolyPieceEquiv ℝ d k hk).finiteDimensional
  · rw [GradedAlgebra.truncPolyPiece_eq_bot_of_gt ℝ d (by omega)]; infer_instance

private lemma mixedIntersection_truncPoly (d k : ℕ) (hk : k ≤ d) :
    GradedAlgebra.mixedIntersection (GradedAlgebra.truncPolyPiece ℝ d) d
      (GradedAlgebra.truncPolyDeg ℝ d) (GradedAlgebra.truncPolyClass_mem_one ℝ d)
      (GradedAlgebra.truncPolyClass_mem_one ℝ d) k hk = 1 := by
  rw [GradedAlgebra.mixedIntersection_apply,
    show (⟨GradedAlgebra.truncPolyClass ℝ d ^ (d - k) * GradedAlgebra.truncPolyClass ℝ d ^ k,
      GradedAlgebra.mixed_pow_mul_mem_top (GradedAlgebra.truncPolyPiece ℝ d) d
        (GradedAlgebra.truncPolyClass_mem_one ℝ d)
        (GradedAlgebra.truncPolyClass_mem_one ℝ d) hk⟩ : GradedAlgebra.truncPolyPiece ℝ d d) =
      ⟨GradedAlgebra.truncPolyClass ℝ d ^ d,
        GradedAlgebra.pow_mem_of_mem_one (GradedAlgebra.truncPolyPiece ℝ d)
          (GradedAlgebra.truncPolyClass_mem_one ℝ d) d⟩ by
      ext; change GradedAlgebra.truncPolyClass ℝ d ^ (d - k) *
        GradedAlgebra.truncPolyClass ℝ d ^ k = GradedAlgebra.truncPolyClass ℝ d ^ d
      rw [← pow_add, Nat.sub_add_cancel hk],
    GradedAlgebra.truncPolyDeg_pow]

private lemma hasConormalKahlerAlgebra_of_coeff_eq_one {M : Matroid α}
    (hcard : 2 ≤ M.E.ncard)
    (hcoeff : ∀ k ≤ M.E.ncard - 2,
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff
        (M.E.ncard - 1 - k) = 1) : M.HasConormalKahlerAlgebra := by
  let d : ℕ := M.E.ncard - 2
  refine ⟨hcard, GradedAlgebra.TruncPoly ℝ d, inferInstance, inferInstance, nontrivial_truncPoly d,
    GradedAlgebra.truncPolyPiece ℝ d, GradedAlgebra.truncPolyGradedAlgebra ℝ d,
    finiteDimensional_truncPolyPiece d, GradedAlgebra.truncPolyDeg ℝ d,
    GradedAlgebra.truncPolyClass ℝ d, GradedAlgebra.truncPolyClass_mem_one ℝ d,
    GradedAlgebra.truncPolyClass ℝ d, GradedAlgebra.truncPolyClass ℝ d,
    GradedAlgebra.truncPolyClass_mem_one ℝ d, GradedAlgebra.truncPolyClass_mem_one ℝ d,
    GradedAlgebra.truncPolyPiece_eq_bot_of_gt ℝ d (Nat.lt_succ_self d),
    GradedAlgebra.satisfiesKahlerPackage_truncPoly ℝ d,
    GradedAlgebra.isLorentzianNefPair_truncPoly d, fun k hk ↦ ?_⟩
  rw [mixedIntersection_truncPoly d k hk, hcoeff k hk, Int.cast_one]

private lemma unif_not_isLoop_local {k n : ℕ} (hk : 1 ≤ k) (x : Fin (n + 1)) :
    ¬ (unif k (n + 1)).IsLoop x := by
  rw [not_isLoop_iff (by simp), ← indep_singleton, unif_indep_iff, encard_singleton]
  exact Nat.cast_le.mpr hk

private lemma unif_not_isColoop_local {k n : ℕ} (hkn : k ≤ n) (x : Fin (n + 1)) :
    ¬ (unif k (n + 1)).IsColoop x := by
  rw [isColoop_iff_forall_mem_isBase]; push Not
  have hsub_card : (univ \ {x} : Set (Fin (n + 1))).encard = n := by
    rw [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj]
    have h1 := ncard_sdiff_singleton_add_one (Set.mem_univ x) (Set.toFinite _)
    have h2 : (univ : Set (Fin (n + 1))).ncard = n + 1 := by simp
    omega
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_encard_eq (s := univ \ {x})
    (hsub_card ▸ Nat.cast_le.mpr hkn)
  exact ⟨B, (unif_isBase_iff (Nat.le_succ_of_le hkn)).mpr hBcard, fun hxB ↦ (hBsub hxB).2 rfl⟩

private lemma tuttePoly_unif_one_two :
    (unif 1 2).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop (Set.mem_univ (0 : Fin 2))
      (unif_not_isLoop_local le_rfl 0) (unif_not_isColoop_local le_rfl 0),
    (unifDeleteElemIso 1 1 (0 : Fin 2)).tuttePoly_eq,
    (unifContractElemIso 0 1 (0 : Fin 2)).tuttePoly_eq]
  have h11 : (unif 1 1).tuttePoly = MvPolynomial.X 0 := by
    rw [unif_def, unifOn_eq_freeOn (by simp), tuttePoly_freeOn Set.finite_univ]; simp
  have h01 : (unif 0 1).tuttePoly = MvPolynomial.X 1 := by
    have hL : (unif 0 1).IsLoop (0 : Fin 1) := by
      rw [unif_def, unifOn_zero, loopyOn_isLoop_iff]; exact Set.mem_univ 0
    have hdel : ((unif 0 1) ＼ {(0 : Fin 1)}).E = ∅ := by
      rw [delete_ground, unif_ground]; ext x; simp [Fin.eq_zero x]
    rw [hL.tuttePoly_eq, ground_eq_empty_iff.mp hdel, emptyOn_tuttePoly, mul_one]
  rw [h11, h01]

private lemma tuttePoly_unif_two_three :
    (unif 2 3).tuttePoly = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop (Set.mem_univ (0 : Fin 3))
      (unif_not_isLoop_local (by omega) 0) (unif_not_isColoop_local le_rfl 0),
    (unifDeleteElemIso 2 2 (0 : Fin 3)).tuttePoly_eq,
    (unifContractElemIso 1 2 (0 : Fin 3)).tuttePoly_eq, tuttePoly_unif_one_two,
    unif_def, unifOn_eq_freeOn (by simp), tuttePoly_freeOn Set.finite_univ]
  simp [add_assoc]

/-- **Base Case (under standard Lean axioms) 1 (`U_{1,2}`, `d = 0`)**: the uniform matroid `unif 1
  2`
satisfies
`HasConormalKahlerAlgebra` via `TruncPoly ℝ 0`. -/
theorem hasConormalKahlerAlgebra_unif_one_two : (unif 1 2).HasConormalKahlerAlgebra := by
  have hcard : (unif 1 2).E.ncard = 2 := by simp
  refine hasConormalKahlerAlgebra_of_coeff_eq_one (by omega) fun k hk ↦ ?_
  rw [hcard] at hk ⊢; obtain rfl : k = 0 := by omega
  rw [tuttePoly_unif_one_two, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
  simp

/-- **Base Case (under standard Lean axioms) 2 (`U_{2,3}`, `d = 1`)**: the uniform matroid `unif 2
  3`
satisfies
`HasConormalKahlerAlgebra` via `TruncPoly ℝ 1`. -/
theorem hasConormalKahlerAlgebra_unif_two_three : (unif 2 3).HasConormalKahlerAlgebra := by
  have hcard : (unif 2 3).E.ncard = 3 := by simp
  refine hasConormalKahlerAlgebra_of_coeff_eq_one (by omega) fun k hk ↦ ?_
  rw [hcard] at hk ⊢
  rw [tuttePoly_unif_two_three, map_add, map_add, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    add_zero]
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp [coeff_X_pow, coeff_X]

/-- **Base Case (under standard Lean axioms) 3 (Boolean Boundary `freeOn E`)**: for every finite set
`E`, the reduced
Whitney counts of `freeOn E` on `Fin (freeOn E).rank` are nonnegative, log-concave, and free of
internal zeros. -/
theorem reducedWhitneyCount_freeOn_props {E : Set α} (hE : E.Finite) :
    (∀ i : Fin (freeOn E).rank, 0 ≤ (freeOn E).reducedWhitneyCount i.1) ∧
    IsLogConcaveFin (fun i : Fin (freeOn E).rank ↦ (freeOn E).reducedWhitneyCount i.1) ∧
    HasNoInternalZerosFin (fun i : Fin (freeOn E).rank ↦ (freeOn E).reducedWhitneyCount i.1) := by
  refine ⟨fun i ↦ ?_, fun k hk ↦ ?_, fun i j k hij hjk hai hak ↦ ?_⟩
  · rw [reducedWhitneyCount_freeOn hE]; split_ifs <;> norm_num
  · dsimp only
    rw [reducedWhitneyCount_freeOn hE (k + 2), ite_eq_right (by omega), mul_zero]
    exact sq_nonneg _
  · dsimp only at hai hak ⊢
    rw [reducedWhitneyCount_freeOn hE] at hai hak ⊢
    have hi0 : i.1 = 0 := by
      by_contra hne0; rw [ite_eq_right hne0] at hai; exact lt_irrefl 0 hai
    have hk0 : k.1 = 0 := by
      by_contra hne0; rw [ite_eq_right hne0] at hak; exact lt_irrefl 0 hak
    have hj0 : j.1 = 0 := by
      have h1 : i.1 ≤ j.1 := hij; have h2 : j.1 ≤ k.1 := hjk; omega
    rw [ite_eq_left hj0]; exact zero_lt_one

private lemma not_hasConormalKahlerAlgebra_of_ncard_two_coeff_zero {M : Matroid α}
    (hcard : M.E.ncard = 2)
    (hcoeff : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] M.tuttePoly).coeff 1 = 0) :
    ¬ M.HasConormalKahlerAlgebra := by
  rintro ⟨_, A, _, _, _, 𝒜, _, _, deg, ℓ, hℓ, δ, γ, hδ, hγ, hvan, hKP, _, hmix⟩
  have hpos := GradedAlgebra.deg_pow_pos_of_satisfiesKahlerPackage 𝒜 (M.E.ncard - 2) hvan hKP
  have h0 := hmix 0 (Nat.zero_le _)
  rw [GradedAlgebra.mixedIntersection_apply, show M.E.ncard - 1 - 0 = 1 by omega, hcoeff,
    Int.cast_zero] at h0
  rw [show (⟨ℓ ^ (M.E.ncard - 2),
      GradedAlgebra.pow_mem_of_mem_one 𝒜 hℓ (M.E.ncard - 2)⟩ : 𝒜 (M.E.ncard - 2)) =
      ⟨δ ^ (M.E.ncard - 2 - 0) * γ ^ 0,
        GradedAlgebra.mixed_pow_mul_mem_top 𝒜 (M.E.ncard - 2) hδ hγ (Nat.zero_le _)⟩ by
      ext; simp [hcard], h0] at hpos
  exact lt_irrefl 0 hpos

private lemma loopless_freeOn (E : Set α) : (freeOn E).Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun _ hx hL ↦
    (indep_singleton.mp (freeOn_indep (singleton_subset_iff.mpr hx))).not_isLoop hL

/-- **Sharpness Counterexample 1 (Loopless Hypothesis)**: `loopyOn Set.univ` on `Fin 2` is finite,
nonempty, and coloopless (`M✶.Loopless`), yet fails both `M.Loopless` and
`M.HasConormalKahlerAlgebra`. -/
theorem not_hasConormalKahlerAlgebra_loop_pair :
    (loopyOn (Set.univ : Set (Fin 2))).Nonempty ∧
    (loopyOn (Set.univ : Set (Fin 2)))✶.Loopless ∧
    ¬ (loopyOn (Set.univ : Set (Fin 2))).Loopless ∧
    ¬ (loopyOn (Set.univ : Set (Fin 2))).HasConormalKahlerAlgebra := by
  have hL0 : (loopyOn (Set.univ : Set (Fin 2))).IsLoop (0 : Fin 2) :=
    loopyOn_isLoop_iff.mpr (Set.mem_univ 0)
  have hnotL : ¬ (loopyOn (Set.univ : Set (Fin 2))).Loopless := fun hL ↦
    loopless_iff_forall_not_isLoop.mp hL 0 (Set.mem_univ 0) hL0
  have hdualL : (loopyOn (Set.univ : Set (Fin 2)))✶.Loopless := by
    rw [loopyOn_dual_eq]; exact loopless_freeOn _
  have hcoeff : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)]
      (loopyOn (Set.univ : Set (Fin 2))).tuttePoly).coeff 1 = 0 := by
    rw [hL0.tuttePoly_eq, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, coeff_zero]
  exact ⟨⟨⟨0, Set.mem_univ 0⟩⟩, hdualL, hnotL,
    not_hasConormalKahlerAlgebra_of_ncard_two_coeff_zero (by simp) hcoeff⟩

/-- **Sharpness Counterexample 2 (Coloopless Hypothesis)**: `freeOn Set.univ` on `Fin 2` is finite,
nonempty, and loopless, yet fails both `M✶.Loopless` and `M.HasConormalKahlerAlgebra`. -/
theorem not_hasConormalKahlerAlgebra_freeOn_two :
    (freeOn (Set.univ : Set (Fin 2))).Nonempty ∧
    (freeOn (Set.univ : Set (Fin 2))).Loopless ∧
    ¬ (freeOn (Set.univ : Set (Fin 2)))✶.Loopless ∧
    ¬ (freeOn (Set.univ : Set (Fin 2))).HasConormalKahlerAlgebra := by
  have hnotDualL : ¬ (freeOn (Set.univ : Set (Fin 2)))✶.Loopless := fun hL ↦ by
    rw [freeOn_dual_eq] at hL
    exact loopless_iff_forall_not_isLoop.mp hL 0 (Set.mem_univ 0)
      (loopyOn_isLoop_iff.mpr (Set.mem_univ 0))
  have hcoeff : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)]
      (freeOn (Set.univ : Set (Fin 2))).tuttePoly).coeff 1 = 0 := by
    rw [tuttePoly_freeOn Set.finite_univ, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]
    simp [coeff_X_pow]
  exact ⟨⟨⟨0, Set.mem_univ 0⟩⟩, loopless_freeOn _, hnotDualL,
    not_hasConormalKahlerAlgebra_of_ncard_two_coeff_zero (by simp) hcoeff⟩

/-- **Sharpness Counterexample 3 (Nonempty Hypothesis)**: `emptyOn Empty` is finite, loopless, and
coloopless, yet fails both `Nonempty` and `HasConormalKahlerAlgebra` (since `|E| = 0 < 2`). -/
theorem not_hasConormalKahlerAlgebra_emptyOn :
    (emptyOn Empty).Loopless ∧
    (emptyOn Empty)✶.Loopless ∧
    ¬ (emptyOn Empty).Nonempty ∧
    ¬ (emptyOn Empty).HasConormalKahlerAlgebra := by
  refine ⟨loopless_iff_forall_not_isLoop.mpr fun _ h ↦ h.elim,
    loopless_iff_forall_not_isLoop.mpr fun _ h ↦ h.elim,
    fun h ↦ h.ground_nonempty.elim fun _ hx ↦ hx,
    fun h ↦ by have hcard := h.1; simp at hcard⟩

/-- Under standard Lean axioms, internal zero-freeness of independent-set counts `(I_0(M), …,
I_{r(M)}(M))` for every
finite matroid `M`. -/
theorem hasNoInternalZerosFin_indepCount (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) :=
  hasNoInternalZerosFin_of_pos fun i ↦ indepCount_pos_of_le_rank (Nat.lt_succ_iff.mp i.2)
end StandardAxiomsConormal

/-! ### 3. Canonical Ardila–Denham–Huh Conormal Hodge Theorem -/

section Pillar
/-- **Ardila–Denham–Huh Conormal Kähler Package and Critical-Point Hodge Theory**
(Ardila–Denham–Huh 2023, *Ann. of Math.* 197, 819–862; Huh 2015, *Math. Ann.* 363;
Berget–Eur–Spink–Tseng 2023): every finite nonempty loopless coloopless matroid `M` satisfies
`M.HasConormalKahlerAlgebra`. -/
theorem conormal_critical_hodge.{u} {α : Type u} (M : Matroid α) [M.Finite] [M.Nonempty]
    [M.Loopless] [M.dual.Loopless] : M.HasConormalKahlerAlgebra :=
  exists_conormal_kahler_data M
end Pillar

/-! ### 4. Standard Consequences -/

section Corollaries
variable {α : Type*}
private lemma reducedWhitneyCount_props_of_loopless (M : Matroid α) [M.Finite] [M.Loopless] :
    (∀ i : Fin M.rank, 0 ≤ M.reducedWhitneyCount i.1) ∧
    IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) ∧
    HasNoInternalZerosFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite] [M.Loopless], M.E.ncard ≤ n →
      (∀ i : Fin M.rank, 0 ≤ M.reducedWhitneyCount i.1) ∧
      IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) ∧
      HasNoInternalZerosFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) from
    this M.E.ncard M le_rfl
  intro n; induction n with
  | zero =>
    intro M _ _ hn
    have hr0 : M.rank = 0 := by
      rw [← rk_ground, (ncard_eq_zero M.ground_finite).mp (by omega), rk_empty]
    exact ⟨fun i ↦ absurd i.2 (by omega),
      isLogConcaveFin_of_le_two (by omega) _, fun i _ _ _ _ _ _ ↦ absurd i.2 (by omega)⟩
  | succ m ih =>
    intro M _ _ hn
    rcases M.E.eq_empty_or_nonempty with hE | hne
    · have hr0 : M.rank = 0 := by rw [← rk_ground, hE, rk_empty]
      exact ⟨fun i ↦ absurd i.2 (by omega),
        isLogConcaveFin_of_le_two (by omega) _, fun i _ _ _ _ _ _ ↦ absurd i.2 (by omega)⟩
    · have : M.Nonempty := ⟨hne⟩
      by_cases hcol_free : M✶.Loopless
      · exact (conormal_critical_hodge M).reducedWhitneyCount_props
      · rw [loopless_iff_forall_not_isLoop] at hcol_free; push Not at hcol_free
        obtain ⟨e, heE, hcol_dual⟩ := hcol_free
        have he_col : M.IsColoop e := dual_isLoop_iff_isColoop.mp hcol_dual
        have heE' : e ∈ M.E := by rwa [dual_ground] at heE
        have hdelL : (M ＼ {e}).Loopless := by
          rw [loopless_iff_forall_not_isLoop]; intro x _ hx
          have hxl := (delete_isLoop_iff.mp hx).1
          exact loopless_iff_forall_not_isLoop.mp ‹M.Loopless› x hxl.mem_ground hxl
        have hrk : (M ＼ {e}).rank + 1 = M.rank := he_col.deleteElem_rank_add_one_eq
        rcases (M ＼ {e}).E.eq_empty_or_nonempty with hdelE | hdelNe
        · have hrk1 : M.rank = 1 := by
            have h0 : (M ＼ {e}).rank = 0 := by rw [← rk_ground, hdelE, rk_empty]
            omega
          refine ⟨fun i ↦ ?_, isLogConcaveFin_of_le_two (by omega) _,
            fun i j k hij hjk hai _ ↦ by
              have : j = i := Fin.ext (by have := i.2; have := j.2; have := k.2; omega)
              exact this ▸ hai⟩
          have hi0 : i.1 = 0 := by have := i.2; omega
          have hre : (emptyOn α).rank = 0 := by rw [← rk_ground, emptyOn_ground, rk_empty]
          rw [hi0, reducedWhitneyCount_of_isColoop he_col 0, ite_eq_left (Nat.zero_le _),
            ground_eq_empty_iff.mp hdelE, reducedWhitneyCount_def, emptyOn_tuttePoly, map_one, hre]
          simp
        · have : (M ＼ {e}).Nonempty := ⟨hdelNe⟩
          have hcard_del : (M ＼ {e}).E.ncard ≤ m := by
            have h1 := ncard_sdiff_singleton_add_one heE' M.ground_finite
            rw [delete_ground]; omega
          obtain ⟨hnnN, hlcN, hnozN⟩ := ih (M ＼ {e}) hcard_del
          let aN : Fin (M ＼ {e}).rank → ℤ := fun j ↦ (M ＼ {e}).reducedWhitneyCount j.1
          have hsnoc : ∀ i : Fin ((M ＼ {e}).rank + 1),
              M.reducedWhitneyCount i.1 = Fin.snoc (α := fun _ ↦ ℤ) aN 0 i := fun i ↦ by
            rw [reducedWhitneyCount_of_isColoop_of_nonempty he_col]
            by_cases hlt : i.1 < (M ＼ {e}).rank
            · rw [ite_eq_left hlt, show i = (⟨i.1, hlt⟩ : Fin (M ＼ {e}).rank).castSucc from rfl,
                Fin.snoc_castSucc]; rfl
            · rw [ite_eq_right hlt, show i = Fin.last (M ＼ {e}).rank from
                Fin.ext (by simp only [Fin.val_last]; omega), Fin.snoc_last]
          have hlcS := hlcN.snoc_zero hnnN
          have hnozS := hnozN.snoc_zero
          refine ⟨fun i ↦ ?_, fun k hk ↦ ?_, fun i j k hij hjk hai hak ↦ ?_⟩
          · rw [hsnoc ⟨i.1, by have := i.2; omega⟩]
            by_cases hlt : i.1 < (M ＼ {e}).rank
            · rw [show (⟨i.1, by have := i.2; omega⟩ : Fin _) =
                  (⟨i.1, hlt⟩ : Fin _).castSucc from rfl,
                Fin.snoc_castSucc]; exact hnnN ⟨i.1, hlt⟩
            · rw [show (⟨i.1, by have := i.2; omega⟩ : Fin _) = Fin.last _ from
                Fin.ext (by simp only [Fin.val_last]; have := i.2; omega), Fin.snoc_last]
          · dsimp only
            rw [hsnoc ⟨k, by omega⟩, hsnoc ⟨k + 2, by omega⟩, hsnoc ⟨k + 1, by omega⟩]
            exact hlcS k (by omega)
          · dsimp only at hai hak ⊢
            rw [hsnoc ⟨i.1, by have := i.2; omega⟩] at hai
            rw [hsnoc ⟨k.1, by have := k.2; omega⟩] at hak
            rw [hsnoc ⟨j.1, by have := j.2; omega⟩]
            exact hnozS (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hai hak

/-- **Brylawski Nonnegativity of Reduced Whitney Counts**: for every finite matroid `M` and every
`i : ℕ`, `0 ≤ M.reducedWhitneyCount i`. -/
theorem reducedWhitneyCount_nonneg (M : Matroid α) [M.Finite] (i : ℕ) :
    0 ≤ M.reducedWhitneyCount i := by
  rcases M.E.eq_empty_or_nonempty with hE | hne
  · rw [ground_eq_empty_iff.mp hE, reducedWhitneyCount_def, emptyOn_tuttePoly, map_one]
    have hr0 : (emptyOn α).rank = 0 := by rw [← rk_ground, emptyOn_ground, rk_empty]
    simp only [hr0, Nat.le_zero]; split_ifs <;> norm_num
  · have : M.Nonempty := ⟨hne⟩
    by_cases hi : i < M.rank
    · by_cases hL : M.Loopless
      · exact (reducedWhitneyCount_props_of_loopless M).1 ⟨i, hi⟩
      · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
        obtain ⟨_, _, he⟩ := hL; rw [reducedWhitneyCount_eq_zero_of_isLoop he]
    · rw [reducedWhitneyCount_eq_zero_of_rank_le (by omega)]

/-- **Brylawski Log-Concavity of Reduced Whitney Counts** (Ardila–Denham–Huh 2023): for every
finite matroid `M`, `(w'_0(M), …, w'_{r(M) - 1}(M))` on `Fin M.rank → ℤ` is log-concave. -/
theorem isLogConcaveFin_reducedWhitneyCount (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) := by
  by_cases hL : M.Loopless
  · exact (reducedWhitneyCount_props_of_loopless M).2.1
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL; intro k hk; simp [reducedWhitneyCount_eq_zero_of_isLoop he]

/-- **Brylawski Internal Zero-Freeness of Reduced Whitney Counts** (Ardila–Denham–Huh 2023):
for every finite matroid `M`, `(w'_0(M), …, w'_{r(M) - 1}(M))` on `Fin M.rank → ℤ` has no
internal zeros. -/
theorem hasNoInternalZerosFin_reducedWhitneyCount (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) := by
  by_cases hL : M.Loopless
  · exact (reducedWhitneyCount_props_of_loopless M).2.2
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL; intro _ _ _ _ _ hai _
    dsimp only at hai; rw [reducedWhitneyCount_eq_zero_of_isLoop he] at hai
    exact absurd hai (lt_irrefl 0)

/-- **Brylawski Unimodality of Reduced Whitney Counts** (Ardila–Denham–Huh 2023): for every finite
matroid `M` with `1 ≤ M.rank`, `(w'_0(M), …, w'_{r(M) - 1}(M))` on `Fin M.rank → ℤ` is unimodal. -/
theorem isUnimodalFin_reducedWhitneyCount (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    IsUnimodalFin (fun i : Fin M.rank ↦ M.reducedWhitneyCount i.1) :=
  (isLogConcaveFin_reducedWhitneyCount M).isUnimodalFin hr
    (fun i ↦ reducedWhitneyCount_nonneg M i.1) (hasNoInternalZerosFin_reducedWhitneyCount M)

private lemma unsignedWhitneyFirst_eq_binomialShiftSeq (M : Matroid α) [M.Finite] [M.Loopless] :
    (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) =
      binomialShiftSeq (fun i : Fin (M.rank + 1) ↦ M.reducedWhitneyCount i.1) := by
  funext k; rw [unsignedWhitneyFirst_eq_sum_reducedWhitneyCount (Nat.lt_succ_iff.mp k.2),
    binomialShiftSeq_apply, ← Fin.sum_univ_eq_sum_range]

/-- **Top-Heaviness of Unsigned Whitney Numbers** (Ardila–Denham–Huh 2023): for every finite
loopless matroid `M`, `(w_0^+(M), …, w_{r(M)}^+(M))` on `Fin (M.rank + 1) → ℤ` is top-heavy. -/
theorem isTopHeavyFin_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    IsTopHeavyFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) := by
  rw [unsignedWhitneyFirst_eq_binomialShiftSeq M]
  exact binomialShiftSeq_isTopHeavyFin fun i ↦ reducedWhitneyCount_nonneg M i.1

/-- **Flawlessness of Unsigned Whitney Numbers** (Ardila–Denham–Huh 2023): for every finite
loopless matroid `M`, `(w_0^+(M), …, w_{r(M)}^+(M))` on `Fin (M.rank + 1) → ℤ` is flawless. -/
theorem isFlawlessFin_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    IsFlawlessFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) :=
  (isTopHeavyFin_unsignedWhitneyFirst M).isFlawlessFin

/-- **Dawson Nonnegativity of Independent-Set `h`-Vectors**: for every finite matroid `M` and
`i ≤ M.rank`, `0 ≤ M.indepHVector i`. -/
theorem indepHVector_nonneg (M : Matroid α) [M.Finite] {i : ℕ} (hi : i ≤ M.rank) :
    0 ≤ M.indepHVector i := by
  rw [← reducedWhitneyCount_freeCoextend_eq_indepHVector M hi]
  exact reducedWhitneyCount_nonneg M.freeCoextend i

/-- **Dawson Log-Concavity of Independent-Set `h`-Vectors** (Ardila–Denham–Huh 2023): for every
finite matroid `M`, `(h_0(M), …, h_{r(M)}(M))` on `Fin (M.rank + 1) → ℤ` is log-concave. -/
theorem isLogConcaveFin_indepHVector (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) := by
  have hlc := isLogConcaveFin_reducedWhitneyCount M.freeCoextend
  have hrk := freeCoextend_rank M
  intro k hk; dsimp only
  rw [← reducedWhitneyCount_freeCoextend_eq_indepHVector M (by omega),
    ← reducedWhitneyCount_freeCoextend_eq_indepHVector M (by omega),
    ← reducedWhitneyCount_freeCoextend_eq_indepHVector M (by omega)]
  exact hlc k (by omega)

/-- **Dawson Internal Zero-Freeness of Independent-Set `h`-Vectors** (Ardila–Denham–Huh 2023):
for every finite matroid `M`, `(h_0(M), …, h_{r(M)}(M))` on `Fin (M.rank + 1) → ℤ` has no
internal zeros. -/
theorem hasNoInternalZerosFin_indepHVector (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) := by
  have hnoz := hasNoInternalZerosFin_reducedWhitneyCount M.freeCoextend
  have hrk := freeCoextend_rank M
  intro i j k hij hjk hai hak; dsimp only at hai hak ⊢
  rw [← reducedWhitneyCount_freeCoextend_eq_indepHVector M (Nat.lt_succ_iff.mp i.2)] at hai
  rw [← reducedWhitneyCount_freeCoextend_eq_indepHVector M (Nat.lt_succ_iff.mp k.2)] at hak
  rw [← reducedWhitneyCount_freeCoextend_eq_indepHVector M (Nat.lt_succ_iff.mp j.2)]
  exact hnoz (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) (k := ⟨k.1, by omega⟩)
    (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hai hak

/-- **Dawson Unimodality of Independent-Set `h`-Vectors** (Ardila–Denham–Huh 2023): for every
finite matroid `M`, `(h_0(M), …, h_{r(M)}(M))` on `Fin (M.rank + 1) → ℤ` is unimodal. -/
theorem isUnimodalFin_indepHVector (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) :=
  (isLogConcaveFin_indepHVector M).isUnimodalFin (Nat.succ_pos M.rank)
    (fun i ↦ indepHVector_nonneg M (Nat.lt_succ_iff.mp i.2))
    (hasNoInternalZerosFin_indepHVector M)

private lemma indepCount_int_eq_binomialShiftSeq (M : Matroid α) [M.Finite] :
    (fun i : Fin (M.rank + 1) ↦ (M.indepCount i.1 : ℤ)) =
      binomialShiftSeq (fun i : Fin (M.rank + 1) ↦ M.indepHVector i.1) := by
  funext k; rw [indepCount_eq_sum_indepHVector (Nat.lt_succ_iff.mp k.2),
    binomialShiftSeq_apply, ← Fin.sum_univ_eq_sum_range]

/-- **Welsh–Mason Log-Concavity of Independent-Set Counts** (Adiprasito–Huh–Katz 2018;
Ardila–Denham–Huh 2023): for every finite matroid `M`, `(I_0(M), …, I_{r(M)}(M))` on
`Fin (M.rank + 1) → ℕ` is log-concave. -/
theorem isLogConcaveFin_indepCount (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) := by
  have hlcZ : IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ (M.indepCount i.1 : ℤ)) := by
    rw [indepCount_int_eq_binomialShiftSeq M]
    exact binomialShiftSeq_isLogConcaveFin
      (fun i ↦ indepHVector_nonneg M (Nat.lt_succ_iff.mp i.2))
      (hasNoInternalZerosFin_indepHVector M) (isLogConcaveFin_indepHVector M)
  intro k hk; have hstep := hlcZ k hk; dsimp only at hstep ⊢; exact_mod_cast hstep

/-- **Welsh–Mason Unimodality of Independent-Set Counts**: for every finite matroid `M`,
`(I_0(M), …, I_{r(M)}(M))` on `Fin (M.rank + 1) → ℕ` is unimodal. -/
theorem isUnimodalFin_indepCount (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) := by
  have huniZ : IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ (M.indepCount i.1 : ℤ)) := by
    rw [indepCount_int_eq_binomialShiftSeq M]
    exact binomialShiftSeq_isUnimodalFin
      (fun i ↦ indepHVector_nonneg M (Nat.lt_succ_iff.mp i.2))
      (hasNoInternalZerosFin_indepHVector M) (isLogConcaveFin_indepHVector M)
  obtain ⟨m, hm⟩ := huniZ
  exact ⟨m, fun i j hij hjm ↦ Nat.cast_le (α := ℤ).mp (hm.1 i j hij hjm),
    fun i j hmi hij ↦ Nat.cast_le (α := ℤ).mp (hm.2 i j hmi hij)⟩

/-- **Welsh–Mason Top-Heaviness of Independent-Set Counts**: for every finite matroid `M`,
`(I_0(M), …, I_{r(M)}(M))` on `Fin (M.rank + 1) → ℕ` is top-heavy. -/
theorem isTopHeavyFin_indepCount (M : Matroid α) [M.Finite] :
    IsTopHeavyFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) := by
  have hthZ : IsTopHeavyFin (fun i : Fin (M.rank + 1) ↦ (M.indepCount i.1 : ℤ)) := by
    rw [indepCount_int_eq_binomialShiftSeq M]
    exact binomialShiftSeq_isTopHeavyFin fun i ↦ indepHVector_nonneg M (Nat.lt_succ_iff.mp i.2)
  intro i j hij hjn; exact Nat.cast_le (α := ℤ).mp (hthZ i j hij hjn)

/-- **Welsh–Mason Flawlessness of Independent-Set Counts**: for every finite matroid `M`,
`(I_0(M), …, I_{r(M)}(M))` on `Fin (M.rank + 1) → ℕ` is flawless. -/
theorem isFlawlessFin_indepCount (M : Matroid α) [M.Finite] :
    IsFlawlessFin (fun i : Fin (M.rank + 1) ↦ M.indepCount i.1) :=
  (isTopHeavyFin_indepCount M).isFlawlessFin
end Corollaries
end Matroid
