/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.Communication.UnboundedError
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.Communication.PaturiSimon
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Analysis.Matrix.RadialIsotropic

/-!
# Sign-Rank, Real Margin, Paturi–Simon, and Forster–FKLMS Lower Bounds

This module defines sign matrices, sign-rank (`signRank`), and real margin (`signMargin` and
`signMarginInDim`) for real matrices `M : Matrix X Y ℝ`, bridges them to Boolean sign-rank and
unbounded-error communication complexity in `Cslib.Communication`, and proves:

1. The Paturi–Simon characterization of unbounded-error communication complexity in terms of
   `signRank M`.
2. The FKLMS spectral defect bound and entry-margin/partial-matrix generalizations via
   general-position perturbation (`exists_generalPosition_preserving_dotProduct_pos`) and
   Forster's exact radial isotropic scaling theorem (`exists_unit_radialIsotropic`).
3. Forster's spectral lower bound `√(|X| |Y|) / ‖M‖ ≤ signRank M`, its Hadamard specialization
   `√N ≤ signRank H`, and the inner-product lower bounds `2 ^ (n / 2) ≤ signRank (ipMatrix ι)` and
   `n / 2 ≤ uppComplexity (ipMatrix ι)`.
4. Spectral and weighted upper bounds on `signMargin`, together with exact margin evaluation
   `signMargin H = N ^ (-1 / 2)` for every nonempty `N × N` Hadamard matrix.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CommunicationComplexity.IsSignMatrix`: predicate asserting every entry is `±1`.
* `PaperLib.CommunicationComplexity.signMatrixToBool`: associated Boolean matrix `[M x y < 0]`.
* `PaperLib.CommunicationComplexity.HasSignArrangement`: `d`-dimensional dot-product sign
  realization.
* `PaperLib.CommunicationComplexity.signRank`: minimum sign-realization dimension.
* `PaperLib.CommunicationComplexity.HasSignMarginInDim`,
  `PaperLib.CommunicationComplexity.HasSignMargin`,
  `PaperLib.CommunicationComplexity.signMarginInDim`,
  `PaperLib.CommunicationComplexity.signMargin`: unit-vector margin predicates and suprema.
* `PaperLib.CommunicationComplexity.uppComplexity`: unbounded-error private-coin communication
  complexity of a sign matrix.
* `PaperLib.CommunicationComplexity.ipMatrix`: the `±1` inner-product matrix on bit strings.

## Main results

* `PaperLib.CommunicationComplexity.signRank_eq_cslib_signRank`,
  `PaperLib.CommunicationComplexity.signRank_eq_min_rank`: equivalence with Boolean and
  minimum-rank formulations.
* `PaperLib.CommunicationComplexity.paturiSimon_signMatrix`,
  `PaperLib.CommunicationComplexity.paturiSimon_signMatrix_sharp`: Paturi–Simon bounds.
* `PaperLib.CommunicationComplexity.fklms_signRank_defect_bound`,
  `PaperLib.CommunicationComplexity.fklms_signRank_of_entry_margin`,
  `PaperLib.CommunicationComplexity.fklms_signRank_of_ne_zero`,
  `PaperLib.CommunicationComplexity.fklms_signRank_partial_matrix`: FKLMS spectral defect bounds.
* `PaperLib.CommunicationComplexity.forster_signRank_lower_bound`,
  `PaperLib.CommunicationComplexity.sqrt_card_le_signRank_of_isHadamard`,
  `PaperLib.CommunicationComplexity.uppComplexity_ipMatrix_ge_half`: Forster, Hadamard, and
  inner-product lower bounds.
* `PaperLib.CommunicationComplexity.fklms_signMargin_spectral_bound`,
  `PaperLib.CommunicationComplexity.fklms_signMargin_weighted_spectral_bound`,
  `PaperLib.CommunicationComplexity.signMargin_eq_inv_sqrt_card_of_isHadamard`: margin bounds and
  exact Hadamard margin.

## References

* R. Paturi and J. Simon, *Probabilistic communication complexity*, J. Comput. System Sci. 33(1)
  (1986), 106–123. DOI: `10.1016/0022-0000(86)90046-2`.
* J. Forster, M. Krause, S. V. Lokam, R. Mubarakzjanov, N. Schmitt, and H. U. Simon, *Relations
  between communication complexity, linear arrangements, and computational complexity*, FSTTCS
  2001, LNCS 2245, 171–182.
* J. Forster, *A linear lower bound on the unbounded error probabilistic communication complexity*,
  J. Comput. System Sci. 65(4) (2002), 612–625. DOI: `10.1016/S0022-0000(02)00019-3`.
* J. Forster and H. U. Simon, *On the smallest possible dimension and the largest possible margin
  of linear arrangements representing given concept classes*, Theoret. Comput. Sci. 350(1)
  (2006), 40–48.
* N. Linial and A. Shraibman, *Lower bounds in communication complexity based on factorization
  norms*, Random Structures Algorithms 34(3) (2009), 368–394. DOI: `10.1002/rsa.20232`.
* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020. ISBN: `978-1-108-49798-5`.
-/

public section

open Finset Matrix

namespace PaperLib.CommunicationComplexity

section SignMatrix

variable {X Y X' Y' : Type*}

/-- A real matrix `M` is a *sign matrix* when every entry is `1` or `-1`. -/
def IsSignMatrix (M : Matrix X Y ℝ) : Prop :=
  ∀ x y, M x y = 1 ∨ M x y = -1

/-- Definitional characterization of `IsSignMatrix`. -/
theorem isSignMatrix_def (M : Matrix X Y ℝ) :
    IsSignMatrix M ↔ ∀ x y, M x y = 1 ∨ M x y = -1 :=
  Iff.rfl

/-- A real matrix is a sign matrix iff every entry has square `1`. -/
theorem isSignMatrix_iff_sq_eq_one (M : Matrix X Y ℝ) :
    IsSignMatrix M ↔ ∀ x y, M x y ^ 2 = 1 :=
  ⟨fun h x y => by rcases h x y with h1 | h1 <;> simp [h1],
   fun h x y => sq_eq_one_iff.mp (h x y)⟩

/-- Every entry of a sign matrix has absolute value `1`. -/
theorem IsSignMatrix.abs_eq_one {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (x : X) (y : Y) :
    |M x y| = 1 := by
  rcases hM x y with h | h <;> simp [h]

/-- Every entry of a sign matrix is nonzero. -/
theorem IsSignMatrix.ne_zero {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (x : X) (y : Y) :
    M x y ≠ 0 := by
  rcases hM x y with h | h <;> simp [h]

/-- The transpose of a sign matrix is a sign matrix. -/
theorem IsSignMatrix.transpose {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    IsSignMatrix Mᵀ :=
  fun y x => hM x y

/-- The negation of a sign matrix is a sign matrix. -/
theorem IsSignMatrix.neg {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    IsSignMatrix (-M) := fun x y => by
  rcases hM x y with h | h
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- Every submatrix of a sign matrix is a sign matrix. -/
theorem IsSignMatrix.submatrix {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (a : X' → X) (b : Y' → Y) : IsSignMatrix (M.submatrix a b) :=
  fun x y => hM (a x) (b y)

/-- The `±1` sign matrix associated to any Boolean function `f : X → Y → Bool` is a sign matrix. -/
theorem isSignMatrix_cslibSignMatrix (f : X → Y → Bool) :
    IsSignMatrix (Cslib.Communication.signMatrix ℝ f) := fun x y => by
  by_cases h : f x y
  · exact Or.inr (by simp [h])
  · exact Or.inl (by simp [h])

/-- The Boolean matrix associated to a real matrix `M`, mapping negative entries to `true` and
nonnegative entries to `false`. -/
@[expose] noncomputable def signMatrixToBool (M : Matrix X Y ℝ) (x : X) (y : Y) : Bool :=
  decide (M x y < 0)

/-- Definitional unfolding of `signMatrixToBool`. -/
theorem signMatrixToBool_def (M : Matrix X Y ℝ) :
    signMatrixToBool M = fun x y => decide (M x y < 0) := rfl

/-- Entrywise evaluation of `signMatrixToBool`. -/
@[simp]
theorem signMatrixToBool_apply (M : Matrix X Y ℝ) (x : X) (y : Y) :
    signMatrixToBool M x y = decide (M x y < 0) := rfl

/-- Lifting `signMatrixToBool M` back to `{-1, +1}` recovers `M` whenever `M` is a sign matrix. -/
theorem cslibSignMatrix_signMatrixToBool {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    Cslib.Communication.signMatrix ℝ (signMatrixToBool M) = M := by
  ext x y
  rcases hM x y with h | h <;> simp [signMatrixToBool, h]

/-- Converting `Cslib.Communication.signMatrix ℝ f` to `Bool` recovers `f`. -/
@[simp]
theorem signMatrixToBool_cslibSignMatrix (f : X → Y → Bool) :
    signMatrixToBool (Cslib.Communication.signMatrix ℝ f) = f := by
  funext x y
  by_cases h : f x y <;> simp [signMatrixToBool, h]

/-- Every real Hadamard matrix is a sign matrix. -/
theorem isSignMatrix_of_isHadamard [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}
    (hH : H.IsHadamard) : IsSignMatrix H := fun x y => by
  have hu := hH.apply_mem x y
  rw [Unitary.mem_iff] at hu
  exact sq_eq_one_iff.mp (by simpa [sq] using hu.left)

end SignMatrix

section SignRank

variable {X Y X' Y' : Type*}

/-- A real matrix `M` has a `d`-dimensional sign arrangement when there exist `u : X → Fin d → ℝ`
and `v : Y → Fin d → ℝ` such that `0 < M x y * (u x ⬝ᵥ v y)` for all `x, y`. -/
def HasSignArrangement (M : Matrix X Y ℝ) (d : ℕ) : Prop :=
  ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), ∀ x y, 0 < M x y * (u x ⬝ᵥ v y)

/-- Definitional characterization of `HasSignArrangement`. -/
theorem hasSignArrangement_def (M : Matrix X Y ℝ) (d : ℕ) :
    HasSignArrangement M d ↔
      ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ), ∀ x y, 0 < M x y * (u x ⬝ᵥ v y) :=
  Iff.rfl

/-- For a sign matrix `M`, a `d`-dimensional sign arrangement is equivalent to nonzero inner
products whose `Real.sign` equals `M x y` everywhere. -/
theorem hasSignArrangement_iff_realSign {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (d : ℕ) :
    HasSignArrangement M d ↔
      ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
        ∀ x y, u x ⬝ᵥ v y ≠ 0 ∧ M x y = Real.sign (u x ⬝ᵥ v y) := by
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v, fun x y => ?_⟩
    have hpos := huv x y
    rcases hM x y with h | h
    · have ht : 0 < u x ⬝ᵥ v y := by simpa [h] using hpos
      exact ⟨ht.ne', by rw [h, Real.sign_of_pos ht]⟩
    · have ht : u x ⬝ᵥ v y < 0 := by
        have : 0 < -(u x ⬝ᵥ v y) := by simpa [h] using hpos
        linarith
      exact ⟨ht.ne, by rw [h, Real.sign_of_neg ht]⟩
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v, fun x y => ?_⟩
    rcases huv x y with ⟨hne, hs⟩
    rcases lt_trichotomy (u x ⬝ᵥ v y) 0 with hlt | heq | hgt
    · rw [hs, Real.sign_of_neg hlt]; linarith
    · exact absurd heq hne
    · rw [hs, Real.sign_of_pos hgt, one_mul]; exact hgt

/-- The *sign-rank* of a real matrix `M`: the least dimension `d` of a sign arrangement for `M`
(returning `0` by `Nat.sInf` convention when no finite sign arrangement exists). -/
noncomputable def signRank (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | HasSignArrangement M d}

/-- Definitional characterization of `signRank`. -/
theorem signRank_def (M : Matrix X Y ℝ) :
    signRank M = sInf {d : ℕ | HasSignArrangement M d} := by rfl

private theorem hasSignArrangement_of_le {M : Matrix X Y ℝ} {d r : ℕ}
    (h : HasSignArrangement M d) (hdr : d ≤ r) : HasSignArrangement M r := by
  rcases h with ⟨u, v, huv⟩
  let u' : X → Fin r → ℝ := fun x i => if hi : i.val < d then u x ⟨i.val, hi⟩ else 0
  let v' : Y → Fin r → ℝ := fun y i => if hi : i.val < d then v y ⟨i.val, hi⟩ else 0
  refine ⟨u', v', fun x y => ?_⟩
  have hdot : u' x ⬝ᵥ v' y = u x ⬝ᵥ v y := by
    simp only [dotProduct]
    have hsplit : ∑ i : Fin r, u' x i * v' y i =
        ∑ i : Fin (d + (r - d)),
          u' x (Fin.cast (Nat.add_sub_cancel' hdr) i) *
          v' y (Fin.cast (Nat.add_sub_cancel' hdr) i) :=
      Fintype.sum_equiv (finCongr (Nat.add_sub_cancel' hdr).symm) _ _ fun _ => rfl
    rw [hsplit, Fin.sum_univ_add]
    have h1 : ∑ i : Fin d,
        u' x (Fin.cast (Nat.add_sub_cancel' hdr) (Fin.castAdd (r - d) i)) *
        v' y (Fin.cast (Nat.add_sub_cancel' hdr) (Fin.castAdd (r - d) i)) =
        ∑ i : Fin d, u x i * v y i :=
      Finset.sum_congr rfl fun i _ => by simp [u', v', i.isLt]
    have h2 : ∑ i : Fin (r - d),
        u' x (Fin.cast (Nat.add_sub_cancel' hdr) (Fin.natAdd d i)) *
        v' y (Fin.cast (Nat.add_sub_cancel' hdr) (Fin.natAdd d i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hnot : ¬ (d + i.val < d) := by omega
        simp [u', v', hnot]
    rw [h1, h2, add_zero]
  simpa [hdot] using huv x y

/-- A `d`-dimensional sign arrangement upper-bounds `signRank M` by `d`. -/
theorem signRank_le_of_hasSignArrangement {M : Matrix X Y ℝ} {d : ℕ}
    (h : HasSignArrangement M d) : signRank M ≤ d :=
  Nat.sInf_le h

private theorem hasSignArrangement_cslib_signRank [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) :
    HasSignArrangement M (Cslib.Communication.signRank (signMatrixToBool M)) := by
  obtain ⟨U, V, hUV⟩ := Cslib.Communication.exists_mul_signRepresents (signMatrixToBool M)
  refine ⟨fun x i => U x i, fun y i => V i y, fun x y => ?_⟩
  have h := hUV x y
  rw [cslibSignMatrix_signMatrixToBool hM] at h
  simpa [dotProduct, Matrix.mul_apply] using h

/-- For a sign matrix `M` with finite column index `Y`, `signRank M` equals the Boolean sign-rank
of `signMatrixToBool M` in `Cslib.Communication`. -/
theorem signRank_eq_cslib_signRank [Fintype Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signRank M = Cslib.Communication.signRank (signMatrixToBool M) := by
  apply le_antisymm (Nat.sInf_le (hasSignArrangement_cslib_signRank hM))
  refine le_csInf ⟨_, hasSignArrangement_cslib_signRank hM⟩ fun d hd => ?_
  rcases hd with ⟨u, v, huv⟩
  let U : Matrix X (Fin d) ℝ := Matrix.of u
  let V : Matrix (Fin d) Y ℝ := Matrix.of fun i y => v y i
  have hrep : Cslib.Communication.SignRepresents (U * V) (signMatrixToBool M) := fun x y => by
    rw [cslibSignMatrix_signMatrixToBool hM]
    simpa [U, V, dotProduct, Matrix.mul_apply] using huv x y
  simpa using Cslib.Communication.signRank_le_card_of_mul hrep

/-- `signRank` on `Cslib.Communication.signMatrix ℝ f` coincides with
`Cslib.Communication.signRank f`. -/
@[simp]
theorem signRank_cslibSignMatrix [Fintype Y] (f : X → Y → Bool) :
    signRank (Cslib.Communication.signMatrix ℝ f) = Cslib.Communication.signRank f := by
  rw [signRank_eq_cslib_signRank (isSignMatrix_cslibSignMatrix f),
    signMatrixToBool_cslibSignMatrix]

/-- Every sign matrix with finite column index admits a sign arrangement of dimension
`signRank M`. -/
theorem exists_hasSignArrangement_signRank [Finite Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : HasSignArrangement M (signRank M) := by
  cases nonempty_fintype Y
  rw [signRank_eq_cslib_signRank hM]
  exact hasSignArrangement_cslib_signRank hM

/-- Upper-bound characterization of `signRank M` on finite column domains. -/
theorem signRank_le_iff [Finite Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {r : ℕ} :
    signRank M ≤ r ↔ HasSignArrangement M r :=
  ⟨fun hr => hasSignArrangement_of_le (exists_hasSignArrangement_signRank hM) hr,
    signRank_le_of_hasSignArrangement⟩

/-- Lower-bound characterization of `signRank M` on finite column domains. -/
theorem le_signRank_iff [Finite Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) {r : ℕ} :
    r ≤ signRank M ↔ ∀ d, HasSignArrangement M d → r ≤ d :=
  ⟨fun hr _ hd => hr.trans (signRank_le_of_hasSignArrangement hd),
    fun h => h _ (exists_hasSignArrangement_signRank hM)⟩

/-- Every sign matrix on nonempty domains (with finite columns) has strictly positive sign-rank. -/
theorem signRank_pos [Finite Y] [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : 0 < signRank M := by
  cases nonempty_fintype Y
  rw [signRank_eq_cslib_signRank hM]
  exact Cslib.Communication.signRank_pos _

private theorem hasSignArrangement_transpose_iff (M : Matrix X Y ℝ) (d : ℕ) :
    HasSignArrangement Mᵀ d ↔ HasSignArrangement M d := by
  constructor <;>
  · rintro ⟨u, v, huv⟩
    exact ⟨v, u, fun x y => by simpa [dotProduct_comm] using huv y x⟩

/-- Sign-rank is invariant under matrix transposition. -/
@[simp]
theorem signRank_transpose (M : Matrix X Y ℝ) : signRank Mᵀ = signRank M := by
  simp only [signRank, hasSignArrangement_transpose_iff]

private theorem hasSignArrangement_neg_iff (M : Matrix X Y ℝ) (d : ℕ) :
    HasSignArrangement (-M) d ↔ HasSignArrangement M d := by
  constructor <;>
  · rintro ⟨u, v, huv⟩
    exact ⟨fun x => -u x, v, fun x y => by simpa [neg_mul, mul_neg] using huv x y⟩

/-- Sign-rank is invariant under negation. -/
@[simp]
theorem signRank_neg (M : Matrix X Y ℝ) : signRank (-M) = signRank M := by
  simp only [signRank, hasSignArrangement_neg_iff]

/-- Passing to a submatrix does not increase `signRank`. -/
theorem signRank_submatrix_le [Finite Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M)
    (a : X' → X) (b : Y' → Y) : signRank (M.submatrix a b) ≤ signRank M := by
  obtain ⟨u, v, huv⟩ := exists_hasSignArrangement_signRank hM
  exact signRank_le_of_hasSignArrangement ⟨u ∘ a, v ∘ b, fun x y => huv (a x) (b y)⟩

/-- The sign-rank of a sign matrix is at most its real rank. -/
theorem signRank_le_rank [Fintype Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signRank M ≤ M.rank := by
  have h := Cslib.Communication.signRank_le_rank_signMatrix (signMatrixToBool M)
  rwa [cslibSignMatrix_signMatrixToBool hM, ← signRank_eq_cslib_signRank hM] at h

/-- The sign-rank of a sign matrix is at most its number of rows. -/
theorem signRank_le_card_left [Fintype X] [Finite Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : signRank M ≤ Fintype.card X := by
  cases nonempty_fintype Y
  exact (signRank_le_rank hM).trans (Matrix.rank_le_card_height M)

/-- The sign-rank of a sign matrix is at most its number of columns. -/
theorem signRank_le_card_right [Fintype Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signRank M ≤ Fintype.card Y :=
  (signRank_le_rank hM).trans (Matrix.rank_le_card_width M)

/-- Minimum-rank characterization: `signRank M` equals the minimum rank of a real matrix `A`
satisfying `0 < M x y * A x y` everywhere. -/
theorem signRank_eq_min_rank [Fintype Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signRank M = sInf {r : ℕ | ∃ A : Matrix X Y ℝ, (∀ x y, 0 < M x y * A x y) ∧ A.rank = r} := by
  rw [signRank_eq_cslib_signRank hM]
  have hne : {r : ℕ | ∃ A : Matrix X Y ℝ, (∀ x y, 0 < M x y * A x y) ∧ A.rank = r}.Nonempty :=
    ⟨M.rank, M, fun x y => by
      have hsq := (isSignMatrix_iff_sq_eq_one M).mp hM x y
      linarith [show M x y * M x y = M x y ^ 2 from (sq _).symm], rfl⟩
  apply le_antisymm
  · obtain ⟨A, hA, hAr⟩ := Nat.sInf_mem hne
    have hrep : Cslib.Communication.SignRepresents A (signMatrixToBool M) := fun x y => by
      rw [cslibSignMatrix_signMatrixToBool hM]; exact hA x y
    exact (Cslib.Communication.signRank_le_rank hrep).trans_eq hAr
  · obtain ⟨A, hA, hAr⟩ := Cslib.Communication.exists_signRepresents_rank_eq (signMatrixToBool M)
    exact Nat.sInf_le ⟨A, fun x y => by
      have h := hA x y; rwa [cslibSignMatrix_signMatrixToBool hM] at h, hAr⟩

end SignRank

section SignMargin

variable {X Y X' Y' : Type*}

/-- A real matrix `M` has `d`-dimensional real margin at least `γ` when there exist unit vectors
`u : X → Fin d → ℝ` and `v : Y → Fin d → ℝ` such that `γ ≤ M x y * (u x ⬝ᵥ v y)` for all
`x, y`. -/
def HasSignMarginInDim (M : Matrix X Y ℝ) (d : ℕ) (γ : ℝ) : Prop :=
  ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
    (∀ x, u x ⬝ᵥ u x = 1) ∧ (∀ y, v y ⬝ᵥ v y = 1) ∧ ∀ x y, γ ≤ M x y * (u x ⬝ᵥ v y)

/-- `M` admits real margin at least `γ` in some finite dimension `d`. -/
def HasSignMargin (M : Matrix X Y ℝ) (γ : ℝ) : Prop :=
  ∃ d : ℕ, HasSignMarginInDim M d γ

/-- The `d`-dimensional real margin of `M`. -/
noncomputable def signMarginInDim (M : Matrix X Y ℝ) (d : ℕ) : ℝ :=
  sSup {γ : ℝ | HasSignMarginInDim M d γ}

/-- The real margin of `M` over all finite dimensions. -/
noncomputable def signMargin (M : Matrix X Y ℝ) : ℝ :=
  sSup {γ : ℝ | HasSignMargin M γ}

/-- Definitional characterization of `HasSignMarginInDim`. -/
theorem hasSignMarginInDim_def (M : Matrix X Y ℝ) (d : ℕ) (γ : ℝ) :
    HasSignMarginInDim M d γ ↔
      ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
        (∀ x, u x ⬝ᵥ u x = 1) ∧ (∀ y, v y ⬝ᵥ v y = 1) ∧ ∀ x y, γ ≤ M x y * (u x ⬝ᵥ v y) :=
  Iff.rfl

/-- Definitional characterization of `HasSignMargin`. -/
theorem hasSignMargin_def (M : Matrix X Y ℝ) (γ : ℝ) :
    HasSignMargin M γ ↔ ∃ d : ℕ, HasSignMarginInDim M d γ :=
  Iff.rfl

/-- Definitional characterization of `signMarginInDim`. -/
theorem signMarginInDim_def (M : Matrix X Y ℝ) (d : ℕ) :
    signMarginInDim M d = sSup {γ : ℝ | HasSignMarginInDim M d γ} := by rfl

/-- Definitional characterization of `signMargin`. -/
theorem signMargin_def (M : Matrix X Y ℝ) :
    signMargin M = sSup {γ : ℝ | HasSignMargin M γ} := by rfl

private theorem dotProduct_self_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem dotProduct_self_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg u) fun hzero => hu (funext fun i => ?_)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (u j)).mp hzero.symm i (Finset.mem_univ i))

private theorem dotProduct_self_pos_of_mul_pos {d : ℕ} {a : ℝ} {u v : Fin d → ℝ}
    (h : 0 < a * (u ⬝ᵥ v)) : 0 < u ⬝ᵥ u :=
  dotProduct_self_pos_of_ne_zero fun hzero => by simp [hzero] at h

private theorem abs_dotProduct_le_of_sq_le_one {d : ℕ} {u v : Fin d → ℝ}
    (hu : u ⬝ᵥ u ≤ 1) (hv : v ⬝ᵥ v ≤ 1) : |u ⬝ᵥ v| ≤ 1 := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
  simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, sq_abs] at hcs
  rw [dotProduct_comm] at hcs
  have hprod : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) ≤ 1 :=
    (mul_le_mul (Real.sqrt_le_one.mpr hu) (Real.sqrt_le_one.mpr hv)
      (Real.sqrt_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact hcs.trans (by simpa [dotProduct, ← sq] using hprod)

private theorem mul_dotProduct_le_one {d : ℕ} {m : ℝ} (hm : |m| = 1) {u v : Fin d → ℝ}
    (hu : u ⬝ᵥ u ≤ 1) (hv : v ⬝ᵥ v ≤ 1) : m * (u ⬝ᵥ v) ≤ 1 :=
  calc
    m * (u ⬝ᵥ v) ≤ |m * (u ⬝ᵥ v)| := le_abs_self _
    _ = |m| * |u ⬝ᵥ v| := abs_mul _ _
    _ = 1 * |u ⬝ᵥ v| := by rw [hm]
    _ ≤ 1 := by simpa using abs_dotProduct_le_of_sq_le_one hu hv

private theorem normalize_unit {d : ℕ} {u : Fin d → ℝ} (hu : 0 < u ⬝ᵥ u) :
    ((1 / Real.sqrt (u ⬝ᵥ u)) • u) ⬝ᵥ ((1 / Real.sqrt (u ⬝ᵥ u)) • u) = 1 := by
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  calc
    1 / Real.sqrt (u ⬝ᵥ u) * (1 / Real.sqrt (u ⬝ᵥ u) * (u ⬝ᵥ u)) =
        (u ⬝ᵥ u) / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)) := by ring
    _ = (u ⬝ᵥ u) / (u ⬝ᵥ u) := by rw [Real.mul_self_sqrt hu.le]
    _ = 1 := div_self hu.ne'

/-- For positive target margins `0 < γ` on nonempty domains, unit-sphere realizations
(`u x ⬝ᵥ u x = 1`) are equivalent to unit-ball realizations (`u x ⬝ᵥ u x ≤ 1`). -/
theorem hasSignMarginInDim_iff_unitBall [Nonempty X] [Nonempty Y]
    {M : Matrix X Y ℝ} {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    HasSignMarginInDim M d γ ↔
      ∃ (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ),
        (∀ x, u x ⬝ᵥ u x ≤ 1) ∧ (∀ y, v y ⬝ᵥ v y ≤ 1) ∧ ∀ x y, γ ≤ M x y * (u x ⬝ᵥ v y) := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    exact ⟨u, v, fun x => (hu x).le, fun y => (hv y).le, huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    have hu_pos : ∀ x, 0 < u x ⬝ᵥ u x := fun x => by
      obtain ⟨y⟩ := ‹Nonempty Y›; exact dotProduct_self_pos_of_mul_pos (hγ.trans_le (huv x y))
    have hv_pos : ∀ y, 0 < v y ⬝ᵥ v y := fun y => by
      obtain ⟨x⟩ := ‹Nonempty X›
      exact dotProduct_self_pos_of_mul_pos
        (by simpa [dotProduct_comm] using hγ.trans_le (huv x y))
    refine ⟨fun x => (1 / Real.sqrt (u x ⬝ᵥ u x)) • u x,
      fun y => (1 / Real.sqrt (v y ⬝ᵥ v y)) • v y,
      fun x => normalize_unit (hu_pos x), fun y => normalize_unit (hv_pos y), fun x y => ?_⟩
    have hsu := Real.sqrt_pos.mpr (hu_pos x)
    have hsv := Real.sqrt_pos.mpr (hv_pos y)
    have hc : 1 ≤ (1 / Real.sqrt (u x ⬝ᵥ u x)) * (1 / Real.sqrt (v y ⬝ᵥ v y)) := by
      rw [one_div_mul_one_div, one_le_div (mul_pos hsu hsv)]
      exact (mul_le_mul (Real.sqrt_le_one.mpr (hu x)) (Real.sqrt_le_one.mpr (hv y))
        hsv.le zero_le_one).trans_eq (mul_one 1)
    have hscale : M x y * (((1 / Real.sqrt (u x ⬝ᵥ u x)) • u x) ⬝ᵥ
        ((1 / Real.sqrt (v y ⬝ᵥ v y)) • v y)) =
        ((1 / Real.sqrt (u x ⬝ᵥ u x)) * (1 / Real.sqrt (v y ⬝ᵥ v y))) *
          (M x y * (u x ⬝ᵥ v y)) := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [hscale]
    exact (one_mul γ).symm.trans_le
      ((mul_le_mul_of_nonneg_right hc hγ.le).trans
        (mul_le_mul_of_nonneg_left (huv x y) (by positivity)))

private theorem hasSignMargin_le_one_of [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) {γ : ℝ} (hγ : HasSignMargin M γ) : γ ≤ 1 := by
  rcases hγ with ⟨d, u, v, hu, hv, huv⟩
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨y⟩ := ‹Nonempty Y›
  exact (huv x y).trans (mul_dotProduct_le_one (hM.abs_eq_one x y) (hu x).le (hv y).le)

private theorem bddAbove_hasSignMargin [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : BddAbove {γ : ℝ | HasSignMargin M γ} :=
  ⟨1, fun _ h => hasSignMargin_le_one_of hM h⟩

private theorem bddAbove_hasSignMarginInDim [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (d : ℕ) : BddAbove {γ : ℝ | HasSignMarginInDim M d γ} :=
  ⟨1, fun _ h => hasSignMargin_le_one_of hM ⟨d, h⟩⟩

private theorem hasSignMarginInDim_two_zero (M : Matrix X Y ℝ) : HasSignMarginInDim M 2 0 :=
  ⟨fun _ => ![1, 0], fun _ => ![0, 1], fun _ => by simp [dotProduct],
    fun _ => by simp [dotProduct], fun _ _ => by simp [dotProduct]⟩

/-- Every sign matrix on nonempty domains has real margin at most `1`. -/
theorem signMargin_le_one [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : signMargin M ≤ 1 :=
  Real.sSup_le (fun _ h => hasSignMargin_le_one_of hM h) zero_le_one

/-- Every sign matrix on nonempty domains with finite columns has margin at least `1 / √|Y|`. -/
theorem inv_sqrt_card_right_le_signMargin [Fintype Y] [Nonempty X] [Nonempty Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    1 / Real.sqrt (Fintype.card Y) ≤ signMargin M := by
  let d := Fintype.card Y
  let e : Y ≃ Fin d := Fintype.equivFin Y
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := 1 / Real.sqrt d
  let u : X → Fin d → ℝ := fun x i => c * M x (e.symm i)
  let v : Y → Fin d → ℝ := fun y i => if e y = i then 1 else 0
  have hu : ∀ x, u x ⬝ᵥ u x = 1 := fun x => by
    simp only [u, dotProduct]
    have hsq : ∀ i : Fin d, (c * M x (e.symm i)) * (c * M x (e.symm i)) = c ^ 2 := fun i => by
      have hm := (isSignMatrix_iff_sq_eq_one M).mp hM x (e.symm i)
      calc
        (c * M x (e.symm i)) * (c * M x (e.symm i)) = c ^ 2 * M x (e.symm i) ^ 2 := by ring
        _ = c ^ 2 := by rw [hm, mul_one]
    simp only [hsq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, c]
    rw [_root_.one_div_pow, Real.sq_sqrt hd.le]
    field_simp [(Real.sqrt_pos.mpr hd).ne']
  have hv : ∀ y, v y ⬝ᵥ v y = 1 := fun y => by simp [v, dotProduct]
  have huv : ∀ x y, c ≤ M x y * (u x ⬝ᵥ v y) := fun x y => by
    have hdot : u x ⬝ᵥ v y = c * M x y := by simp [u, v, dotProduct]
    have hm := (isSignMatrix_iff_sq_eq_one M).mp hM x y
    rw [hdot]
    exact (calc
      c = c * M x y ^ 2 := by rw [hm, mul_one]
      _ = M x y * (c * M x y) := by ring).le
  exact le_csSup (bddAbove_hasSignMargin hM) ⟨d, u, v, hu, hv, huv⟩

private theorem hasSignMargin_transpose_iff (M : Matrix X Y ℝ) (γ : ℝ) :
    HasSignMargin Mᵀ γ ↔ HasSignMargin M γ := by
  constructor <;>
  · rintro ⟨d, u, v, hu, hv, huv⟩
    exact ⟨d, v, u, hv, hu, fun x y => by simpa [dotProduct_comm] using huv y x⟩

/-- Real margin is invariant under matrix transposition. -/
@[simp]
theorem signMargin_transpose (M : Matrix X Y ℝ) : signMargin Mᵀ = signMargin M := by
  simp only [signMargin, hasSignMargin_transpose_iff]

private theorem hasSignMargin_neg_iff (M : Matrix X Y ℝ) (γ : ℝ) :
    HasSignMargin (-M) γ ↔ HasSignMargin M γ := by
  constructor <;>
  · rintro ⟨d, u, v, hu, hv, huv⟩
    exact ⟨d, fun x => -u x, v, fun x => by simpa using hu x, hv,
      fun x y => by simpa [neg_mul, mul_neg] using huv x y⟩

/-- Real margin is invariant under negation. -/
@[simp]
theorem signMargin_neg (M : Matrix X Y ℝ) : signMargin (-M) = signMargin M := by
  simp only [signMargin, hasSignMargin_neg_iff]

/-- Every sign matrix on nonempty domains with finite rows has margin at least `1 / √|X|`. -/
theorem inv_sqrt_card_left_le_signMargin [Fintype X] [Nonempty X] [Nonempty Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    1 / Real.sqrt (Fintype.card X) ≤ signMargin M := by
  rw [← signMargin_transpose M]
  exact inv_sqrt_card_right_le_signMargin hM.transpose

/-- Every sign matrix on nonempty domains with finite columns has strictly positive real margin. -/
theorem signMargin_pos [Finite Y] [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : 0 < signMargin M := by
  cases nonempty_fintype Y
  have hcard : 0 < Fintype.card Y := Fintype.card_pos
  exact (by positivity : 0 < 1 / Real.sqrt (Fintype.card Y)).trans_le
    (inv_sqrt_card_right_le_signMargin hM)

/-- The `d`-dimensional margin is bounded above by the unrestricted real margin. -/
theorem signMarginInDim_le_signMargin [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (d : ℕ) : signMarginInDim M d ≤ signMargin M :=
  Real.sSup_le (fun _ hγ => le_csSup (bddAbove_hasSignMargin hM) ⟨d, hγ⟩)
    (le_csSup (bddAbove_hasSignMargin hM) ⟨2, hasSignMarginInDim_two_zero M⟩)

/-- The real margin is the supremum of `signMarginInDim M d` over all `d : ℕ`. -/
theorem signMargin_eq_iSup_signMarginInDim [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) : signMargin M = ⨆ d : ℕ, signMarginInDim M d := by
  have hbdd : BddAbove (Set.range (signMarginInDim M)) :=
    ⟨1, by
      rintro _ ⟨d, rfl⟩
      exact (signMarginInDim_le_signMargin hM d).trans (signMargin_le_one hM)⟩
  apply le_antisymm
  · have h0 : 0 ≤ ⨆ d : ℕ, signMarginInDim M d :=
      (le_csSup (bddAbove_hasSignMarginInDim hM 2) (hasSignMarginInDim_two_zero M)).trans
        (le_ciSup hbdd 2)
    refine Real.sSup_le ?_ h0
    rintro γ ⟨d, hd⟩
    exact (le_csSup (bddAbove_hasSignMarginInDim hM d) hd).trans (le_ciSup hbdd d)
  · exact ciSup_le (signMarginInDim_le_signMargin hM)

/-- On finite nonempty domains, `signRank M ≤ d` iff `0 < signMarginInDim M d`. -/
theorem signRank_le_iff_signMarginInDim_pos [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (d : ℕ) :
    signRank M ≤ d ↔ 0 < signMarginInDim M d := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  constructor
  · intro hdr
    rw [signRank_le_iff hM] at hdr
    rcases hdr with ⟨u, v, huv⟩
    have hu_pos : ∀ x, 0 < u x ⬝ᵥ u x := fun x => by
      obtain ⟨y⟩ := ‹Nonempty Y›; exact dotProduct_self_pos_of_mul_pos (huv x y)
    have hv_pos : ∀ y, 0 < v y ⬝ᵥ v y := fun y => by
      obtain ⟨x⟩ := ‹Nonempty X›
      exact dotProduct_self_pos_of_mul_pos (by simpa [dotProduct_comm] using huv x y)
    let u' : X → Fin d → ℝ := fun x => (1 / Real.sqrt (u x ⬝ᵥ u x)) • u x
    let v' : Y → Fin d → ℝ := fun y => (1 / Real.sqrt (v y ⬝ᵥ v y)) • v y
    have huv' : ∀ x y, 0 < M x y * (u' x ⬝ᵥ v' y) := fun x y => by
      have hsu := Real.sqrt_pos.mpr (hu_pos x)
      have hsv := Real.sqrt_pos.mpr (hv_pos y)
      have hscale : M x y * (u' x ⬝ᵥ v' y) =
          ((1 / Real.sqrt (u x ⬝ᵥ u x)) * (1 / Real.sqrt (v y ⬝ᵥ v y))) *
            (M x y * (u x ⬝ᵥ v y)) := by
        simp only [u', v', dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hscale]
      exact mul_pos (by positivity) (huv x y)
    let f : X × Y → ℝ := fun ⟨x, y⟩ => M x y * (u' x ⬝ᵥ v' y)
    let γ : ℝ := Finset.univ.inf' Finset.univ_nonempty f
    have hγ_pos : 0 < γ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ⟨x, y⟩ _ => huv' x y
    exact hγ_pos.trans_le (le_csSup (bddAbove_hasSignMarginInDim hM d)
      ⟨u', v', fun x => normalize_unit (hu_pos x), fun y => normalize_unit (hv_pos y),
        fun x y => Finset.inf'_le f (Finset.mem_univ (x, y))⟩)
  · intro hpos
    have hne : {γ : ℝ | HasSignMarginInDim M d γ}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [signMarginInDim, hempty] at hpos
    obtain ⟨γ, ⟨u, v, _, _, huv⟩, hγ_pos⟩ :=
      (lt_csSup_iff (bddAbove_hasSignMarginInDim hM d) hne).mp hpos
    exact signRank_le_of_hasSignArrangement ⟨u, v, fun x y => hγ_pos.trans_le (huv x y)⟩

/-- Passing to a nonempty submatrix does not decrease `signMargin`. -/
theorem signMargin_submatrix_ge [Nonempty X'] [Nonempty Y'] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) (a : X' → X) (b : Y' → Y) :
    signMargin M ≤ signMargin (M.submatrix a b) := by
  have hsub := hM.submatrix a b
  refine Real.sSup_le ?_ (le_csSup (bddAbove_hasSignMargin hsub) ⟨2, hasSignMarginInDim_two_zero _⟩)
  rintro γ ⟨d, u, v, hu, hv, huv⟩
  exact le_csSup (bddAbove_hasSignMargin hsub)
    ⟨d, u ∘ a, v ∘ b, fun x => hu (a x), fun y => hv (b y), fun x y => huv (a x) (b y)⟩

end SignMargin

section PaturiSimon

variable {X Y : Type*}

/-- Unbounded-error private-coin communication complexity of a real matrix `M`, defined via
its associated Boolean matrix `signMatrixToBool M`. -/
noncomputable def uppComplexity (M : Matrix X Y ℝ) : ℕ∞ :=
  Cslib.Communication.PrivateCoin.uppComplexityFun (signMatrixToBool M)

/-- Definitional characterization of `uppComplexity`. -/
theorem uppComplexity_def (M : Matrix X Y ℝ) :
    uppComplexity M = Cslib.Communication.PrivateCoin.uppComplexityFun (signMatrixToBool M) := by
  rfl

/-- `uppComplexity` on `Cslib.Communication.signMatrix ℝ f` equals
`Cslib.Communication.PrivateCoin.uppComplexityFun f`. -/
@[simp]
theorem uppComplexity_cslibSignMatrix (f : X → Y → Bool) :
    uppComplexity (Cslib.Communication.signMatrix ℝ f) =
      Cslib.Communication.PrivateCoin.uppComplexityFun f := by
  rw [uppComplexity, signMatrixToBool_cslibSignMatrix]

/-- **Paturi–Simon theorem** for real sign matrices: on finite domains, the unbounded-error
communication complexity `uppComplexity M` agrees with `⌈log₂ (signRank M)⌉` up to an
additive constant of `2`. -/
theorem paturiSimon_signMatrix [Finite X] [Finite Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) :
    (Nat.clog 2 (signRank M) : ℕ∞) ≤ uppComplexity M ∧
      uppComplexity M ≤ (Nat.clog 2 (signRank M) : ℕ∞) + 2 := by
  cases nonempty_fintype Y
  have hps := Cslib.Communication.PrivateCoin.clog_signRank_le_uppComplexityFun_le
    (signMatrixToBool M)
  rw [← signRank_eq_cslib_signRank hM] at hps
  exact ⟨hps.left, hps.right.trans (add_le_add_left (Nat.cast_le.mpr (Nat.log_le_clog 2 _)) 2)⟩

/-- Sharp Paturi–Simon bounds: `uppComplexity M ≤ ⌊log₂ (signRank M)⌋ + 2`, and whenever
`2 ≤ signRank M` the lower bound sharpens to `⌈log₂ (signRank M)⌉ + 1 ≤ uppComplexity M`. -/
theorem paturiSimon_signMatrix_sharp [Finite X] [Finite Y] {M : Matrix X Y ℝ}
    (hM : IsSignMatrix M) :
    uppComplexity M ≤ (Nat.log 2 (signRank M) : ℕ∞) + 2 ∧
      (2 ≤ signRank M → (Nat.clog 2 (signRank M) + 1 : ℕ∞) ≤ uppComplexity M) := by
  cases nonempty_fintype Y
  have hup := Cslib.Communication.PrivateCoin.uppComplexityFun_le_log_signRank_add_two
    (signMatrixToBool M)
  rw [← signRank_eq_cslib_signRank hM] at hup
  refine ⟨hup, fun hr => ?_⟩
  have hlow := Cslib.Communication.PrivateCoin.clog_signRank_add_one_le_uppComplexityFun
    (f := signMatrixToBool M) (by rwa [← signRank_eq_cslib_signRank hM])
  simpa [signRank_eq_cslib_signRank hM, uppComplexity] using hlow

end PaturiSimon

section ForsterFKLMS

open scoped Matrix.Norms.L2Operator

variable {X Y : Type*}

private theorem abs_sum_dotProduct_le_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    (B : Matrix X Y ℝ) {d : ℕ} (u : X → Fin d → ℝ) (v : Y → Fin d → ℝ) :
    |∑ x, ∑ y, B x y * (u x ⬝ᵥ v y)| ≤
      ‖B‖ * Real.sqrt (∑ x, u x ⬝ᵥ u x) * Real.sqrt (∑ y, v y ⬝ᵥ v y) := by
  have hswap : ∑ x, ∑ y, B x y * (u x ⬝ᵥ v y) =
      ∑ k : Fin d, ∑ x, ∑ y, u x k * B x y * v y k := by
    calc
      ∑ x, ∑ y, B x y * (u x ⬝ᵥ v y) =
          ∑ x, ∑ k : Fin d, ∑ y, u x k * B x y * v y k := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ k : Fin d, ∑ x, ∑ y, u x k * B x y * v y k := Finset.sum_comm
  let f : Fin d → ℝ := fun k => Real.sqrt (∑ x, u x k ^ 2)
  let g : Fin d → ℝ := fun k => Real.sqrt (∑ y, v y k ^ 2)
  have htri : |∑ x, ∑ y, B x y * (u x ⬝ᵥ v y)| ≤ ‖B‖ * ∑ k : Fin d, f k * g k := by
    rw [hswap, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    simpa [f, g, mul_assoc] using
      Matrix.abs_sum_mul_le_l2_opNorm B (fun x => u x k) (fun y => v y k)
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hf_sum : ∑ k, f k ^ 2 = ∑ x, u x ⬝ᵥ u x := by
    simp_rw [f, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), dotProduct, sq]
    exact Finset.sum_comm
  have hg_sum : ∑ k, g k ^ 2 = ∑ y, v y ⬝ᵥ v y := by
    simp_rw [g, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), dotProduct, sq]
    exact Finset.sum_comm
  have hcs : ∑ k, f k * g k ≤
      Real.sqrt (∑ x, u x ⬝ᵥ u x) * Real.sqrt (∑ y, v y ⬝ᵥ v y) := by
    rw [hf_sum, hg_sum] at hcs_sq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun x _ => dotProduct_self_nonneg (u x))]
    exact Real.le_sqrt_of_sq_le hcs_sq
  calc
    |∑ x, ∑ y, B x y * (u x ⬝ᵥ v y)| ≤ ‖B‖ * ∑ k, f k * g k := htri
    _ ≤ ‖B‖ * (Real.sqrt (∑ x, u x ⬝ᵥ u x) * Real.sqrt (∑ y, v y ⬝ᵥ v y)) :=
      mul_le_mul_of_nonneg_left hcs (norm_nonneg B)
    _ = ‖B‖ * Real.sqrt (∑ x, u x ⬝ᵥ u x) * Real.sqrt (∑ y, v y ⬝ᵥ v y) := by ring

private theorem abs_sum_unit_dotProduct_le_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    (B : Matrix X Y ℝ) {d : ℕ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hu : ∀ x, u x ⬝ᵥ u x ≤ 1) (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) :
    |∑ x, ∑ y, B x y * (u x ⬝ᵥ v y)| ≤ ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) := by
  have hx : Real.sqrt (∑ x, u x ⬝ᵥ u x) ≤ Real.sqrt (Fintype.card X) :=
    Real.sqrt_le_sqrt ((Finset.sum_le_sum fun x _ => hu x).trans_eq (by simp))
  have hy : Real.sqrt (∑ y, v y ⬝ᵥ v y) ≤ Real.sqrt (Fintype.card Y) :=
    Real.sqrt_le_sqrt ((Finset.sum_le_sum fun y _ => hv y).trans_eq (by simp))
  calc
    |∑ x, ∑ y, B x y * (u x ⬝ᵥ v y)| ≤
        ‖B‖ * Real.sqrt (∑ x, u x ⬝ᵥ u x) * Real.sqrt (∑ y, v y ⬝ᵥ v y) :=
      abs_sum_dotProduct_le_l2_opNorm B u v
    _ ≤ ‖B‖ * Real.sqrt (Fintype.card X) * Real.sqrt (Fintype.card Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg B)) hy
        (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _))
    _ = ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) := by
      rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]

private theorem pointwise_defect_le {m b μ t : ℝ} (hm2 : m ^ 2 = 1)
    (ht0 : 0 ≤ m * t) (ht1 : m * t ≤ 1) :
    μ * (m * t) - max 0 (μ - m * b) ≤ b * t := by
  have hid : b * t = μ * (m * t) - (μ - m * b) * (m * t) := by
    calc
      b * t = m ^ 2 * (b * t) := by rw [hm2, one_mul]
      _ = μ * (m * t) - (μ - m * b) * (m * t) := by ring
  have h1 : (μ - m * b) * (m * t) ≤ max 0 (μ - m * b) * (m * t) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
  have h2 : max 0 (μ - m * b) * (m * t) ≤ max 0 (μ - m * b) * 1 :=
    mul_le_mul_of_nonneg_left ht1 (le_max_left _ _)
  linarith

private theorem gl_mulVec_dot_inv_transpose {d : ℕ}
    (A : _root_.Matrix.GeneralLinearGroup (Fin d) ℝ) (u v : Fin d → ℝ) :
    (A.val *ᵥ u) ⬝ᵥ (A⁻¹.valᵀ *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hinv : A⁻¹.val * A.val = 1 := congrArg Units.val (inv_mul_cancel A)
  rw [hinv, Matrix.one_mulVec]

/-- **Master FKLMS spectral defect bound for sign-rank**: for any sign matrix `M`, real matrix
`B`, and `μ ≥ 0`,
`μ * |X| * |Y| ≤ signRank M * (‖B‖ * √(|X| * |Y|) + ∑ x, ∑ y, max 0 (μ - M x y * B x y))`.
Proved directly from general-position perturbation and Forster's radial isotropic scaling
theorem. -/
theorem fklms_signRank_defect_bound [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (B : Matrix X Y ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ * (Fintype.card X * Fintype.card Y) ≤
      (signRank M : ℝ) *
        (‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) +
          ∑ x, ∑ y, max 0 (μ - M x y * B x y)) := by
  by_cases hne : Nonempty X ∧ Nonempty Y
  swap
  · have hzero : (Fintype.card X : ℝ) * Fintype.card Y = 0 := by
      rcases not_and_or.mp hne with hX | hY
      · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hX)]
      · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hY)]
    rw [hzero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _))
  rcases hne with ⟨hneX, hneY⟩
  let d := signRank M
  have hd0 : 0 < d := signRank_pos hM
  have hd_le : d ≤ Fintype.card X := signRank_le_card_left hM
  obtain ⟨u, v, huv⟩ := exists_hasSignArrangement_signRank hM
  obtain ⟨u', hu'_gp, hu'v⟩ :=
    PaperLib.Matrix.exists_generalPosition_preserving_dotProduct_pos u v M huv
  obtain ⟨A, w, hAu'_ne, hw_eq, hw_unit, _, hw_iso⟩ :=
    PaperLib.Matrix.exists_unit_radialIsotropic u' hd0 hd_le hu'_gp
  let z : Y → Fin d → ℝ := fun y => A⁻¹.valᵀ *ᵥ v y
  have hz_pos : ∀ y, 0 < z y ⬝ᵥ z y := fun y => by
    obtain ⟨x₀⟩ := hneX
    have hpos : 0 < M x₀ y * ((A.val *ᵥ u' x₀) ⬝ᵥ z y) := by
      dsimp only [z]; rw [gl_mulVec_dot_inv_transpose]; exact hu'v x₀ y
    exact dotProduct_self_pos_of_mul_pos (by simpa [dotProduct_comm] using hpos)
  let vTil : Y → Fin d → ℝ := fun y => (1 / Real.sqrt (z y ⬝ᵥ z y)) • z y
  have hv_unit : ∀ y, vTil y ⬝ᵥ vTil y = 1 := fun y => normalize_unit (hz_pos y)
  have hpos_wv : ∀ x y, 0 < M x y * (w x ⬝ᵥ vTil y) := fun x y => by
    have hsu := Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hAu'_ne x))
    have hsz := Real.sqrt_pos.mpr (hz_pos y)
    have hscale : M x y * (w x ⬝ᵥ vTil y) =
        ((1 / Real.sqrt ((A.val *ᵥ u' x) ⬝ᵥ (A.val *ᵥ u' x))) *
          (1 / Real.sqrt (z y ⬝ᵥ z y))) * (M x y * (u' x ⬝ᵥ v y)) := by
      rw [hw_eq x]
      simp only [vTil, z, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        gl_mulVec_dot_inv_transpose]
      ring
    rw [hscale]
    exact mul_pos (by positivity) (hu'v x y)
  have hpoint : ∀ x y,
      μ * (w x ⬝ᵥ vTil y) ^ 2 - max 0 (μ - M x y * B x y) ≤ B x y * (w x ⬝ᵥ vTil y) := by
    intro x y
    have hs := hpos_wv x y
    have hs1 := mul_dotProduct_le_one (hM.abs_eq_one x y) (hw_unit x).le (hv_unit y).le
    have hsq_M : M x y ^ 2 = 1 := (isSignMatrix_iff_sq_eq_one M).mp hM x y
    have hsq_le : (w x ⬝ᵥ vTil y) ^ 2 ≤ M x y * (w x ⬝ᵥ vTil y) := by
      have h1 : (M x y * (w x ⬝ᵥ vTil y)) ^ 2 = (w x ⬝ᵥ vTil y) ^ 2 := by
        calc
          (M x y * (w x ⬝ᵥ vTil y)) ^ 2 = M x y ^ 2 * (w x ⬝ᵥ vTil y) ^ 2 := by ring
          _ = (w x ⬝ᵥ vTil y) ^ 2 := by rw [hsq_M, one_mul]
      rw [← h1]; nlinarith
    have hdef := pointwise_defect_le hsq_M hs.le hs1 (μ := μ) (b := B x y)
    have hmu := mul_le_mul_of_nonneg_left hsq_le hμ
    linarith
  have hsum_iso : ∑ x : X, ∑ y : Y, (w x ⬝ᵥ vTil y) ^ 2 =
      (Fintype.card X : ℝ) * Fintype.card Y / d := by
    rw [Finset.sum_comm]
    simp_rw [fun y => show ∑ x : X, (w x ⬝ᵥ vTil y) ^ 2 = (Fintype.card X : ℝ) / d by
      rw [hw_iso (vTil y), hv_unit y, mul_one], Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_ineq : μ * ((Fintype.card X : ℝ) * Fintype.card Y / d) -
      ∑ x, ∑ y, max 0 (μ - M x y * B x y) ≤ ∑ x, ∑ y, B x y * (w x ⬝ᵥ vTil y) := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint x y
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rwa [hsum_iso] at h1
  have hupper : ∑ x, ∑ y, B x y * (w x ⬝ᵥ vTil y) ≤
      ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) :=
    (le_abs_self _).trans
      (abs_sum_unit_dotProduct_le_l2_opNorm B (fun x => (hw_unit x).le) (fun y => (hv_unit y).le))
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hmul := mul_le_mul_of_nonneg_left (show μ * ((Fintype.card X : ℝ) * Fintype.card Y / d) ≤
      ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) +
        ∑ x, ∑ y, max 0 (μ - M x y * B x y) by linarith) hd_real_pos.le
  have hleft : (d : ℝ) * (μ * ((Fintype.card X : ℝ) * Fintype.card Y / d)) =
      μ * (Fintype.card X * Fintype.card Y) := by field_simp [hd_real_pos.ne']
  simpa [d, hleft] using hmul

private theorem mul_sqrt_le_of_mul_le_mul_sqrt {a b p : ℝ} (hp : 0 < p)
    (h : a * p ≤ b * Real.sqrt p) : a * Real.sqrt p ≤ b := by
  have hsqrt_pos := Real.sqrt_pos.mpr hp
  have h' : a * (Real.sqrt p * Real.sqrt p) ≤ b * Real.sqrt p := by
    rwa [Real.mul_self_sqrt hp.le]
  nlinarith

/-- **FKLMS entry-margin spectral bound**: if `μ ≤ M x y * B x y` everywhere, then
`μ * √(|X| * |Y|) ≤ ‖B‖ * signRank M`. -/
theorem fklms_signRank_of_entry_margin [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (B : Matrix X Y ℝ) {μ : ℝ}
    (hB : ∀ x y, μ ≤ M x y * B x y) :
    μ * Real.sqrt (Fintype.card X * Fintype.card Y) ≤ ‖B‖ * signRank M := by
  by_cases hμ : μ ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hμ (Real.sqrt_nonneg _)).trans
      (mul_nonneg (norm_nonneg B) (Nat.cast_nonneg _))
  · push Not at hμ
    by_cases hprod : (Fintype.card X : ℝ) * Fintype.card Y = 0
    · simp only [hprod, Real.sqrt_zero, mul_zero]
      exact mul_nonneg (norm_nonneg B) (Nat.cast_nonneg _)
    have hprod_pos : 0 < (Fintype.card X : ℝ) * Fintype.card Y :=
      lt_of_le_of_ne (by positivity) (Ne.symm hprod)
    have hdef := fklms_signRank_defect_bound hM B hμ.le
    simp only [fun x y => max_eq_left (sub_nonpos.mpr (hB x y)), Finset.sum_const_zero,
      add_zero] at hdef
    exact mul_sqrt_le_of_mul_le_mul_sqrt hprod_pos (by linarith)

private theorem abs_entry_le_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    (B : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) : |B x₀ y₀| ≤ ‖B‖ := by
  classical
  simpa using Matrix.abs_sum_mul_le_l2_opNorm B
    (fun x => if x = x₀ then 1 else 0) (fun y => if y = y₀ then 1 else 0)

/-- **FKLMS nonvanishing sign-representative bound**: if every entry `B x y` is nonzero and
`M x y = Real.sign (B x y)`, then
`(min_{x,y} |B x y|) * √(|X| * |Y|) / ‖B‖ ≤ signRank M`. -/
theorem fklms_signRank_of_ne_zero [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M B : Matrix X Y ℝ} (hB : ∀ x y, B x y ≠ 0)
    (hM : ∀ x y, M x y = Real.sign (B x y)) :
    (Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => |B p.fst p.snd|)) *
        Real.sqrt (Fintype.card X * Fintype.card Y) / ‖B‖ ≤
      signRank M := by
  have hsign : IsSignMatrix M := fun x y => by
    rw [hM x y]
    rcases lt_or_gt_of_ne (hB x y) with hlt | hgt
    · exact Or.inr (Real.sign_of_neg hlt)
    · exact Or.inl (Real.sign_of_pos hgt)
  let μ := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => |B p.fst p.snd|)
  have hμ_le : ∀ x y, μ ≤ M x y * B x y := fun x y => by
    have hmul : M x y * B x y = |B x y| := by
      rw [hM x y]
      rcases lt_or_gt_of_ne (hB x y) with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
    rw [hmul]
    exact Finset.inf'_le (fun p : X × Y => |B p.fst p.snd|) (Finset.mem_univ (x, y))
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hBnorm : 0 < ‖B‖ := (abs_pos.mpr (hB x₀ y₀)).trans_le (abs_entry_le_l2_opNorm B x₀ y₀)
  rw [div_le_iff₀ hBnorm, mul_comm (signRank M : ℝ) ‖B‖]
  exact fklms_signRank_of_entry_margin hsign B hμ_le

/-- **FKLMS partial-matrix bound**: if `B` agrees with `M` on its nonzero entries (`B x y = M x y`
or `B x y = 0`), then `|X| * |Y| ≤ signRank M * (‖B‖ * √(|X| * |Y|) + #{(x, y) | B x y = 0})`. -/
theorem fklms_signRank_partial_matrix [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (B : Matrix X Y ℝ)
    (hB : ∀ x y, B x y = M x y ∨ B x y = 0) :
    (Fintype.card X * Fintype.card Y : ℝ) ≤
      (signRank M : ℝ) *
        (‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) +
          (Finset.univ.filter (fun p : X × Y => B p.fst p.snd = 0)).card) := by
  have hdef := fklms_signRank_defect_bound hM B (μ := 1) zero_le_one
  have hcard : ∑ x : X, ∑ y : Y, max 0 (1 - M x y * B x y) =
      ((Finset.univ.filter (fun p : X × Y => B p.fst p.snd = 0)).card : ℝ) := by
    have hterm : ∀ x y, max 0 (1 - M x y * B x y) = if B x y = 0 then (1 : ℝ) else 0 := by
      intro x y
      rcases hB x y with heq | h0
      · have hsq := (isSignMatrix_iff_sq_eq_one M).mp hM x y
        have hnz : M x y ≠ 0 := hM.ne_zero x y
        simp [heq, ← sq, hsq, hnz]
      · simp [h0]
    simp_rw [hterm]
    rw [← Fintype.sum_prod_type', Finset.sum_boole, Finset.card_filter]
  simpa [hcard] using hdef

/-- **Forster's inequality** (product form): `√(|X| * |Y|) ≤ ‖M‖ * signRank M` for every finite
sign matrix `M`. -/
theorem forster_signRank_mul_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    Real.sqrt (Fintype.card X * Fintype.card Y) ≤ ‖M‖ * signRank M := by
  simpa using fklms_signRank_of_entry_margin hM M (μ := 1) fun x y => by
    have hsq := (isSignMatrix_iff_sq_eq_one M).mp hM x y
    linarith [show M x y * M x y = M x y ^ 2 from (sq _).symm]

/-- Every finite sign matrix on nonempty domains has strictly positive `ℓ²` operator norm. -/
theorem l2_opNorm_pos_of_isSignMatrix [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    0 < ‖M‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h1 : (1 : ℝ) ≤ ‖M‖ := by
    simpa [hM.abs_eq_one x₀ y₀] using abs_entry_le_l2_opNorm M x₀ y₀
  linarith

/-- **Forster's spectral lower bound**: `√(|X| * |Y|) / ‖M‖ ≤ signRank M` for every finite sign
matrix `M` on nonempty domains. -/
theorem forster_signRank_lower_bound [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    Real.sqrt (Fintype.card X * Fintype.card Y) / ‖M‖ ≤ signRank M := by
  rw [div_le_iff₀ (l2_opNorm_pos_of_isSignMatrix hM), mul_comm (signRank M : ℝ) ‖M‖]
  exact forster_signRank_mul_l2_opNorm hM

/-- The `ℓ²` operator norm of an `N × N` real Hadamard matrix is `√N`. -/
theorem l2_opNorm_of_isHadamard [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}
    (hH : H.IsHadamard) : ‖H‖ = Real.sqrt (Fintype.card X) := by
  by_cases hne : Nonempty X
  swap
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne), Nat.cast_zero, Real.sqrt_zero,
      Matrix.l2_opNorm_def]
    exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun q => by
        have hq0 : q = 0 := by ext i; exact (hne ⟨i⟩).elim
        simp [hq0])
      (norm_nonneg _)
  have hmulVec_norm : ∀ q : EuclideanSpace ℝ X,
      ‖(EuclideanSpace.equiv X ℝ).symm (H *ᵥ q.ofLp)‖ = Real.sqrt (Fintype.card X) * ‖q‖ := by
    intro q
    have hsq : ‖(EuclideanSpace.equiv X ℝ).symm (H *ᵥ q.ofLp)‖ ^ 2 =
        (Fintype.card X : ℝ) * ‖q‖ ^ 2 := by
      have hL : ‖(EuclideanSpace.equiv X ℝ).symm (H *ᵥ q.ofLp)‖ ^ 2 =
          (H *ᵥ q.ofLp) ⬝ᵥ (H *ᵥ q.ofLp) := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      have hR : ‖q‖ ^ 2 = q.ofLp ⬝ᵥ q.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [hL, hR, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      have hHTH : Hᵀ * H = (Fintype.card X : ℝ) • 1 := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul
      rw [hHTH, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun q => by
      simpa [Matrix.toLpLin_apply] using (hmulVec_norm q).le
  · obtain ⟨x₀⟩ := hne
    let q : EuclideanSpace ℝ X := EuclideanSpace.single x₀ (1 : ℝ)
    have hq : ‖q‖ = 1 := by simp [q, PiLp.norm_single]
    have hbound := Matrix.l2_opNorm_mulVec H q
    rw [hmulVec_norm q, hq] at hbound
    linarith

/-- **Forster's Hadamard sign-rank bound**: `√|X| ≤ signRank H` for every real Hadamard matrix
`H`. -/
theorem sqrt_card_le_signRank_of_isHadamard [Fintype X] [DecidableEq X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    Real.sqrt (Fintype.card X) ≤ signRank H := by
  by_cases hne : Nonempty X
  swap
  · simp [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
  have hfor := forster_signRank_lower_bound (X := X) (Y := X) (isSignMatrix_of_isHadamard hH)
  rw [l2_opNorm_of_isHadamard hH] at hfor
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hnum : Real.sqrt (Fintype.card X * Fintype.card X) / Real.sqrt (Fintype.card X) =
      Real.sqrt (Fintype.card X) := by
    rw [Real.sqrt_mul_self hXpos.le]
    field_simp [(Real.sqrt_pos.mpr hXpos).ne']
    rw [Real.sq_sqrt hXpos.le]
  rwa [hnum] at hfor

/-- Squared form of Forster's Hadamard sign-rank bound: `|X| ≤ signRank H ^ 2`. -/
theorem card_le_signRank_sq_of_isHadamard [Fintype X] [DecidableEq X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    Fintype.card X ≤ signRank H ^ 2 := by
  have hsq : (Fintype.card X : ℝ) ≤ (signRank H : ℝ) ^ 2 :=
    (Real.sqrt_le_iff.mp (sqrt_card_le_signRank_of_isHadamard hH)).right
  exact_mod_cast hsq

/-- The `±1` inner-product matrix on bit strings indexed by `ι`, with `(x, y)` entry
`(-1) ^ (x ⬝ᵥ y)`. -/
@[expose] noncomputable def ipMatrix (ι : Type*) [Fintype ι] :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  Cslib.Communication.signMatrix ℝ (fun x y => x ⬝ᵥ y)

/-- Definitional unfolding of `ipMatrix`. -/
theorem ipMatrix_def (ι : Type*) [Fintype ι] :
    ipMatrix ι = Cslib.Communication.signMatrix ℝ (fun x y => x ⬝ᵥ y) := rfl

/-- Entrywise evaluation of `ipMatrix`: `(-1) ^ (x ⬝ᵥ y)`. -/
@[simp]
theorem ipMatrix_apply (ι : Type*) [Fintype ι] (x y : ι → Bool) :
    ipMatrix ι x y = if (x ⬝ᵥ y) = true then -1 else 1 := by
  simp [ipMatrix, Cslib.Communication.signMatrix]

/-- `ipMatrix ι` is a real Hadamard matrix. -/
theorem isHadamard_ipMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ipMatrix ι).IsHadamard :=
  Cslib.Communication.isHadamard_signMatrix_dotProduct ℝ

/-- `ipMatrix ι` is a sign matrix. -/
theorem isSignMatrix_ipMatrix (ι : Type*) [Fintype ι] : IsSignMatrix (ipMatrix ι) :=
  isSignMatrix_cslibSignMatrix _

/-- The `ℓ²` operator norm of `ipMatrix ι` is `√(2 ^ |ι|)`. -/
theorem l2_opNorm_ipMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖ipMatrix ι‖ = Real.sqrt (2 ^ Fintype.card ι) := by
  simpa [ipMatrix, Fintype.card_fun, Fintype.card_bool] using
    l2_opNorm_of_isHadamard (isHadamard_ipMatrix ι)

/-- Forster's sign-rank lower bound for inner product: `√(2 ^ |ι|) ≤ signRank (ipMatrix ι)`. -/
theorem sqrt_two_pow_le_signRank_ipMatrix (ι : Type*) [Fintype ι] :
    Real.sqrt (2 ^ Fintype.card ι) ≤ signRank (ipMatrix ι) := by
  classical
  simpa [Fintype.card_fun, Fintype.card_bool] using
    sqrt_card_le_signRank_of_isHadamard (isHadamard_ipMatrix ι)

/-- Squared Forster bound for inner product: `2 ^ |ι| ≤ signRank (ipMatrix ι) ^ 2`. -/
theorem two_pow_le_signRank_ipMatrix_sq (ι : Type*) [Fintype ι] :
    2 ^ Fintype.card ι ≤ signRank (ipMatrix ι) ^ 2 := by
  classical
  simpa [Fintype.card_fun, Fintype.card_bool] using
    card_le_signRank_sq_of_isHadamard (isHadamard_ipMatrix ι)

private theorem ceil_half_le_clog_signRank_ipMatrix (ι : Type*) [Fintype ι] :
    (Fintype.card ι + 1) / 2 ≤ Nat.clog 2 (signRank (ipMatrix ι)) := by
  have hpow : 2 ^ Fintype.card ι ≤ 2 ^ (2 * Nat.clog 2 (signRank (ipMatrix ι))) :=
    (two_pow_le_signRank_ipMatrix_sq ι).trans
      ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 2).trans_eq
        (by rw [← pow_mul, mul_comm]))
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- **Forster's unbounded-error lower bound for inner product**:
`⌈|ι| / 2⌉ ≤ uppComplexity (ipMatrix ι)`. -/
theorem uppComplexity_ipMatrix_ge_ceil_half (ι : Type*) [Fintype ι] :
    (((Fintype.card ι + 1) / 2 : ℕ) : ℕ∞) ≤ uppComplexity (ipMatrix ι) :=
  (Nat.cast_le.mpr (ceil_half_le_clog_signRank_ipMatrix ι)).trans
    (paturiSimon_signMatrix (isSignMatrix_ipMatrix ι)).left

/-- The unbounded-error communication complexity of `ipMatrix ι` is finite. -/
theorem uppComplexity_ipMatrix_ne_top (ι : Type*) [Fintype ι] :
    uppComplexity (ipMatrix ι) ≠ ⊤ := by
  have hup := (paturiSimon_signMatrix (isSignMatrix_ipMatrix ι)).right
  intro htop
  rw [htop] at hup
  exact not_le_of_gt (WithTop.coe_lt_top (Nat.clog 2 (signRank (ipMatrix ι)) + 2)) hup

/-- Equality form of Forster's inner-product lower bound: if `uppComplexity (ipMatrix ι) = k`,
then `|ι| / 2 ≤ k`. -/
theorem uppComplexity_ipMatrix_ge_half_of_eq (ι : Type*) [Fintype ι]
    {k : ℕ} (hk : uppComplexity (ipMatrix ι) = k) :
    (Fintype.card ι : ℝ) / 2 ≤ k := by
  have hceil := uppComplexity_ipMatrix_ge_ceil_half ι
  rw [hk] at hceil
  have hnat : (Fintype.card ι + 1) / 2 ≤ k := Nat.cast_le.mp hceil
  have hreal : (Fintype.card ι : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show Fintype.card ι ≤ 2 * k by omega)
  linarith

/-- **Forster's unbounded-error lower bound for inner product** (real form):
`|ι| / 2 ≤ (uppComplexity (ipMatrix ι)).toNat`. -/
theorem uppComplexity_ipMatrix_ge_half (ι : Type*) [Fintype ι] :
    (Fintype.card ι : ℝ) / 2 ≤ (uppComplexity (ipMatrix ι)).toNat :=
  uppComplexity_ipMatrix_ge_half_of_eq ι
    (ENat.natCast_toNat (uppComplexity_ipMatrix_ne_top ι)).symm

end ForsterFKLMS

section MarginBounds

open scoped Matrix.Norms.L2Operator

variable {X Y : Type*}

/-- **FKLMS / Forster–Simon defect bound for real margin**: for any sign matrix `M`, matrix `B`,
and `μ, γ ≥ 0` with `HasSignMargin M γ`,
`γ * μ * |X| * |Y| ≤ ‖B‖ * √(|X| * |Y|) + ∑ x, ∑ y, max 0 (μ - M x y * B x y)`. -/
theorem fklms_signMargin_defect_bound [Fintype X] [Fintype Y] [DecidableEq Y]
    {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (B : Matrix X Y ℝ) {μ γ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hm : HasSignMargin M γ) :
    γ * μ * (Fintype.card X * Fintype.card Y) ≤
      ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) +
        ∑ x, ∑ y, max 0 (μ - M x y * B x y) := by
  rcases hm with ⟨d, u, v, hu, hv, huv⟩
  have hpoint : ∀ x y, γ * μ - max 0 (μ - M x y * B x y) ≤ B x y * (u x ⬝ᵥ v y) := fun x y => by
    have hdef := pointwise_defect_le ((isSignMatrix_iff_sq_eq_one M).mp hM x y)
      (hγ.trans (huv x y)) (mul_dotProduct_le_one (hM.abs_eq_one x y) (hu x).le (hv y).le)
      (μ := μ) (b := B x y)
    have hmu : γ * μ ≤ μ * (M x y * (u x ⬝ᵥ v y)) := by
      rw [mul_comm γ μ]; exact mul_le_mul_of_nonneg_left (huv x y) hμ
    linarith
  have hsum : γ * μ * (Fintype.card X * Fintype.card Y) -
      ∑ x, ∑ y, max 0 (μ - M x y * B x y) ≤ ∑ x, ∑ y, B x y * (u x ⬝ᵥ v y) := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint x y
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linarith
  have hupper : ∑ x, ∑ y, B x y * (u x ⬝ᵥ v y) ≤
      ‖B‖ * Real.sqrt (Fintype.card X * Fintype.card Y) :=
    (le_abs_self _).trans
      (abs_sum_unit_dotProduct_le_l2_opNorm B (fun x => (hu x).le) (fun y => (hv y).le))
  linarith

/-- **FKLMS / Forster–Simon spectral bound on real margin**: if `0 < μ` and `μ ≤ M x y * B x y`
everywhere, then `μ * signMargin M * √(|X| * |Y|) ≤ ‖B‖`. -/
theorem fklms_signMargin_spectral_bound [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) (B : Matrix X Y ℝ)
    {μ : ℝ} (hμ : 0 < μ) (hB : ∀ x y, μ ≤ M x y * B x y) :
    μ * signMargin M * Real.sqrt (Fintype.card X * Fintype.card Y) ≤ ‖B‖ := by
  have hprod_pos : 0 < (Fintype.card X : ℝ) * Fintype.card Y := by
    have := Fintype.card_pos (α := X); have := Fintype.card_pos (α := Y); positivity
  have hden_pos := mul_pos hμ (Real.sqrt_pos.mpr hprod_pos)
  have hsSup : signMargin M ≤ ‖B‖ / (μ * Real.sqrt (Fintype.card X * Fintype.card Y)) := by
    refine Real.sSup_le ?_ (by positivity)
    intro γ hγ_mem
    by_cases hγ : γ ≤ 0
    · exact hγ.trans (by positivity)
    · push Not at hγ
      have hdef := fklms_signMargin_defect_bound hM B hμ.le hγ.le hγ_mem
      simp only [fun x y => max_eq_left (sub_nonpos.mpr (hB x y)), Finset.sum_const_zero,
        add_zero] at hdef
      have hmul := mul_sqrt_le_of_mul_le_mul_sqrt hprod_pos hdef
      exact (le_div_iff₀ hden_pos).mpr (by linarith)
  have := (le_div_iff₀ hden_pos).mp hsSup
  linarith

/-- Product form of the spectral margin bound: `signMargin M * √(|X| * |Y|) ≤ ‖M‖`. -/
theorem signMargin_mul_sqrt_le_l2_opNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signMargin M * Real.sqrt (Fintype.card X * Fintype.card Y) ≤ ‖M‖ := by
  simpa using fklms_signMargin_spectral_bound hM M (μ := 1) zero_lt_one fun x y => by
    have hsq := (isSignMatrix_iff_sq_eq_one M).mp hM x y
    linarith [show M x y * M x y = M x y ^ 2 from (sq _).symm]

/-- Ratio form of the spectral margin bound: `signMargin M ≤ ‖M‖ / √(|X| * |Y|)`. -/
theorem signMargin_le_l2_opNorm_div_sqrt [Fintype X] [Fintype Y] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {M : Matrix X Y ℝ} (hM : IsSignMatrix M) :
    signMargin M ≤ ‖M‖ / Real.sqrt (Fintype.card X * Fintype.card Y) := by
  have hprod_pos : 0 < (Fintype.card X : ℝ) * Fintype.card Y := by
    have := Fintype.card_pos (α := X); have := Fintype.card_pos (α := Y); positivity
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hprod_pos)).mpr (signMargin_mul_sqrt_le_l2_opNorm hM)

/-- **Forster–Simon weighted spectral bound on real margin**: for any probability distributions
`p` on `X` and `q` on `Y`, `signMargin M ≤ ‖diag(√p) M diag(√q)‖`. -/
theorem fklms_signMargin_weighted_spectral_bound [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (q : Y → ℝ) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    signMargin M ≤ ‖Matrix.of (fun x y => Real.sqrt (p x) * M x y * Real.sqrt (q y))‖ := by
  let B : Matrix X Y ℝ := Matrix.of (fun x y => Real.sqrt (p x) * M x y * Real.sqrt (q y))
  refine Real.sSup_le ?_ (norm_nonneg B)
  rintro γ ⟨d, u, v, hu, hv, huv⟩
  let u' : X → Fin d → ℝ := fun x => Real.sqrt (p x) • u x
  let v' : Y → Fin d → ℝ := fun y => Real.sqrt (q y) • v y
  have hu' : ∑ x, u' x ⬝ᵥ u' x = 1 := by
    simp_rw [fun x => show u' x ⬝ᵥ u' x = p x by
      simp only [u', dotProduct_smul, smul_dotProduct, smul_eq_mul, hu x, mul_one]
      exact Real.mul_self_sqrt (hp0 x), hp1]
  have hv' : ∑ y, v' y ⬝ᵥ v' y = 1 := by
    simp_rw [fun y => show v' y ⬝ᵥ v' y = q y by
      simp only [v', dotProduct_smul, smul_dotProduct, smul_eq_mul, hv y, mul_one]
      exact Real.mul_self_sqrt (hq0 y), hq1]
  have hsum_pq : ∑ x : X, ∑ y : Y, p x * q y * γ = γ := by
    calc
      ∑ x : X, ∑ y : Y, p x * q y * γ = ∑ x : X, p x * (∑ y : Y, q y * γ) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = (∑ x : X, p x) * ((∑ y : Y, q y) * γ) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = γ := by rw [hp1, hq1, one_mul, one_mul]
  have hle_sum : γ ≤ ∑ x, ∑ y, B x y * (u' x ⬝ᵥ v' y) := by
    calc
      γ = ∑ x, ∑ y, p x * q y * γ := hsum_pq.symm
      _ ≤ ∑ x, ∑ y, p x * q y * (M x y * (u x ⬝ᵥ v y)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (huv x y) (mul_nonneg (hp0 x) (hq0 y))
      _ = ∑ x, ∑ y, B x y * (u' x ⬝ᵥ v' y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [B, u', v', Matrix.of_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hp_sq := Real.mul_self_sqrt (hp0 x)
          have hq_sq := Real.mul_self_sqrt (hq0 y)
          calc
            p x * q y * (M x y * (u x ⬝ᵥ v y)) =
                (Real.sqrt (p x) * Real.sqrt (p x)) * (Real.sqrt (q y) * Real.sqrt (q y)) *
                  (M x y * (u x ⬝ᵥ v y)) := by rw [hp_sq, hq_sq]
            _ = _ := by ring
  have hnorm := abs_sum_dotProduct_le_l2_opNorm B u' v'
  rw [hu', hv', Real.sqrt_one, mul_one, mul_one] at hnorm
  exact hle_sum.trans ((le_abs_self _).trans hnorm)

/-- **Exact margin of a Hadamard matrix**: every nonempty `N × N` real Hadamard matrix `H` has
`signMargin H = 1 / √N`. -/
theorem signMargin_eq_inv_sqrt_card_of_isHadamard [Fintype X] [DecidableEq X] [Nonempty X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    signMargin H = 1 / Real.sqrt (Fintype.card X) := by
  apply le_antisymm
  · have hup := signMargin_le_l2_opNorm_div_sqrt (X := X) (Y := X) (isSignMatrix_of_isHadamard hH)
    rw [l2_opNorm_of_isHadamard hH] at hup
    have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have heq : Real.sqrt (Fintype.card X) / Real.sqrt (Fintype.card X * Fintype.card X) =
        1 / Real.sqrt (Fintype.card X) := by
      rw [Real.sqrt_mul_self hXpos.le]; field_simp [(Real.sqrt_pos.mpr hXpos).ne']
      rw [Real.sq_sqrt hXpos.le]
    rwa [heq] at hup
  · exact inv_sqrt_card_right_le_signMargin (isSignMatrix_of_isHadamard hH)

/-- **Exact margin of the inner-product matrix**: `signMargin (ipMatrix ι) = 1 / √(2 ^ |ι|)`. -/
theorem signMargin_ipMatrix (ι : Type*) [Fintype ι] :
    signMargin (ipMatrix ι) = 1 / Real.sqrt (2 ^ Fintype.card ι) := by
  classical
  simpa [Fintype.card_fun, Fintype.card_bool] using
    signMargin_eq_inv_sqrt_card_of_isHadamard (isHadamard_ipMatrix ι)

end MarginBounds

section Witnesses

example : signRank (ipMatrix (Fin 1)) = 2 := by
  apply le_antisymm
  · simpa [Fintype.card_fun, Fintype.card_bool] using
      signRank_le_card_right (isSignMatrix_ipMatrix (Fin 1))
  · have hsq : 2 ≤ signRank (ipMatrix (Fin 1)) ^ 2 := by
      simpa using two_pow_le_signRank_ipMatrix_sq (Fin 1)
    nlinarith

example : signMargin (ipMatrix (Fin 1)) = 1 / Real.sqrt 2 := by
  simpa using signMargin_ipMatrix (Fin 1)

example : 2 ≤ signRank (ipMatrix (Fin 2)) := by
  have hsq : 4 ≤ signRank (ipMatrix (Fin 2)) ^ 2 := by
    simpa using two_pow_le_signRank_ipMatrix_sq (Fin 2)
  nlinarith

example : signMargin (ipMatrix (Fin 2)) = 1 / 2 := by
  have hsq : Real.sqrt (2 ^ Fintype.card (Fin 2)) = 2 := by
    norm_num [Real.sqrt_eq_iff_mul_self_eq_of_pos]
  simpa [hsq] using signMargin_ipMatrix (Fin 2)

example : (1 : ℕ∞) ≤ uppComplexity (ipMatrix (Fin 2)) := by
  simpa using uppComplexity_ipMatrix_ge_ceil_half (Fin 2)

private def allOnesTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1

private theorem isSignMatrix_allOnesTwo : IsSignMatrix allOnesTwo := fun _ _ => Or.inl rfl

example : signRank allOnesTwo = 1 :=
  le_antisymm (signRank_le_of_hasSignArrangement
      ⟨fun _ => ![1], fun _ => ![1], fun _ _ => by simp [allOnesTwo, dotProduct]⟩)
    (signRank_pos isSignMatrix_allOnesTwo)

example : signMargin allOnesTwo = 1 :=
  le_antisymm (signMargin_le_one isSignMatrix_allOnesTwo)
    (le_csSup (bddAbove_hasSignMargin isSignMatrix_allOnesTwo)
      ⟨1, fun _ => ![1], fun _ => ![1], fun _ => by simp [dotProduct],
        fun _ => by simp [dotProduct], fun _ _ => by simp [allOnesTwo, dotProduct]⟩)

example : ¬ IsSignMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) := fun h => by
  rcases h 0 0 with h0 | h0 <;> norm_num at h0

end Witnesses

end PaperLib.CommunicationComplexity
