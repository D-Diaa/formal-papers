module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.IncompleteOrthogonalization

/-!
# Constructive Truncated Arnoldi Iteration (`Arnoldi(t)` / `IOM(t)`)

Reusable numerical linear algebra infrastructure for the truncated Gram--Schmidt orthogonalization
sweep (`InnerProductSpace.truncatedArnoldiGS`) and the constructive `Arnoldi(t)` iteration
(`IOM(t)`) on `EuclideanSpace 𝕜 I`:

1. **Truncated Gram--Schmidt Sweep (`InnerProductSpace.truncatedArnoldiGS`)**: sequential
   orthogonalization of a target vector `w : E` against the trailing `t` basis vectors
   `v_i` (`i ≤ j` with `j < i + t`), vanishing identically at `t = 0`, exact linear
   decomposition `w = ∑ i, coeffs i • v i + rem`, and remainder orthogonality against the active
   trailing window under local orthonormality.
2. **Constructive `Arnoldi(t)` Basis and Banded Hessenberg Matrices (`Matrix.truncatedArnoldiVec`,
   `Matrix.truncatedArnoldiRem`, `Matrix.truncatedArnoldiBasis`, `Matrix.truncatedArnoldiHessMat`,
   `Matrix.truncatedArnoldiSubdiag`, `Matrix.truncatedArnoldiNext`)**: iterative Krylov basis
   vectors, unnormalized remainders, matrix basis columns, banded upper-Hessenberg projection
   matrices with leading-block recurrence, and trailing subdiagonal scalars.
3. **Realization of `Matrix.IsIOMDecomp`, Krylov Span, and `t = 0` Power-Basis Reduction
   (`Matrix.isIOMDecomp_truncatedArnoldi`, `Matrix.range_truncatedArnoldiBasis_eq_krylovSubspace`,
   `Matrix.truncatedArnoldiVec_zero_trunc`, `Matrix.exists_truncatedArnoldi_fin_three`)**: exact
   verification that non-breakdown `Arnoldi(t)` produces an `IOM(t)` decomposition spanning the
   `k`-th Krylov subspace `Module.End.krylovSubspace A.toEuclideanLin v₀ k`, reduction at `t = 0`
   to the normalized power basis, and a concrete `Fin 3` positive and separation witness.

## Main declarations

- `InnerProductSpace.truncatedArnoldiGS`, `InnerProductSpace.truncatedArnoldiGS_def`,
  `InnerProductSpace.truncatedArnoldiGS_zero`, `InnerProductSpace.eq_sum_truncatedArnoldiGS`,
  `InnerProductSpace.inner_truncatedArnoldiGS_snd_eq_zero`.
- `Matrix.truncatedArnoldiVec`, `Matrix.truncatedArnoldiRem`, `Matrix.truncatedArnoldiRem_def`,
  `Matrix.truncatedArnoldiVec_zero`, `Matrix.truncatedArnoldiVec_succ`,
  `Matrix.truncatedArnoldiRem_zero_trunc`.
- `Matrix.truncatedArnoldiBasis`, `Matrix.truncatedArnoldiBasis_def`,
  `Matrix.truncatedArnoldiBasis_apply`, `Matrix.truncatedArnoldiBasis_castSucc`,
  `Matrix.truncatedArnoldiBasis_last`.
- `Matrix.truncatedArnoldiHessMat`, `Matrix.truncatedArnoldiHessMat_def`,
  `Matrix.truncatedArnoldiHessMat_apply`, `Matrix.truncatedArnoldiHessMat_castSucc_castSucc`,
  `Matrix.truncatedArnoldiHessMat_last_castSucc`, `Matrix.truncatedArnoldiHessMat_last_right`.
- `Matrix.truncatedArnoldiSubdiag`, `Matrix.truncatedArnoldiSubdiag_def`,
  `Matrix.truncatedArnoldiSubdiag_zero`, `Matrix.truncatedArnoldiSubdiag_succ`,
  `Matrix.truncatedArnoldiNext`, `Matrix.truncatedArnoldiNext_def`,
  `Matrix.truncatedArnoldiNext_zero`, `Matrix.truncatedArnoldiNext_succ`.
- `Matrix.isIOMDecomp_truncatedArnoldi`, `Matrix.range_truncatedArnoldiBasis_eq_krylovSubspace`,
  `Matrix.truncatedArnoldiVec_zero_trunc`, `Matrix.exists_truncatedArnoldi_fin_three`.

## Formalization notes

None.
-/

public section

open scoped Matrix

/-! ### 1. Truncated Gram--Schmidt Orthogonalization Sweep -/

namespace InnerProductSpace

section TruncatedGS

/-- Truncated Gram--Schmidt orthogonalization sweep of `w` against `v : Fin (j + 1) → E`
with window parameter `t`, projecting only against indices `i ≤ j` satisfying `j < i + t`
and returning `(coeffs, rem)`. When `t = 0`, zero projections are performed. -/
@[expose] noncomputable def truncatedArnoldiGS (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) : (Fin (j + 1) → 𝕜) × E :=
  let res : Fin (j + 2) → E :=
    Fin.induction w (fun i r ↦ if j < (i : ℕ) + t then r - inner 𝕜 (v i) r • v i else r)
  (fun i : Fin (j + 1) ↦ if j < (i : ℕ) + t then inner 𝕜 (v i) (res i.castSucc) else 0,
   res (Fin.last (j + 1)))

/-- Definitional expansion of `InnerProductSpace.truncatedArnoldiGS`. -/
theorem truncatedArnoldiGS_def (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) :
    truncatedArnoldiGS 𝕜 t v w =
      let res : Fin (j + 2) → E :=
        Fin.induction w (fun i r ↦ if j < (i : ℕ) + t then r - inner 𝕜 (v i) r • v i else r)
      (fun i : Fin (j + 1) ↦ if j < (i : ℕ) + t then inner 𝕜 (v i) (res i.castSucc) else 0,
       res (Fin.last (j + 1))) := rfl

private def truncatedArnoldiGSRes (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) : Fin (j + 2) → E :=
  Fin.induction w (fun i r ↦ if j < (i : ℕ) + t then r - inner 𝕜 (v i) r • v i else r)

@[simp]
private lemma truncatedArnoldiGSRes_zero (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) :
    truncatedArnoldiGSRes 𝕜 t v w 0 = w :=
  Fin.induction_zero _ _

@[simp]
private lemma truncatedArnoldiGSRes_succ (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) (i : Fin (j + 1)) :
    truncatedArnoldiGSRes 𝕜 t v w i.succ =
      if j < (i : ℕ) + t then
        truncatedArnoldiGSRes 𝕜 t v w i.castSucc -
          inner 𝕜 (v i) (truncatedArnoldiGSRes 𝕜 t v w i.castSucc) • v i
      else truncatedArnoldiGSRes 𝕜 t v w i.castSucc :=
  Fin.induction_succ _ _ i

private lemma truncatedArnoldiGS_eq_res (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) :
    truncatedArnoldiGS 𝕜 t v w =
      (fun i : Fin (j + 1) ↦
        if j < (i : ℕ) + t then inner 𝕜 (v i) (truncatedArnoldiGSRes 𝕜 t v w i.castSucc) else 0,
       truncatedArnoldiGSRes 𝕜 t v w (Fin.last (j + 1))) := rfl

/-- At `t = 0`, `truncatedArnoldiGS` performs zero projections and returns `(0, w)`. -/
@[simp, grind =]
theorem truncatedArnoldiGS_zero (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) :
    truncatedArnoldiGS 𝕜 0 v w = (0, w) := by
  have hres : ∀ s : Fin (j + 2), truncatedArnoldiGSRes 𝕜 0 v w s = w := by
    intro s
    induction s using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hnot : ¬ j < (i : ℕ) + 0 := Nat.not_lt.mpr (Nat.le_of_lt_succ i.2)
      rw [truncatedArnoldiGSRes_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ih]
  rw [truncatedArnoldiGS_eq_res]
  ext1
  · ext i
    have hnot : ¬ j < (i : ℕ) + 0 := Nat.not_lt.mpr (Nat.le_of_lt_succ i.2)
    dsimp only
    split_ifs
    rfl
  · exact hres (Fin.last (j + 1))

private lemma truncatedArnoldiGSRes_eq_sub_sum (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) (s : Fin (j + 2)) :
    truncatedArnoldiGSRes 𝕜 t v w s =
      w - ∑ i : Fin (j + 1), if (i : ℕ) < (s : ℕ) then
        (truncatedArnoldiGS 𝕜 t v w).1 i • v i else 0 := by
  induction s using Fin.induction with
  | zero => simp
  | succ r ih =>
    have hstep : truncatedArnoldiGSRes 𝕜 t v w r.succ =
        truncatedArnoldiGSRes 𝕜 t v w r.castSucc - (truncatedArnoldiGS 𝕜 t v w).1 r • v r := by
      rw [truncatedArnoldiGSRes_succ, truncatedArnoldiGS_eq_res]
      dsimp only
      split_ifs with hr <;> simp
    rw [hstep, ih]
    have hsum : (∑ i : Fin (j + 1), if (i : ℕ) < (r.succ : ℕ) then
          (truncatedArnoldiGS 𝕜 t v w).1 i • v i else 0) =
        (∑ i : Fin (j + 1), if (i : ℕ) < (r.castSucc : ℕ) then
          (truncatedArnoldiGS 𝕜 t v w).1 i • v i else 0) +
          (truncatedArnoldiGS 𝕜 t v w).1 r • v r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, Fin.val_castSucc, lt_self_iff_false,
        zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : (i : ℕ) ≠ (r : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hiff : (i : ℕ) < (r : ℕ) + 1 ↔ (i : ℕ) < (r : ℕ) :=
        ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hir, Nat.lt_succ_of_lt⟩
      simp [hiff]
    rw [hsum]
    abel

/-- Exact linear decomposition of `w` into its truncated Gram--Schmidt projections and final
remainder: `w = ∑ i, (truncatedArnoldiGS 𝕜 t v w).1 i • v i + (truncatedArnoldiGS 𝕜 t v w).2`. -/
theorem eq_sum_truncatedArnoldiGS (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (t : ℕ) {j : ℕ}
    (v : Fin (j + 1) → E) (w : E) :
    w = (∑ i : Fin (j + 1), (truncatedArnoldiGS 𝕜 t v w).1 i • v i) +
      (truncatedArnoldiGS 𝕜 t v w).2 := by
  have hlast := truncatedArnoldiGSRes_eq_sub_sum 𝕜 t v w (Fin.last (j + 1))
  have hsum : (∑ i : Fin (j + 1), if (i : ℕ) < (Fin.last (j + 1) : ℕ) then
      (truncatedArnoldiGS 𝕜 t v w).1 i • v i else 0) =
      ∑ i : Fin (j + 1), (truncatedArnoldiGS 𝕜 t v w).1 i • v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.val_last, i.2]
  rw [hsum] at hlast
  have hsnd : (truncatedArnoldiGS 𝕜 t v w).2 = truncatedArnoldiGSRes 𝕜 t v w (Fin.last (j + 1)) :=
    rfl
  rw [hsnd, hlast]
  abel

private lemma inner_truncatedArnoldiGSRes_eq_zero {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {t j : ℕ} {v : Fin (j + 1) → E}
    (hnorm : ∀ a : Fin (j + 1), j < (a : ℕ) + t → ‖v a‖ = 1)
    (horth : ∀ a b : Fin (j + 1), a ≠ b → j < (a : ℕ) + t → j < (b : ℕ) + t →
      inner 𝕜 (v a) (v b) = 0)
    (w : E) (s : Fin (j + 2)) (i₀ : Fin (j + 1))
    (his : (i₀ : ℕ) < (s : ℕ)) (hit : j < (i₀ : ℕ) + t) :
    inner 𝕜 (v i₀) (truncatedArnoldiGSRes 𝕜 t v w s) = 0 := by
  induction s using Fin.induction with
  | zero => exact absurd his (Nat.not_lt_zero _)
  | succ r ih =>
    rw [truncatedArnoldiGSRes_succ]
    split_ifs with hrt
    · rw [inner_sub_right, inner_smul_right]
      rcases eq_or_ne i₀ r with rfl | hne
      · have hvv : inner 𝕜 (v i₀) (v i₀) = 1 := by
          simp [inner_self_eq_norm_sq_to_K, hnorm i₀ hit]
        rw [hvv, mul_one, sub_self]
      · have hir : (i₀ : ℕ) < (r : ℕ) := by
          have his' : (i₀ : ℕ) < (r : ℕ) + 1 := his
          exact lt_of_le_of_ne (Nat.lt_succ_iff.mp his') (Fin.val_ne_of_ne hne)
        rw [ih hir, horth i₀ r hne hit hrt, mul_zero, sub_zero]
    · have hir : (i₀ : ℕ) < (r : ℕ) := by
        have hne : i₀ ≠ r := fun h ↦ hrt (h ▸ hit)
        have his' : (i₀ : ℕ) < (r : ℕ) + 1 := his
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp his') (Fin.val_ne_of_ne hne)
      exact ih hir

/-- When the trailing `t` vectors `{v i | j < i + t}` are orthonormal, the final remainder
`(truncatedArnoldiGS 𝕜 t v w).2` is orthogonal to every vector in that window. -/
theorem inner_truncatedArnoldiGS_snd_eq_zero {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {t j : ℕ} {v : Fin (j + 1) → E}
    (hnorm : ∀ a : Fin (j + 1), j < (a : ℕ) + t → ‖v a‖ = 1)
    (horth : ∀ a b : Fin (j + 1), a ≠ b → j < (a : ℕ) + t → j < (b : ℕ) + t →
      inner 𝕜 (v a) (v b) = 0)
    (w : E) (i : Fin (j + 1)) (hit : j < (i : ℕ) + t) :
    inner 𝕜 (v i) (truncatedArnoldiGS 𝕜 t v w).2 = 0 := by
  rw [truncatedArnoldiGS_eq_res]
  exact inner_truncatedArnoldiGSRes_eq_zero hnorm horth w (Fin.last (j + 1)) i i.2 hit

end TruncatedGS

end InnerProductSpace

/-! ### 2. Constructive `Arnoldi(t)` Iteration, Banded Hessenberg Matrix,
  and `IOM(t)` Realization -/

namespace Matrix

section TruncatedArnoldi

open InnerProductSpace

/-- Constructive `Arnoldi(t)` Krylov basis vector sequence `(v_r)_{r ∈ ℕ}` generated by `A`, `v₀`,
and truncation parameter `t`, starting from `v_0 = ‖v₀‖⁻¹ • v₀`. -/
@[expose] noncomputable def truncatedArnoldiVec {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖v₀‖ : 𝕜)⁻¹ • v₀
  | r + 1 =>
    let rem := (truncatedArnoldiGS 𝕜 t (fun s : Fin (r + 1) ↦ truncatedArnoldiVec A v₀ t s)
      (A.toEuclideanLin (truncatedArnoldiVec A v₀ t r))).2
    (‖rem‖ : 𝕜)⁻¹ • rem
termination_by k => k
decreasing_by all_goals omega

/-- Unnormalized `Arnoldi(t)` remainder vector `rem_j` at step `j`, obtained by projecting
`A v_j` against the previous `t` vectors `v_i` (`i ≤ j` with `j < i + t`). -/
@[expose] noncomputable def truncatedArnoldiRem {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t j : ℕ) :
    EuclideanSpace 𝕜 I :=
  (truncatedArnoldiGS 𝕜 t (fun s : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t s)
    (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).2

/-- Definitional expansion of `Matrix.truncatedArnoldiRem`. -/
theorem truncatedArnoldiRem_def {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t j : ℕ) :
    truncatedArnoldiRem A v₀ t j =
      (truncatedArnoldiGS 𝕜 t (fun s : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t s)
        (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).2 := rfl

/-- Initial `Arnoldi(t)` vector `v_0 = ‖v₀‖⁻¹ • v₀`. -/
@[simp, grind =]
theorem truncatedArnoldiVec_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    truncatedArnoldiVec A v₀ t 0 = (‖v₀‖ : 𝕜)⁻¹ • v₀ := by
  rw [truncatedArnoldiVec]

/-- Stepwise `Arnoldi(t)` vector update `v_{r+1} = ‖rem_r‖⁻¹ • rem_r`. -/
@[simp, grind =]
theorem truncatedArnoldiVec_succ {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t r : ℕ) :
    truncatedArnoldiVec A v₀ t (r + 1) =
      (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜)⁻¹ • truncatedArnoldiRem A v₀ t r := by
  rw [truncatedArnoldiVec]
  rfl

/-- At `t = 0`, `truncatedArnoldiRem` performs zero projections and equals `A v_j`. -/
@[simp, grind =]
theorem truncatedArnoldiRem_zero_trunc {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    truncatedArnoldiRem A v₀ 0 j = A.toEuclideanLin (truncatedArnoldiVec A v₀ 0 j) := by
  rw [truncatedArnoldiRem_def, truncatedArnoldiGS_zero]

/-- Matrix `V_k ∈ M_{I × k}(𝕜)` whose columns are the first `k` `Arnoldi(t)` vectors
`v_0, ..., v_{k-1}`. -/
@[expose] noncomputable def truncatedArnoldiBasis {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    Matrix I (Fin k) 𝕜 :=
  Matrix.of fun i j ↦ (truncatedArnoldiVec A v₀ t j).ofLp i

/-- Definitional expansion of `Matrix.truncatedArnoldiBasis`. -/
theorem truncatedArnoldiBasis_def {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    truncatedArnoldiBasis A v₀ t k =
      Matrix.of fun (i : I) (j : Fin k) ↦ (truncatedArnoldiVec A v₀ t j).ofLp i := rfl

/-- Entrywise evaluation of `Matrix.truncatedArnoldiBasis`. -/
@[simp, grind =]
theorem truncatedArnoldiBasis_apply {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) (i : I) (j : Fin k) :
    truncatedArnoldiBasis A v₀ t k i j = (truncatedArnoldiVec A v₀ t j).ofLp i := rfl

/-- Prefix column restriction of `Matrix.truncatedArnoldiBasis`. -/
@[grind =]
theorem truncatedArnoldiBasis_castSucc {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) (i : I) (j : Fin k) :
    truncatedArnoldiBasis A v₀ t (k + 1) i j.castSucc =
      truncatedArnoldiBasis A v₀ t k i j := rfl

/-- Final column evaluation of `Matrix.truncatedArnoldiBasis`. -/
@[grind =]
theorem truncatedArnoldiBasis_last {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) (i : I) :
    truncatedArnoldiBasis A v₀ t (k + 1) i (Fin.last k) =
      (truncatedArnoldiVec A v₀ t k).ofLp i := rfl

/-- Banded upper-Hessenberg compression matrix `H_k ∈ M_{k × k}(𝕜)` generated by `k` steps
of `Arnoldi(t)`. -/
@[expose] noncomputable def truncatedArnoldiHessMat {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.of fun s c ↦
    if h : (s : ℕ) ≤ (c : ℕ) then
      (truncatedArnoldiGS 𝕜 t (fun r : Fin (c + 1) ↦ truncatedArnoldiVec A v₀ t r)
        (A.toEuclideanLin (truncatedArnoldiVec A v₀ t c))).1 ⟨s, Nat.lt_succ_of_le h⟩
    else if (s : ℕ) = (c : ℕ) + 1 then
      (‖truncatedArnoldiRem A v₀ t c‖ : 𝕜)
    else 0

/-- Definitional expansion of `Matrix.truncatedArnoldiHessMat`. -/
theorem truncatedArnoldiHessMat_def {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    truncatedArnoldiHessMat A v₀ t k =
      Matrix.of fun (s c : Fin k) ↦
        if h : (s : ℕ) ≤ (c : ℕ) then
          (truncatedArnoldiGS 𝕜 t (fun r : Fin (c + 1) ↦ truncatedArnoldiVec A v₀ t r)
            (A.toEuclideanLin (truncatedArnoldiVec A v₀ t c))).1 ⟨s, Nat.lt_succ_of_le h⟩
        else if (s : ℕ) = (c : ℕ) + 1 then
          (‖truncatedArnoldiRem A v₀ t c‖ : 𝕜)
        else 0 := rfl

/-- Entrywise evaluation of `Matrix.truncatedArnoldiHessMat`. -/
theorem truncatedArnoldiHessMat_apply {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) (s c : Fin k) :
    truncatedArnoldiHessMat A v₀ t k s c =
      if h : (s : ℕ) ≤ (c : ℕ) then
        (truncatedArnoldiGS 𝕜 t (fun r : Fin (c + 1) ↦ truncatedArnoldiVec A v₀ t r)
          (A.toEuclideanLin (truncatedArnoldiVec A v₀ t c))).1 ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then
        (‖truncatedArnoldiRem A v₀ t c‖ : 𝕜)
      else 0 := rfl

/-- Leading `j × j` principal block invariance of `Matrix.truncatedArnoldiHessMat`. -/
@[simp, grind =]
theorem truncatedArnoldiHessMat_castSucc_castSucc {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t j : ℕ) (s c : Fin j) :
    truncatedArnoldiHessMat A v₀ t (j + 1) s.castSucc c.castSucc =
      truncatedArnoldiHessMat A v₀ t j s c := by
  simp [truncatedArnoldiHessMat_apply]

/-- Bottom-left `1 × j` row of `Matrix.truncatedArnoldiHessMat A v₀ t (j + 1)`. -/
@[simp, grind =]
theorem truncatedArnoldiHessMat_last_castSucc {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t j : ℕ) (c : Fin j) :
    truncatedArnoldiHessMat A v₀ t (j + 1) (Fin.last j) c.castSucc =
      if (c : ℕ) + 1 = j then (‖truncatedArnoldiRem A v₀ t (j - 1)‖ : 𝕜) else 0 := by
  have hnot : ¬ j ≤ (c : ℕ) := Nat.not_le_of_gt c.2
  simp only [truncatedArnoldiHessMat_apply, Fin.val_last, Fin.val_castSucc, hnot, ↓reduceDIte]
  split_ifs with h1 h2
  · have hc : (c : ℕ) = j - 1 := by omega
    rw [hc]
  · omega
  · omega
  · rfl

/-- Final `(j + 1) × 1` column of `Matrix.truncatedArnoldiHessMat A v₀ t (j + 1)`. -/
@[simp, grind =]
theorem truncatedArnoldiHessMat_last_right {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t j : ℕ) (s : Fin (j + 1)) :
    truncatedArnoldiHessMat A v₀ t (j + 1) s (Fin.last j) =
      (truncatedArnoldiGS 𝕜 t (fun r : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t r)
        (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).1 s := by
  have hs : (s : ℕ) ≤ j := Nat.lt_succ_iff.mp s.2
  simp [truncatedArnoldiHessMat_apply, hs]

/-- Trailing subdiagonal scalar `h_{k, k-1}` of `k`-step `Arnoldi(t)` (zero at `k = 0`). -/
@[expose] noncomputable def truncatedArnoldiSubdiag {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) : 𝕜 :=
  match k with
  | 0 => 0
  | m + 1 => (‖truncatedArnoldiRem A v₀ t m‖ : 𝕜)

/-- Definitional expansion of `Matrix.truncatedArnoldiSubdiag`. -/
theorem truncatedArnoldiSubdiag_def {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    truncatedArnoldiSubdiag A v₀ t k =
      match k with
      | 0 => 0
      | m + 1 => (‖truncatedArnoldiRem A v₀ t m‖ : 𝕜) := rfl

/-- At `k = 0`, `truncatedArnoldiSubdiag` vanishes. -/
@[simp, grind =]
theorem truncatedArnoldiSubdiag_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    truncatedArnoldiSubdiag A v₀ t 0 = 0 := rfl

/-- At `k = m + 1`, `truncatedArnoldiSubdiag` equals `(‖truncatedArnoldiRem A v₀ t m‖ : 𝕜)`. -/
@[simp, grind =]
theorem truncatedArnoldiSubdiag_succ {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t m : ℕ) :
    truncatedArnoldiSubdiag A v₀ t (m + 1) = (‖truncatedArnoldiRem A v₀ t m‖ : 𝕜) := rfl

/-- Trailing normalized vector `v_k` produced at step `k` of `Arnoldi(t)`. -/
@[expose] noncomputable def truncatedArnoldiNext {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    EuclideanSpace 𝕜 I :=
  truncatedArnoldiVec A v₀ t k

/-- Definitional expansion of `Matrix.truncatedArnoldiNext`. -/
theorem truncatedArnoldiNext_def {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    truncatedArnoldiNext A v₀ t k = truncatedArnoldiVec A v₀ t k := rfl

/-- At `k = 0`, `truncatedArnoldiNext` equals `(‖v₀‖ : 𝕜)⁻¹ • v₀`. -/
@[simp, grind =]
theorem truncatedArnoldiNext_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    truncatedArnoldiNext A v₀ t 0 = (‖v₀‖ : 𝕜)⁻¹ • v₀ :=
  truncatedArnoldiVec_zero A v₀ t

/-- At `k = m + 1`, `truncatedArnoldiNext` equals `truncatedArnoldiVec A v₀ t (m + 1)`. -/
@[simp, grind =]
theorem truncatedArnoldiNext_succ {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t m : ℕ) :
    truncatedArnoldiNext A v₀ t (m + 1) = truncatedArnoldiVec A v₀ t (m + 1) := rfl

private lemma norm_smul_truncatedArnoldiVec_succ {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t r : ℕ) :
    (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜) • truncatedArnoldiVec A v₀ t (r + 1) =
      truncatedArnoldiRem A v₀ t r := by
  rw [truncatedArnoldiVec_succ]
  rcases eq_or_ne (truncatedArnoldiRem A v₀ t r) 0 with h0 | hne
  · simp [h0]
  · have hnorm : (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    exact smul_inv_smul₀ hnorm _

private lemma toEuclideanLin_truncatedArnoldiVec_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t r : ℕ) :
    A.toEuclideanLin (truncatedArnoldiVec A v₀ t r) =
      (∑ s : Fin (r + 1),
        (truncatedArnoldiGS 𝕜 t (fun u : Fin (r + 1) ↦ truncatedArnoldiVec A v₀ t u)
          (A.toEuclideanLin (truncatedArnoldiVec A v₀ t r))).1 s •
            truncatedArnoldiVec A v₀ t s) +
        (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜) • truncatedArnoldiVec A v₀ t (r + 1) := by
  rw [norm_smul_truncatedArnoldiVec_succ, truncatedArnoldiRem_def, ← eq_sum_truncatedArnoldiGS]

private lemma isBandedUpperHessenberg_truncatedArnoldiHessMat {I 𝕜 : Type*} [Fintype I]
    [DecidableEq I] [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    (truncatedArnoldiHessMat A v₀ t k).IsBandedUpperHessenberg t := by
  rw [Matrix.isBandedUpperHessenberg_iff, Matrix.isUpperHessenberg_fin_iff]
  refine ⟨fun s c hsc ↦ ?_, fun s c hsc ↦ ?_⟩
  · have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
    have hne : (s : ℕ) ≠ (c : ℕ) + 1 := by omega
    simp [truncatedArnoldiHessMat_apply, hnot, hne]
  · have hle : (s : ℕ) ≤ (c : ℕ) := by omega
    have hnot : ¬ (c : ℕ) < (s : ℕ) + t := by omega
    rw [truncatedArnoldiHessMat_apply]
    split_ifs
    rw [truncatedArnoldiGS_eq_res]
    dsimp only
    split_ifs
    rfl

private lemma mul_truncatedArnoldiBasis_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    A * truncatedArnoldiBasis A v₀ t k =
      truncatedArnoldiBasis A v₀ t k * truncatedArnoldiHessMat A v₀ t k +
        Matrix.of fun i (c : Fin k) ↦
          if (c : ℕ) + 1 = k then
            truncatedArnoldiSubdiag A v₀ t k * (truncatedArnoldiNext A v₀ t k).ofLp i
          else 0 := by
  induction k with
  | zero =>
    ext i c
    exact c.elim0
  | succ j ih =>
    ext i c
    cases c using Fin.lastCases with
    | last =>
      have hcol : (A * truncatedArnoldiBasis A v₀ t (j + 1)) i (Fin.last j) =
          (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j)).ofLp i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
      have hsum_ofLp :
          (∑ s : Fin (j + 1),
            (truncatedArnoldiGS 𝕜 t (fun u : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t u)
              (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).1 s •
                truncatedArnoldiVec A v₀ t s).ofLp i =
          ∑ s : Fin (j + 1),
            (truncatedArnoldiGS 𝕜 t (fun u : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t u)
              (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).1 s *
                (truncatedArnoldiVec A v₀ t s).ofLp i := by
        change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
          (∑ s : Fin (j + 1),
            (truncatedArnoldiGS 𝕜 t (fun u : Fin (j + 1) ↦ truncatedArnoldiVec A v₀ t u)
              (A.toEuclideanLin (truncatedArnoldiVec A v₀ t j))).1 s •
                truncatedArnoldiVec A v₀ t s)) i = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hcol, toEuclideanLin_truncatedArnoldiVec_eq]
      simp only [PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.mul_apply, truncatedArnoldiBasis_apply, truncatedArnoldiHessMat_last_right,
        Matrix.of_apply, Fin.val_last, ↓reduceIte, truncatedArnoldiSubdiag_succ,
        truncatedArnoldiNext_succ]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    | cast c' =>
      have hleft : (A * truncatedArnoldiBasis A v₀ t (j + 1)) i c'.castSucc =
          (A * truncatedArnoldiBasis A v₀ t j) i c' := by
        simp [Matrix.mul_apply]
      have hne : (c'.castSucc : ℕ) + 1 ≠ j + 1 := by
        simp only [Fin.val_castSucc]
        exact Nat.ne_of_lt (Nat.add_lt_add_right c'.2 1)
      rw [hleft, ih]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
        truncatedArnoldiBasis_castSucc, truncatedArnoldiHessMat_castSucc_castSucc,
        truncatedArnoldiBasis_last, truncatedArnoldiHessMat_last_castSucc, Matrix.of_apply, hne,
        ↓reduceIte, add_zero]
      congr 1
      split_ifs with hc
      · rw [← hc, truncatedArnoldiSubdiag_succ, truncatedArnoldiNext_succ, Nat.add_sub_cancel,
          mul_comm]
      · exact (mul_zero _).symm

private lemma norm_and_local_orth_of_nonbreakdown {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {A : Matrix I I 𝕜} {v₀ : EuclideanSpace 𝕜 I} {t k : ℕ}
    (hv₀ : v₀ ≠ 0) (hnb : ∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0) :
    ∀ m : ℕ, m ≤ k →
      (∀ j : ℕ, j ≤ m → ‖truncatedArnoldiVec A v₀ t j‖ = 1) ∧
      (∀ i j : ℕ, i < j → j ≤ m → j ≤ i + t →
        inner 𝕜 (truncatedArnoldiVec A v₀ t i) (truncatedArnoldiVec A v₀ t j) = 0) ∧
      (m < k → ∀ i : ℕ, i ≤ m → m < i + t →
        inner 𝕜 (truncatedArnoldiVec A v₀ t i) (truncatedArnoldiRem A v₀ t m) = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmk
    have hnorm_m : ∀ j : ℕ, j ≤ m → ‖truncatedArnoldiVec A v₀ t j‖ = 1 := by
      intro j hjm
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · exact (ih j hlt (hlt.le.trans hmk)).1 j le_rfl
      · rcases j with _ | r
        · rw [truncatedArnoldiVec_zero]
          exact norm_smul_inv_norm hv₀
        · have hrk : r < k := lt_of_lt_of_le (Nat.lt_succ_self r) hmk
          rw [truncatedArnoldiVec_succ]
          exact norm_smul_inv_norm (hnb ⟨r, hrk⟩)
    have horth_m : ∀ i j : ℕ, i < j → j ≤ m → j ≤ i + t →
        inner 𝕜 (truncatedArnoldiVec A v₀ t i) (truncatedArnoldiVec A v₀ t j) = 0 := by
      intro i j hij hjm hjit
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · exact (ih j hlt (hlt.le.trans hmk)).2.1 i j hij le_rfl hjit
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
        have hrk : r < k := lt_of_lt_of_le (Nat.lt_succ_self r) hmk
        have hrem := (ih r (Nat.lt_succ_self r) hrk.le).2.2 hrk i (Nat.lt_succ_iff.mp hij)
          (Nat.lt_of_succ_le hjit)
        rw [truncatedArnoldiVec_succ, inner_smul_right, hrem, mul_zero]
    refine ⟨hnorm_m, horth_m, fun hmk_lt i him hmit ↦ ?_⟩
    let v : Fin (m + 1) → EuclideanSpace 𝕜 I := fun s ↦ truncatedArnoldiVec A v₀ t s
    have hv_norm : ∀ a : Fin (m + 1), m < (a : ℕ) + t → ‖v a‖ = 1 :=
      fun a _ ↦ hnorm_m a (Nat.lt_succ_iff.mp a.2)
    have hv_orth : ∀ a b : Fin (m + 1), a ≠ b → m < (a : ℕ) + t → m < (b : ℕ) + t →
        inner 𝕜 (v a) (v b) = 0 := by
      intro a b hab hat hbt
      rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
      · exact horth_m a b hlt (Nat.lt_succ_iff.mp b.2)
          (le_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp b.2) hat))
      · exact absurd (Fin.ext heq) hab
      · rw [← inner_conj_symm,
          horth_m b a hgt (Nat.lt_succ_iff.mp a.2)
            (le_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp a.2) hbt)),
          map_zero]
    exact inner_truncatedArnoldiGS_snd_eq_zero hv_norm hv_orth
      (A.toEuclideanLin (truncatedArnoldiVec A v₀ t m)) ⟨i, Nat.lt_succ_of_le him⟩ hmit

private lemma conjTranspose_mul_truncatedArnoldiBasis_apply {I 𝕜 : Type*} [Fintype I]
    [DecidableEq I] [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ)
    (i j : Fin k) :
    ((truncatedArnoldiBasis A v₀ t k)ᴴ * truncatedArnoldiBasis A v₀ t k) i j =
      inner 𝕜 (truncatedArnoldiVec A v₀ t i) (truncatedArnoldiVec A v₀ t j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, truncatedArnoldiBasis_apply,
    PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]

private lemma conjTranspose_truncatedArnoldiBasis_toEuclideanLin_apply {I 𝕜 : Type*} [Fintype I]
    [DecidableEq I] [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ)
    (u : EuclideanSpace 𝕜 I) (i : Fin k) :
    ((truncatedArnoldiBasis A v₀ t k)ᴴ.toEuclideanLin u) i =
      inner 𝕜 (truncatedArnoldiVec A v₀ t i) u := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, truncatedArnoldiBasis_apply, PiLp.inner_apply,
    RCLike.star_def, mul_comm]

/-- Realization of `Matrix.IsIOMDecomp` for constructive `Arnoldi(t)`: under `v₀ ≠ 0` and
non-breakdown `∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0`, the `k`-step `Arnoldi(t)`
outputs form an exact `IOM(t)` decomposition of `A`. -/
theorem isIOMDecomp_truncatedArnoldi {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} {v₀ : EuclideanSpace 𝕜 I} {t k : ℕ} (hv₀ : v₀ ≠ 0)
    (hnb : ∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0) :
    A.IsIOMDecomp t (truncatedArnoldiBasis A v₀ t k) (truncatedArnoldiHessMat A v₀ t k)
      (truncatedArnoldiSubdiag A v₀ t k) (truncatedArnoldiNext A v₀ t k) := by
  have hband := isBandedUpperHessenberg_truncatedArnoldiHessMat A v₀ t k
  have hrel : A.IsArnoldiRelation (truncatedArnoldiBasis A v₀ t k)
      (truncatedArnoldiHessMat A v₀ t k) (truncatedArnoldiSubdiag A v₀ t k)
      (truncatedArnoldiNext A v₀ t k).ofLp :=
    Matrix.isArnoldiRelation_iff.mpr ⟨hband.1, mul_truncatedArnoldiBasis_eq A v₀ t k⟩
  have hprops := norm_and_local_orth_of_nonbreakdown hv₀ hnb k le_rfl
  refine Matrix.isIOMDecomp_iff.mpr ⟨hrel, hband, fun j ↦ ?_, fun i j hij hijt hjit ↦ ?_,
    fun i hkit ↦ ?_, ?_⟩
  · simp [conjTranspose_mul_truncatedArnoldiBasis_apply, inner_self_eq_norm_sq_to_K,
      hprops.1 j (Nat.le_of_lt j.2)]
  · rw [conjTranspose_mul_truncatedArnoldiBasis_apply]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact hprops.2.1 i j hlt (Nat.le_of_lt j.2) hjit
    · exact absurd (Fin.ext heq) hij
    · rw [← inner_conj_symm, hprops.2.1 j i hgt (Nat.le_of_lt i.2) hijt, map_zero]
  · rcases k with _ | m
    · exact i.elim0
    · have hrem := (norm_and_local_orth_of_nonbreakdown hv₀ hnb m (Nat.le_succ m)).2.2
        (Nat.lt_succ_self m) i (Nat.lt_succ_iff.mp i.2) (Nat.lt_of_succ_le hkit)
      have hnext : inner 𝕜 (truncatedArnoldiVec A v₀ t i)
          (truncatedArnoldiNext A v₀ t (m + 1)) = 0 := by
        rw [truncatedArnoldiNext_succ, truncatedArnoldiVec_succ, inner_smul_right, hrem, mul_zero]
      rw [conjTranspose_truncatedArnoldiBasis_toEuclideanLin_apply]
      exact hnext
  · exact Or.inr (hprops.1 k le_rfl)

private lemma set_range_fin_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    Set.range f = insert (f (Fin.last n)) (Set.range fun j : Fin n ↦ f j.castSucc) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, rfl⟩
    cases j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j' => exact Or.inr ⟨j', rfl⟩
  · rintro (rfl | ⟨j', rfl⟩)
    · exact ⟨Fin.last n, rfl⟩
    · exact ⟨j'.castSucc, rfl⟩

private lemma span_truncatedArnoldiVec_eq_krylovSubspace {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) (hv₀ : v₀ ≠ 0)
    (hnb : ∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0) :
    ∀ r : ℕ, r ≤ k →
      Submodule.span 𝕜 (Set.range fun j : Fin r ↦ truncatedArnoldiVec A v₀ t j) =
        Module.End.krylovSubspace A.toEuclideanLin v₀ r := by
  intro r hrk
  induction r with
  | zero =>
    have hrange : (Set.range fun j : Fin 0 ↦ truncatedArnoldiVec A v₀ t j) = ∅ := by
      ext x
      simp
    rw [hrange, Submodule.span_empty, Module.End.krylovSubspace_zero]
  | succ m ih =>
    rcases m with _ | m
    · have hrange : (Set.range fun j : Fin 1 ↦ truncatedArnoldiVec A v₀ t j) =
          {truncatedArnoldiVec A v₀ t 0} := by
        ext x
        simp
      have hnorm : (‖v₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₀)
      rw [hrange, Module.End.krylovSubspace_one, truncatedArnoldiVec_zero,
        Submodule.span_singleton_smul_eq (Ne.isUnit (inv_ne_zero hnorm))]
    · have hm1_le : m + 1 ≤ k := Nat.le_of_succ_le hrk
      have ih_m1 := ih hm1_le
      have hS_succ :
          Submodule.span 𝕜 (Set.range fun j : Fin (m + 2) ↦ truncatedArnoldiVec A v₀ t j) =
            (𝕜 ∙ truncatedArnoldiVec A v₀ t (m + 1)) ⊔
              Submodule.span 𝕜 (Set.range fun j : Fin (m + 1) ↦ truncatedArnoldiVec A v₀ t j) := by
        rw [set_range_fin_succ, Submodule.span_insert]
        rfl
      have hK_map_le :
          (Module.End.krylovSubspace A.toEuclideanLin v₀ (m + 1)).map A.toEuclideanLin ≤
            Module.End.krylovSubspace A.toEuclideanLin v₀ (m + 2) := by
        rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        change A.toEuclideanLin ((A.toEuclideanLin ^ j) v₀) ∈
          Module.End.krylovSubspace A.toEuclideanLin v₀ (m + 2)
        rw [← mul_apply_eq_comp, ← pow_succ']
        exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v₀ (Nat.succ_lt_succ hj)
      have hK_succ :
          Module.End.krylovSubspace A.toEuclideanLin v₀ (m + 2) =
            (𝕜 ∙ (A.toEuclideanLin ^ (m + 1)) v₀) ⊔
              Module.End.krylovSubspace A.toEuclideanLin v₀ (m + 1) := by
        refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v₀ (Nat.lt_succ_self _)))
          (Module.End.krylovSubspace_mono A.toEuclideanLin v₀ (Nat.le_succ _)))
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Submodule.mem_sup_right
            (Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v₀ hlt)
        · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      refine le_antisymm ?_ ?_
      · rw [hS_succ]
        refine sup_le ?_
          (ih_m1 ▸ Module.End.krylovSubspace_mono A.toEuclideanLin v₀ (Nat.le_succ _))
        rw [Submodule.span_singleton_le_iff_mem, truncatedArnoldiVec_succ]
        refine Submodule.smul_mem _ _ ?_
        have hrem_eq : truncatedArnoldiRem A v₀ t m =
            A.toEuclideanLin (truncatedArnoldiVec A v₀ t m) -
              ∑ s : Fin (m + 1),
                (truncatedArnoldiGS 𝕜 t (fun u : Fin (m + 1) ↦ truncatedArnoldiVec A v₀ t u)
                  (A.toEuclideanLin (truncatedArnoldiVec A v₀ t m))).1 s •
                    truncatedArnoldiVec A v₀ t s := by
          rw [eq_sub_iff_add_eq', truncatedArnoldiRem_def, ← eq_sum_truncatedArnoldiGS]
        rw [hrem_eq]
        refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_)
        · refine hK_map_le (Submodule.mem_map_of_mem ?_)
          rw [← ih_m1]
          exact Submodule.subset_span ⟨Fin.last m, rfl⟩
        · exact Module.End.krylovSubspace_mono A.toEuclideanLin v₀ (Nat.le_succ _)
            (ih_m1 ▸ Submodule.subset_span ⟨s, rfl⟩)
      · rw [hK_succ]
        refine sup_le ?_ (ih_m1.symm ▸ (hS_succ ▸ le_sup_right))
        rw [Submodule.span_singleton_le_iff_mem]
        have hpow_m : (A.toEuclideanLin ^ m) v₀ ∈
            Submodule.span 𝕜 (Set.range fun j : Fin (m + 1) ↦ truncatedArnoldiVec A v₀ t j) := by
          rw [ih_m1]
          exact Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin v₀ (Nat.lt_succ_self m)
        have hS_map_le :
            (Submodule.span 𝕜
              (Set.range fun j : Fin (m + 1) ↦ truncatedArnoldiVec A v₀ t j)).map
                A.toEuclideanLin ≤
              Submodule.span 𝕜
                (Set.range fun j : Fin (m + 2) ↦ truncatedArnoldiVec A v₀ t j) := by
          rw [Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
          change A.toEuclideanLin (truncatedArnoldiVec A v₀ t r) ∈ _
          have hrem_ne : truncatedArnoldiRem A v₀ t r ≠ 0 := hnb ⟨r, by omega⟩
          have hrem_smul : truncatedArnoldiRem A v₀ t r =
              (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜) • truncatedArnoldiVec A v₀ t (r + 1) := by
            rw [truncatedArnoldiVec_succ,
              smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hrem_ne))]
          have hAv_eq : A.toEuclideanLin (truncatedArnoldiVec A v₀ t r) =
              (∑ s : Fin (r + 1),
                (truncatedArnoldiGS 𝕜 t (fun u : Fin (r + 1) ↦ truncatedArnoldiVec A v₀ t u)
                  (A.toEuclideanLin (truncatedArnoldiVec A v₀ t r))).1 s •
                    truncatedArnoldiVec A v₀ t s) +
                (‖truncatedArnoldiRem A v₀ t r‖ : 𝕜) • truncatedArnoldiVec A v₀ t (r + 1) := by
            rw [← hrem_smul, truncatedArnoldiRem_def, ← eq_sum_truncatedArnoldiGS]
          rw [hAv_eq]
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_)
            (Submodule.smul_mem _ _ ?_)
          · exact Submodule.subset_span ⟨⟨s, by omega⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨r + 1, by omega⟩, rfl⟩
        have hpow_succ : (A.toEuclideanLin ^ (m + 1)) v₀ =
            A.toEuclideanLin ((A.toEuclideanLin ^ m) v₀) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hpow_succ]
        exact hS_map_le (Submodule.mem_map_of_mem hpow_m)

private lemma range_truncatedArnoldiBasis_eq_span {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t k : ℕ) :
    LinearMap.range (truncatedArnoldiBasis A v₀ t k).toEuclideanLin =
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ truncatedArnoldiVec A v₀ t j) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hsum : (truncatedArnoldiBasis A v₀ t k).toEuclideanLin y =
        ∑ j : Fin k, y j • truncatedArnoldiVec A v₀ t j := by
      apply WithLp.ofLp_injective 2
      ext i
      have hsum_ofLp : (∑ j : Fin k, y j • truncatedArnoldiVec A v₀ t j).ofLp i =
          ∑ j : Fin k, y j * (truncatedArnoldiVec A v₀ t j).ofLp i := by
        change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
          (∑ j : Fin k, y j • truncatedArnoldiVec A v₀ t j)) i = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hsum_ofLp]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        truncatedArnoldiBasis_apply, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨EuclideanSpace.single j 1, WithLp.ofLp_injective 2 ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, truncatedArnoldiBasis_apply,
      EuclideanSpace.single]

/-- Under `v₀ ≠ 0` and non-breakdown `∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0`, the columns
of `truncatedArnoldiBasis A v₀ t k` span `Module.End.krylovSubspace A.toEuclideanLin v₀ k`. -/
theorem range_truncatedArnoldiBasis_eq_krylovSubspace {I 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [RCLike 𝕜] {A : Matrix I I 𝕜} {v₀ : EuclideanSpace 𝕜 I} {t k : ℕ} (hv₀ : v₀ ≠ 0)
    (hnb : ∀ j : Fin k, truncatedArnoldiRem A v₀ t j ≠ 0) :
    LinearMap.range (truncatedArnoldiBasis A v₀ t k).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin v₀ k :=
  (range_truncatedArnoldiBasis_eq_span A v₀ t k).trans
    (span_truncatedArnoldiVec_eq_krylovSubspace A v₀ t k hv₀ hnb k le_rfl)

/-- At `t = 0`, `Arnoldi(0)` performs zero projections and produces the normalized power basis
`v_j = ‖A^j v₀‖⁻¹ • A^j v₀` for all `j ≤ k`. -/
theorem truncatedArnoldiVec_zero_trunc {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} {v₀ : EuclideanSpace 𝕜 I} {k : ℕ} (hv₀ : v₀ ≠ 0)
    (hnb : ∀ j : Fin k, truncatedArnoldiRem A v₀ 0 j ≠ 0) :
    ∀ j : ℕ, j ≤ k →
      (A.toEuclideanLin ^ j) v₀ ≠ 0 ∧
        truncatedArnoldiVec A v₀ 0 j =
          (‖(A.toEuclideanLin ^ j) v₀‖ : 𝕜)⁻¹ • (A.toEuclideanLin ^ j) v₀ := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨hv₀, truncatedArnoldiVec_zero A v₀ 0⟩
  | succ j ih =>
    intro hjk
    have hjk_lt : j < k := Nat.lt_of_succ_le hjk
    obtain ⟨hpow_ne, hvec_j⟩ := ih hjk_lt.le
    have hrem_ne : truncatedArnoldiRem A v₀ 0 j ≠ 0 := hnb ⟨j, hjk_lt⟩
    have hrem_eq : truncatedArnoldiRem A v₀ 0 j =
        (‖(A.toEuclideanLin ^ j) v₀‖ : 𝕜)⁻¹ • (A.toEuclideanLin ^ (j + 1)) v₀ := by
      rw [truncatedArnoldiRem_zero_trunc, hvec_j, map_smul, pow_succ', mul_apply_eq_comp]
    have hpow_succ_ne : (A.toEuclideanLin ^ (j + 1)) v₀ ≠ 0 := by
      intro h0
      apply hrem_ne
      rw [hrem_eq, h0, smul_zero]
    refine ⟨hpow_succ_ne, ?_⟩
    rw [truncatedArnoldiVec_succ, hrem_eq, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos (norm_pos_iff.mpr hpow_ne), smul_smul]
    congr 1
    have hc1 : (‖(A.toEuclideanLin ^ j) v₀‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hpow_ne)
    have hc2 : (‖(A.toEuclideanLin ^ (j + 1)) v₀‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hpow_succ_ne)
    push_cast
    field_simp [hc1, hc2]

private lemma fin_three_witness_aux :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 1, 0], ![1, 0, 0], ![0, 1, 0]]
    let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    v₀ ≠ 0 ∧
      (∀ t : ℕ, t ≤ 1 →
        (∀ j : Fin 3, truncatedArnoldiRem A v₀ t j ≠ 0) ∧
        A.IsIOMDecomp t (truncatedArnoldiBasis A v₀ t 3) (truncatedArnoldiHessMat A v₀ t 3)
          (truncatedArnoldiSubdiag A v₀ t 3) (truncatedArnoldiNext A v₀ t 3) ∧
        LinearMap.range (truncatedArnoldiBasis A v₀ t 3).toEuclideanLin =
          Module.End.krylovSubspace A.toEuclideanLin v₀ 3) ∧
      ¬ A.IsIOMDecomp 1 (truncatedArnoldiBasis A v₀ 0 3) (truncatedArnoldiHessMat A v₀ 0 3)
          (truncatedArnoldiSubdiag A v₀ 0 3) (truncatedArnoldiNext A v₀ 0 3) ∧
      ¬ A.IsIOMDecomp 2 (truncatedArnoldiBasis A v₀ 1 3) (truncatedArnoldiHessMat A v₀ 1 3)
          (truncatedArnoldiSubdiag A v₀ 1 3) (truncatedArnoldiNext A v₀ 1 3) := by
  intro A v₀
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v₀, EuclideanSpace.single] at h0
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have hvec0 (t : ℕ) : truncatedArnoldiVec A v₀ t 0 = v₀ := by
    rw [truncatedArnoldiVec_zero, hv₀_norm]
    simp
  -- Case t = 0
  have hrem0_0 : truncatedArnoldiRem A v₀ 0 0 = WithLp.toLp 2 ![1, 1, 0] := by
    rw [truncatedArnoldiRem_zero_trunc, hvec0 0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, v₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.single]
  have hrem0_0_ne : truncatedArnoldiRem A v₀ 0 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    rw [hrem0_0] at h0
    simp at h0
  have hrem0_0_norm : ‖truncatedArnoldiRem A v₀ 0 0‖ = Real.sqrt 2 := by
    rw [hrem0_0, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hvec0_1 : truncatedArnoldiVec A v₀ 0 1 =
      WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0] := by
    rw [truncatedArnoldiVec_succ, hrem0_0_norm, hrem0_0]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp
  have hrem0_1 : truncatedArnoldiRem A v₀ 0 1 =
      WithLp.toLp 2 ![2 * (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
    rw [truncatedArnoldiRem_zero_trunc, hvec0_1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
  have hrem0_1_ne : truncatedArnoldiRem A v₀ 0 1 ≠ 0 := fun h ↦ by
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    rw [hrem0_1] at h2
    simp at h2
  have hrem0_1_norm : ‖truncatedArnoldiRem A v₀ 0 1‖ = Real.sqrt 3 := by
    rw [hrem0_1, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Nat.succ_eq_add_one, Nat.reduceAdd, Real.norm_eq_abs, sq_abs]
    have hsum :
        ![2 * (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] 0 ^ 2 +
          ![2 * (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] 1 ^ 2 +
          ![2 * (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] 2 ^ 2 =
        (2 * (Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 := rfl
    have hsq : (2 * (Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 3 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [hsum, hsq]
  have hvec0_2 : truncatedArnoldiVec A v₀ 0 2 =
      WithLp.toLp 2 ![2 * (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹,
        (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹, (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹] := by
    rw [truncatedArnoldiVec_succ, hrem0_1_norm, hrem0_1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp; ring
  have hrem0_2_ne : truncatedArnoldiRem A v₀ 0 2 ≠ 0 := fun h ↦ by
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    rw [truncatedArnoldiRem_zero_trunc, hvec0_2] at h2
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h2
  have hnb0 : ∀ j : Fin 3, truncatedArnoldiRem A v₀ 0 j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact hrem0_0_ne
    · exact hrem0_1_ne
    · exact hrem0_2_ne
  -- Case t = 1
  have hrem1_0 : truncatedArnoldiRem A v₀ 1 0 = WithLp.toLp 2 ![0, 1, 0] := by
    rw [truncatedArnoldiRem_def, truncatedArnoldiGS_eq_res, ← Fin.succ_last,
      truncatedArnoldiGSRes_succ, show (Fin.last 0 : Fin 1).castSucc = 0 from rfl,
      truncatedArnoldiGSRes_zero]
    simp only [Fin.last_zero, Fin.val_zero, zero_add, Nat.lt_one_iff, ↓reduceIte, hvec0 1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, v₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, EuclideanSpace.single]
  have hrem1_0_ne : truncatedArnoldiRem A v₀ 1 0 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    rw [hrem1_0] at h1
    simp at h1
  have hrem1_0_norm : ‖truncatedArnoldiRem A v₀ 1 0‖ = 1 := by
    rw [hrem1_0, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hvec1_1 : truncatedArnoldiVec A v₀ 1 1 = WithLp.toLp 2 ![0, 1, 0] := by
    rw [truncatedArnoldiVec_succ, hrem1_0_norm, hrem1_0]
    simp
  have hrem1_1 : truncatedArnoldiRem A v₀ 1 1 = WithLp.toLp 2 ![1, 0, 1] := by
    rw [truncatedArnoldiRem_def, truncatedArnoldiGS_eq_res, ← Fin.succ_last,
      truncatedArnoldiGSRes_succ, show (Fin.last 1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      truncatedArnoldiGSRes_succ, show (0 : Fin 2).castSucc = 0 from rfl,
      truncatedArnoldiGSRes_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [Fin.val_zero, zero_add, show ¬ (1 : ℕ) < 1 by omega, ↓reduceIte,
      Fin.val_one, show (1 : ℕ) < 1 + 1 by omega]
    have hinner : inner ℝ (truncatedArnoldiVec A v₀ 1 1)
        (A.toEuclideanLin (truncatedArnoldiVec A v₀ 1 1)) = 0 := by
      rw [hvec1_1]
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hinner, zero_smul, sub_zero, hvec1_1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hrem1_1_ne : truncatedArnoldiRem A v₀ 1 1 ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    rw [hrem1_1] at h0
    simp at h0
  have hrem1_1_norm : ‖truncatedArnoldiRem A v₀ 1 1‖ = Real.sqrt 2 := by
    rw [hrem1_1, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hvec1_2 : truncatedArnoldiVec A v₀ 1 2 =
      WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] := by
    rw [truncatedArnoldiVec_succ, hrem1_1_norm, hrem1_1]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp
  have hrem1_2_ne : truncatedArnoldiRem A v₀ 1 2 ≠ 0 := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    rw [truncatedArnoldiRem_def, truncatedArnoldiGS_eq_res, ← Fin.succ_last,
      truncatedArnoldiGSRes_succ, show (Fin.last 2 : Fin 3).castSucc = (1 : Fin 3).succ from rfl,
      truncatedArnoldiGSRes_succ, show (1 : Fin 3).castSucc = (0 : Fin 3).succ from rfl,
      truncatedArnoldiGSRes_succ, show (0 : Fin 3).castSucc = 0 from rfl,
      truncatedArnoldiGSRes_zero, show (Fin.last 2 : Fin 3) = 2 from rfl] at h1
    simp only [Fin.val_zero, zero_add, show ¬ (2 : ℕ) < 1 by omega, ↓reduceIte,
      Fin.val_one, show ¬ (2 : ℕ) < 1 + 1 by omega, Fin.val_two,
      show (2 : ℕ) < 2 + 1 by omega, hvec1_2] at h1
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h1
  have hnb1 : ∀ j : Fin 3, truncatedArnoldiRem A v₀ 1 j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact hrem1_0_ne
    · exact hrem1_1_ne
    · exact hrem1_2_ne
  refine ⟨hv₀_ne, fun t ht ↦ ?_, fun hbad0 ↦ ?_, fun hbad1 ↦ ?_⟩
  · interval_cases t
    · exact ⟨hnb0, isIOMDecomp_truncatedArnoldi hv₀_ne hnb0,
        range_truncatedArnoldiBasis_eq_krylovSubspace hv₀_ne hnb0⟩
    · exact ⟨hnb1, isIOMDecomp_truncatedArnoldi hv₀_ne hnb1,
        range_truncatedArnoldiBasis_eq_krylovSubspace hv₀_ne hnb1⟩
  · have horth01 :=
      (Matrix.isIOMDecomp_iff.mp hbad0).2.2.2.1 0 1 (by decide) (by decide) (by decide)
    rw [conjTranspose_mul_truncatedArnoldiBasis_apply] at horth01
    simp only [Fin.val_zero, Fin.val_one] at horth01
    rw [hvec0 0, hvec0_1] at horth01
    simp [v₀, PiLp.inner_apply, EuclideanSpace.single] at horth01
  · have horth02 :=
      (Matrix.isIOMDecomp_iff.mp hbad1).2.2.2.1 0 2 (by decide) (by decide) (by decide)
    rw [conjTranspose_mul_truncatedArnoldiBasis_apply] at horth02
    simp only [Fin.val_zero, Fin.val_two] at horth02
    rw [hvec0 1, hvec1_2] at horth02
    simp [v₀, PiLp.inner_apply, EuclideanSpace.single] at horth02

/-- Concrete `Fin 3` non-vacuity and separation witness for `Arnoldi(0)` and `Arnoldi(1)`:
exhibits `A : Matrix (Fin 3) (Fin 3) ℝ` and `v₀ ≠ 0` satisfying non-breakdown, `Matrix.IsIOMDecomp`,
and full Krylov span for both `t = 0` and `t = 1`, while showing that `t = 0` fails `IOM(1)` and
`t = 1` fails `IOM(2)`. -/
theorem exists_truncatedArnoldi_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v₀ : EuclideanSpace ℝ (Fin 3)),
      v₀ ≠ 0 ∧
      (∀ t : ℕ, t ≤ 1 →
        (∀ j : Fin 3, truncatedArnoldiRem A v₀ t j ≠ 0) ∧
        A.IsIOMDecomp t (truncatedArnoldiBasis A v₀ t 3) (truncatedArnoldiHessMat A v₀ t 3)
          (truncatedArnoldiSubdiag A v₀ t 3) (truncatedArnoldiNext A v₀ t 3) ∧
        LinearMap.range (truncatedArnoldiBasis A v₀ t 3).toEuclideanLin =
          Module.End.krylovSubspace A.toEuclideanLin v₀ 3) ∧
      ¬ A.IsIOMDecomp 1 (truncatedArnoldiBasis A v₀ 0 3) (truncatedArnoldiHessMat A v₀ 0 3)
          (truncatedArnoldiSubdiag A v₀ 0 3) (truncatedArnoldiNext A v₀ 0 3) ∧
      ¬ A.IsIOMDecomp 2 (truncatedArnoldiBasis A v₀ 1 3) (truncatedArnoldiHessMat A v₀ 1 3)
          (truncatedArnoldiSubdiag A v₀ 1 3) (truncatedArnoldiNext A v₀ 1 3) :=
  ⟨_, _, fin_three_witness_aux⟩

end TruncatedArnoldi

end Matrix
