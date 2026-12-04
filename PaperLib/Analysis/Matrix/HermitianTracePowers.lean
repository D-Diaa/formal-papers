module

public import PaperLib.Analysis.Matrix.InducedColumnNorm

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Spectral Trace Inequalities and Operator-Norm Identities for Real Hermitian Matrices

Provides paper-independent spectral-decomposition trace inequalities and Euclidean operator-norm
bounds for real symmetric (`IsHermitian`) and positive semidefinite (`PosSemidef`) matrices:
- `Matrix.exists_orth_diag_of_isHermitian`: real orthogonal diagonalization
  `H = U * diagonal ev * Uᵀ`.
- `Matrix.opNorm_pow_two_mul_le_trace_of_isHermitian`: `‖H‖₂^{2s} ≤ Tr(H^{2s})` for `s ≥ 1`.
- `Matrix.trace_le_rank_mul_opNorm_of_posSemidef`: `Tr(Q) ≤ rank(Q) · ‖Q‖₂` for PSD `Q`.
- `Matrix.trace_mul_le_opNorm_mul_trace`: `Tr(P Q) ≤ ‖Q‖₂ · Tr(P)` for PSD `P` and real `Q`.
- `Matrix.trace_pow_mul_pow_mul_le`: asymmetric trace-power Hölder/AM-GM inequality
  `Tr(X^r B Y^{2s-2-r} B) ≤ (r/(2s-2)) Tr(X^{2s-2} B^2) + ((2s-2-r)/(2s-2)) Tr(Y^{2s-2} B^2)`.
- `Matrix.convexOn_isHermitian_trace_pow_two_mul`: convexity of `H ↦ Tr(H^{2s})` on symmetric
  matrices.
- `Matrix.opNorm_transpose_eq`, `Matrix.opNorm_sq_le_opNorm_mul_transpose`, and
  `Matrix.opNorm_mul_transpose_le_opNorm_sq`: Euclidean operator norm identities `‖Bᵀ‖₂ = ‖B‖₂`
  and `‖B Bᵀ‖₂ = ‖B‖₂^2`.
- `Matrix.hermitianTracePowers_fin_one_witness`: non-vacuity witness on `1 × 1` identity.
-/

public section

open ComplexOrder

namespace Matrix

/-- Nonnegative real scalar multiple of a real positive semidefinite matrix is PSD. -/
theorem posSemidef_smul_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • M).PosSemidef :=
  hM.smul hc

/-- Unitary conjugation commutes with natural-number powers. -/
private lemma conj_pow_of_star_mul_self {d : ℕ} (U D : Matrix (Fin d) (Fin d) ℝ)
    (hU : star U * U = 1) (k : ℕ) :
    (U * D * star U) ^ k = U * D ^ k * star U := by
  induction k with
  | zero =>
      simp only [pow_zero, mul_one]
      exact (mul_eq_one_comm.mp hU).symm
  | succ k ih =>
      calc (U * D * star U) ^ (k + 1)
          = (U * D * star U) ^ k * (U * D * star U) := pow_succ _ k
        _ = (U * D ^ k * star U) * (U * D * star U) := by rw [ih]
        _ = U * D ^ k * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * star U := by rw [hU]; simp only [mul_one, Matrix.mul_assoc]
        _ = U * D ^ (k + 1) * star U := by rw [pow_succ]

/-- Real spectral theorem in explicit orthogonal form `H = U * diagonal ev * Uᵀ`. -/
theorem exists_orth_diag_of_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (ev : Fin d → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ H = U * diagonal ev * Uᵀ := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  refine ⟨U, hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self hH.eigenvectorUnitary)
  · simpa [U, Matrix.star_eq_conjTranspose] using
      (Unitary.coe_mul_star_self hH.eigenvectorUnitary)
  · have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec

/-- Multiplication by an orthogonal matrix `U` (`Uᵀ * U = 1`) preserves Euclidean norm. -/
theorem norm_toEuclideanLin_orth {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]
  have hsum : ∑ i : Fin d, (U *ᵥ x.ofLp) i ^ 2 = (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) := by
    simp [dotProduct, sq]
  rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    one_mulVec]
  simp [dotProduct, sq]

/-- Trace of `H ^ k` equals `∑ a, ev a ^ k` in an orthonormal eigenbasis. -/
theorem trace_pow_eq_sum_of_orth_diag {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ}
    {ev : Fin d → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * diagonal ev * Uᵀ) (k : ℕ) :
    (H ^ k).trace = ∑ a : Fin d, ev a ^ k := by
  have hstar : star U * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU
  have hpow : H ^ k = U * diagonal (fun a ↦ ev a ^ k) * Uᵀ := by
    rw [hH]
    have hp := conj_pow_of_star_mul_self U (diagonal ev) hstar k
    simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
    exact hp
  rw [hpow, Matrix.trace_mul_cycle, hU, one_mul, trace_diagonal]

/-- Euclidean operator norm of `H` satisfies `‖H‖ ^ (2 * s) ≤ Tr(H^{2s})` for any `s ≥ 1`. -/
theorem opNorm_pow_two_mul_le_trace_of_isHermitian {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) {s : ℕ} (hs : 1 ≤ s) :
    ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * s) ≤ (H ^ (2 * s)).trace := by
  obtain ⟨U, ev, hUtU, hUUt, hdecomp⟩ := exists_orth_diag_of_isHermitian hH
  rw [trace_pow_eq_sum_of_orth_diag hUtU hdecomp (2 * s)]
  have hev_bound : ∀ a : Fin d, ev a ^ (2 * s) ≤ ∑ b : Fin d, ev b ^ (2 * s) := fun a ↦
    Finset.single_le_sum (fun b _ ↦ Even.pow_nonneg (even_two_mul s) (ev b)) (Finset.mem_univ a)
  set S : ℝ := ∑ b : Fin d, ev b ^ (2 * s)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun b _ ↦ Even.pow_nonneg (even_two_mul s) (ev b)
  have hop_le : ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ S ^ ((1 : ℝ) / (2 * s)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hS_nn _) fun x ↦ ?_
    have hmul : H.toEuclideanLin.toContinuousLinearMap x =
        U.toEuclideanLin ((diagonal ev).toEuclideanLin (Uᵀ.toEuclideanLin x)) := by
      rw [hdecomp]
      ext i
      simp [Matrix.toLpLin_apply, mulVec_mulVec]
    rw [hmul, norm_toEuclideanLin_orth hUtU]
    have hUUt' : Uᵀ.transpose * Uᵀ = 1 := by simpa [Matrix.transpose_transpose] using hUUt
    have hnorm_y : ‖Uᵀ.toEuclideanLin x‖ = ‖x‖ := norm_toEuclideanLin_orth hUUt' x
    set y : EuclideanSpace ℝ (Fin d) := Uᵀ.toEuclideanLin x
    have hdiag_sq : ‖(diagonal ev).toEuclideanLin y‖ ^ 2 ≤
        (S ^ ((1 : ℝ) / (2 * s))) ^ 2 * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, mulVec_diagonal]
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have habs : |ev a| ≤ S ^ ((1 : ℝ) / (2 * s)) := by
        have h2s_cast : (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) := by push_cast; rfl
        rw [h2s_cast, ← Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg hS_nn _)
          (by positivity : (0 : ℝ) < ((2 * s : ℕ) : ℝ)),
          ← Real.rpow_mul hS_nn, one_div_mul_cancel (by positivity : ((2 * s : ℕ) : ℝ) ≠ 0),
          Real.rpow_one, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
        exact hev_bound a
      calc ev a ^ 2 = |ev a| ^ 2 := (sq_abs _).symm
        _ ≤ (S ^ ((1 : ℝ) / (2 * s))) ^ 2 := by gcongr
    have hdiag : ‖(diagonal ev).toEuclideanLin y‖ ≤ S ^ ((1 : ℝ) / (2 * s)) * ‖y‖ := by
      have hrhs_nn : 0 ≤ S ^ ((1 : ℝ) / (2 * s)) * ‖y‖ :=
        mul_nonneg (Real.rpow_nonneg hS_nn _) (norm_nonneg _)
      rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow]
      exact hdiag_sq
    simpa [hnorm_y] using hdiag
  calc ‖H.toEuclideanLin.toContinuousLinearMap‖ ^ (2 * s)
      ≤ (S ^ ((1 : ℝ) / (2 * s))) ^ (2 * s) :=
        pow_le_pow_left₀ (norm_nonneg _) hop_le (2 * s)
    _ = S := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, Nat.cast_mul, Nat.cast_ofNat,
          one_div_mul_cancel (by positivity : (2 * (s : ℝ)) ≠ 0), Real.rpow_one]

/-- Trace of a Hermitian PSD matrix `Q` of rank `≤ r` is at most `r * ‖Q‖₂`. -/
theorem trace_le_rank_mul_opNorm_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) {r : ℕ} (hr : Q.rank ≤ r) :
    Q.trace ≤ (r : ℝ) * ‖Q.toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨U, ev, hUtU, _, hdecomp⟩ := exists_orth_diag_of_isHermitian hQ.1
  have htr : Q.trace = ∑ a : Fin d, ev a := by
    simpa using trace_pow_eq_sum_of_orth_diag hUtU hdecomp 1
  have hev_nn : ∀ a : Fin d, 0 ≤ ev a := fun a ↦ by
    have h1 : Uᵀ * Q * U = diagonal ev := by
      rw [hdecomp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, one_mul, Matrix.mul_assoc,
        hUtU, mul_one]
    have hdiag_psd : (diagonal ev).PosSemidef := by
      rw [← h1]; exact hQ.conjTranspose_mul_mul_same U
    simpa [diagonal, dotProduct, mulVec] using hdiag_psd.2 (Finsupp.single a (1 : ℝ))
  have hev_le_norm : ∀ a : Fin d, ev a ≤ ‖Q.toEuclideanLin.toContinuousLinearMap‖ := fun a ↦ by
    let e_a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    let u_a : EuclideanSpace ℝ (Fin d) := U.toEuclideanLin e_a
    have hu_norm : ‖u_a‖ = 1 := by
      rw [norm_toEuclideanLin_orth hUtU]
      simp [e_a, PiLp.norm_single]
    have hQu : Q.toEuclideanLin u_a = ev a • u_a := by
      rw [hdecomp]
      ext i
      simp only [u_a, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mulVec_mulVec e_a.ofLp (U * diagonal ev * Uᵀ) U, Matrix.mul_assoc (U * diagonal ev),
        hUtU, Matrix.mul_one]
      simp only [e_a, mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hop_u : ‖Q.toEuclideanLin u_a‖ ≤ ‖Q.toEuclideanLin.toContinuousLinearMap‖ * ‖u_a‖ :=
      ContinuousLinearMap.le_opNorm (Q.toEuclideanLin.toContinuousLinearMap) u_a
    calc ev a = ‖ev a • u_a‖ := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (hev_nn a)]
      _ = ‖Q.toEuclideanLin u_a‖ := by rw [hQu]
      _ ≤ ‖Q.toEuclideanLin.toContinuousLinearMap‖ * ‖u_a‖ := hop_u
      _ = ‖Q.toEuclideanLin.toContinuousLinearMap‖ := by rw [hu_norm, mul_one]
  have hcard_supp : (Finset.univ.filter fun a : Fin d ↦ ev a ≠ 0).card ≤ r := by
    have hrank_diag : (diagonal ev).rank = (Finset.univ.filter fun a : Fin d ↦ ev a ≠ 0).card := by
      rw [Matrix.rank_diagonal, ← Fintype.card_subtype]
    have hrank_eq : Q.rank = (diagonal ev).rank := by
      apply le_antisymm
      · rw [hdecomp]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      · have h1 : Uᵀ * Q * U = diagonal ev := by
          rw [hdecomp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, one_mul, Matrix.mul_assoc,
            hUtU, mul_one]
        rw [← h1]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega
  rw [htr]
  have hsum_supp : ∑ a : Fin d, ev a =
      ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ ev a ≠ 0), ev a := by
    rw [Finset.sum_filter_of_ne]
    intro a _ ha
    exact ha
  rw [hsum_supp]
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ ev a ≠ 0), ev a
      ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin d ↦ ev a ≠ 0),
          ‖Q.toEuclideanLin.toContinuousLinearMap‖ :=
        Finset.sum_le_sum fun a _ ↦ hev_le_norm a
    _ = ((Finset.univ.filter (fun a : Fin d ↦ ev a ≠ 0)).card : ℝ) *
          ‖Q.toEuclideanLin.toContinuousLinearMap‖ := by
        simp [nsmul_eq_mul]
    _ ≤ (r : ℝ) * ‖Q.toEuclideanLin.toContinuousLinearMap‖ := by
        gcongr

/-- For Hermitian PSD `P` and real `Q`, `Tr(P Q) ≤ ‖Q‖₂ Tr(P)`. -/
theorem trace_mul_le_opNorm_mul_trace {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP_psd : P.PosSemidef) (Q : Matrix (Fin d) (Fin d) ℝ) :
    (P * Q).trace ≤ ‖Q.toEuclideanLin.toContinuousLinearMap‖ * P.trace := by
  obtain ⟨U, ev, hUtU, _, hdecomp⟩ := exists_orth_diag_of_isHermitian hP_psd.1
  have htrP : P.trace = ∑ a : Fin d, ev a := by
    simpa using trace_pow_eq_sum_of_orth_diag hUtU hdecomp 1
  have hev_nn : ∀ a : Fin d, 0 ≤ ev a := fun a ↦ by
    have h1 : Uᵀ * P * U = diagonal ev := by
      rw [hdecomp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, one_mul, Matrix.mul_assoc,
        hUtU, mul_one]
    have hdiag_psd : (diagonal ev).PosSemidef := by
      rw [← h1]; exact hP_psd.conjTranspose_mul_mul_same U
    simpa [diagonal, dotProduct, mulVec] using hdiag_psd.2 (Finsupp.single a (1 : ℝ))
  have htrPQ : (P * Q).trace = ∑ a : Fin d, (Uᵀ * Q * U) a a * ev a := by
    have h1 : (P * Q).trace = (diagonal ev * (Uᵀ * Q * U)).trace := by
      rw [hdecomp]
      calc (U * diagonal ev * Uᵀ * Q).trace
          = (Q * (U * diagonal ev) * Uᵀ).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (Uᵀ * Q * (U * diagonal ev)).trace := Matrix.trace_mul_cycle _ _ _
        _ = (diagonal ev * (Uᵀ * Q * U)).trace := by
              rw [← Matrix.mul_assoc (Uᵀ * Q), Matrix.trace_mul_comm]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.mul_apply, diagonal, mul_comm]
  rw [htrPQ, htrP, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hev_nn a)
  let e_a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
  let u_a : EuclideanSpace ℝ (Fin d) := U.toEuclideanLin e_a
  have hu_norm : ‖u_a‖ = 1 := by
    rw [norm_toEuclideanLin_orth hUtU]
    simp [e_a, PiLp.norm_single]
  have hQtaa : (Uᵀ * Q * U) a a = inner ℝ u_a (Q.toEuclideanLin u_a) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u_a, e_a, star_trivial, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct,
      transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hop_u : ‖Q.toEuclideanLin u_a‖ ≤ ‖Q.toEuclideanLin.toContinuousLinearMap‖ * ‖u_a‖ :=
    ContinuousLinearMap.le_opNorm (Q.toEuclideanLin.toContinuousLinearMap) u_a
  calc (Uᵀ * Q * U) a a = inner ℝ u_a (Q.toEuclideanLin u_a) := hQtaa
    _ ≤ ‖u_a‖ * ‖Q.toEuclideanLin u_a‖ := real_inner_le_norm _ _
    _ ≤ ‖u_a‖ * (‖Q.toEuclideanLin.toContinuousLinearMap‖ * ‖u_a‖) :=
        mul_le_mul_of_nonneg_left hop_u (norm_nonneg _)
    _ = ‖Q.toEuclideanLin.toContinuousLinearMap‖ := by rw [hu_norm]; ring

/-- Noncommutative telescoping difference of powers `X ^ k - Y ^ k`. -/
theorem pow_sub_pow_eq_sum {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    ∀ k : ℕ, X ^ k - Y ^ k = ∑ r ∈ Finset.range k, X ^ r * (X - Y) * Y ^ (k - 1 - r)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have ih := pow_sub_pow_eq_sum X Y k
      have hfactor : ∀ r ∈ Finset.range k,
          X ^ r * (X - Y) * Y ^ (k - r) = (X ^ r * (X - Y) * Y ^ (k - 1 - r)) * Y := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hsub : k - r = (k - 1 - r) + 1 := by omega
        rw [hsub, pow_succ]
        simp only [Matrix.mul_assoc]
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, ← ih]
      calc X ^ (k + 1) - Y ^ (k + 1)
          = (X ^ k - Y ^ k) * Y + X ^ k * (X - Y) := by
              rw [pow_succ, pow_succ]
              noncomm_ring
        _ = (X ^ k - Y ^ k) * Y + X ^ k * (X - Y) := rfl

/-- Weighted AM-GM for nonnegative powers `|x|^r |y|^{k-r} ≤ (r/k) x^k + ((k-r)/k) y^k`
when `k` is even. -/
private lemma abs_pow_mul_abs_pow_le_weighted_even {x y : ℝ} {k r : ℕ}
    (hk_even : Even k) (hk_pos : 0 < k) (hr : r ≤ k) :
    |x| ^ r * |y| ^ (k - r) ≤
      ((r : ℝ) / (k : ℝ)) * x ^ k + (((k - r : ℕ) : ℝ) / (k : ℝ)) * y ^ k := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  by_cases hr0 : r = 0
  · subst hr0
    simp [hk_even.pow_abs, div_self hk_ne]
  · by_cases hrk : r = k
    · subst hrk
      simp [hk_even.pow_abs, div_self hk_ne]
    · have ha : 0 < (r : ℝ) / (k : ℝ) := by positivity
      have hb : 0 < ((k - r : ℕ) : ℝ) / (k : ℝ) := by
        have : 0 < k - r := by omega
        positivity
      have hab : (r : ℝ) / (k : ℝ) + ((k - r : ℕ) : ℝ) / (k : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hr, div_self hk_ne]
      have hgm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
        (Even.pow_nonneg hk_even x) (Even.pow_nonneg hk_even y) hab
      have hx_pow : (x ^ k) ^ ((r : ℝ) / (k : ℝ)) = |x| ^ r := by
        rw [← hk_even.pow_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
          mul_div_cancel₀ _ hk_ne, Real.rpow_natCast]
      have hy_pow : (y ^ k) ^ (((k - r : ℕ) : ℝ) / (k : ℝ)) = |y| ^ (k - r) := by
        rw [← hk_even.pow_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y),
          mul_div_cancel₀ _ hk_ne, Real.rpow_natCast]
      rwa [hx_pow, hy_pow] at hgm

/-- Asymmetric trace-power inequality for symmetric matrices `X, Y, B` and `2 ≤ s`:
`Tr(X^r B Y^{2s-2-r} B) ≤ (r/(2s-2)) Tr(X^{2s-2} B^2) + ((2s-2-r)/(2s-2)) Tr(Y^{2s-2} B^2)`. -/
theorem trace_pow_mul_pow_mul_le {d : ℕ} {X Y B : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hB : B.IsHermitian)
    {s r : ℕ} (hs : 2 ≤ s) (hr : r ≤ 2 * s - 2) :
    (X ^ r * B * Y ^ (2 * s - 2 - r) * B).trace ≤
      ((r : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) * (X ^ (2 * s - 2) * B ^ 2).trace +
      (((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) * (Y ^ (2 * s - 2) * B ^ 2).trace := by
  obtain ⟨U, evX, hUtU, hUUt, hX_dec⟩ := exists_orth_diag_of_isHermitian hX
  obtain ⟨V, evY, hVtV, hVVt, hY_dec⟩ := exists_orth_diag_of_isHermitian hY
  have hstarU : star U * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUtU
  have hstarV : star V * V = 1 := by simpa [Matrix.star_eq_conjTranspose] using hVtV
  have hXr : X ^ r = U * diagonal (fun a ↦ evX a ^ r) * Uᵀ := by
    rw [hX_dec]
    have hp := conj_pow_of_star_mul_self U (diagonal evX) hstarU r
    simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
    exact hp
  have hYr : Y ^ (2 * s - 2 - r) = V * diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Vᵀ := by
    rw [hY_dec]
    have hp := conj_pow_of_star_mul_self V (diagonal evY) hstarV (2 * s - 2 - r)
    simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
    exact hp
  let W : Matrix (Fin d) (Fin d) ℝ := Uᵀ * B * V
  have hB_symm : Bᵀ = B := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB
  have hWt : Wᵀ = Vᵀ * B * U := by
    simp [W, transpose_mul, hB_symm, Matrix.mul_assoc]
  have hlhs_eq : (X ^ r * B * Y ^ (2 * s - 2 - r) * B).trace =
      ∑ a : Fin d, ∑ b : Fin d, evX a ^ r * evY b ^ (2 * s - 2 - r) * W a b ^ 2 := by
    have hcyc : (X ^ r * B * Y ^ (2 * s - 2 - r) * B).trace =
        (diagonal (fun a ↦ evX a ^ r) * W *
          diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Wᵀ).trace := by
      rw [hXr, hYr]
      calc (U * diagonal (fun a ↦ evX a ^ r) * Uᵀ * B *
            (V * diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Vᵀ) * B).trace
          = (U * (diagonal (fun a ↦ evX a ^ r) * Uᵀ * B *
              (V * diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Vᵀ) * B)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun a ↦ evX a ^ r) * Uᵀ * B *
              (V * diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Vᵀ) * B * U).trace := by
              rw [Matrix.trace_mul_comm U]
        _ = (diagonal (fun a ↦ evX a ^ r) * W *
              diagonal (fun b ↦ evY b ^ (2 * s - 2 - r)) * Wᵀ).trace := by
              rw [hWt]
              simp only [W, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hX2s : (X ^ (2 * s - 2) * B ^ 2).trace =
      ∑ a : Fin d, evX a ^ (2 * s - 2) * ∑ b : Fin d, W a b ^ 2 := by
    have hXpow : X ^ (2 * s - 2) = U * diagonal (fun a ↦ evX a ^ (2 * s - 2)) * Uᵀ := by
      rw [hX_dec]
      have hp := conj_pow_of_star_mul_self U (diagonal evX) hstarU (2 * s - 2)
      simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
      exact hp
    have hcyc : (X ^ (2 * s - 2) * B ^ 2).trace =
        (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * (W * Wᵀ)).trace := by
      rw [hXpow]
      calc (U * diagonal (fun a ↦ evX a ^ (2 * s - 2)) * Uᵀ * B ^ 2).trace
          = (U * (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * Uᵀ * B ^ 2)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * Uᵀ * B ^ 2 * U).trace := by
              rw [Matrix.trace_mul_comm U]
        _ = (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * (W * Wᵀ)).trace := by
              have hWWt : (Uᵀ * B * V) * (Vᵀ * B * U) = Uᵀ * B ^ 2 * U := by
                calc Uᵀ * B * V * (Vᵀ * B * U)
                    = Uᵀ * B * (V * Vᵀ) * B * U := by simp only [Matrix.mul_assoc]
                  _ = Uᵀ * B ^ 2 * U := by rw [hVVt]; simp [sq, Matrix.mul_assoc]
              rw [hWt]
              change (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * Uᵀ * B ^ 2 * U).trace =
                (diagonal (fun a ↦ evX a ^ (2 * s - 2)) * ((Uᵀ * B * V) * (Vᵀ * B * U))).trace
              rw [hWWt]
              simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  have hY2s : (Y ^ (2 * s - 2) * B ^ 2).trace =
      ∑ b : Fin d, evY b ^ (2 * s - 2) * ∑ a : Fin d, W a b ^ 2 := by
    have hYpow : Y ^ (2 * s - 2) = V * diagonal (fun b ↦ evY b ^ (2 * s - 2)) * Vᵀ := by
      rw [hY_dec]
      have hp := conj_pow_of_star_mul_self V (diagonal evY) hstarV (2 * s - 2)
      simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
      exact hp
    have hcyc : (Y ^ (2 * s - 2) * B ^ 2).trace =
        (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * (Wᵀ * W)).trace := by
      rw [hYpow]
      calc (V * diagonal (fun b ↦ evY b ^ (2 * s - 2)) * Vᵀ * B ^ 2).trace
          = (V * (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * Vᵀ * B ^ 2)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * Vᵀ * B ^ 2 * V).trace := by
              rw [Matrix.trace_mul_comm V]
        _ = (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * (Wᵀ * W)).trace := by
              have hWtW : (Vᵀ * B * U) * (Uᵀ * B * V) = Vᵀ * B ^ 2 * V := by
                calc Vᵀ * B * U * (Uᵀ * B * V)
                    = Vᵀ * B * (U * Uᵀ) * B * V := by simp only [Matrix.mul_assoc]
                  _ = Vᵀ * B ^ 2 * V := by rw [hUUt]; simp [sq, Matrix.mul_assoc]
              rw [hWt]
              change (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * Vᵀ * B ^ 2 * V).trace =
                (diagonal (fun b ↦ evY b ^ (2 * s - 2)) * ((Vᵀ * B * U) * (Uᵀ * B * V))).trace
              rw [hWtW]
              simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  have hk_even : Even (2 * s - 2) := ⟨s - 1, by omega⟩
  have hk_pos : 0 < 2 * s - 2 := by omega
  rw [hlhs_eq, hX2s, hY2s]
  have hswap1 :
      ((r : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) *
        ∑ a : Fin d, evX a ^ (2 * s - 2) * ∑ b : Fin d, W a b ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d,
        ((r : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) * evX a ^ (2 * s - 2) * W a b ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hswap2 :
      (((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) *
        ∑ b : Fin d, evY b ^ (2 * s - 2) * ∑ a : Fin d, W a b ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d,
        (((2 * s - 2 - r : ℕ) : ℝ) / ((2 * s - 2 : ℕ) : ℝ)) * evY b ^ (2 * s - 2) * W a b ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hswap1, hswap2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have h1 : evX a ^ r * evY b ^ (2 * s - 2 - r) ≤ |evX a| ^ r * |evY b| ^ (2 * s - 2 - r) := by
    calc evX a ^ r * evY b ^ (2 * s - 2 - r)
        ≤ |evX a ^ r * evY b ^ (2 * s - 2 - r)| := le_abs_self _
      _ = |evX a| ^ r * |evY b| ^ (2 * s - 2 - r) := by rw [abs_mul, abs_pow, abs_pow]
  have h2 := abs_pow_mul_abs_pow_le_weighted_even (x := evX a) (y := evY b) hk_even hk_pos hr
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg (W a b))
  convert h3 using 1
  ring

/-- Entrywise derivative of `x ↦ ((A + x • B) ^ k) i j` along a line of matrices. -/
private lemma hasDerivAt_add_smul_pow_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    ∀ (k : ℕ) (i j : Fin d), HasDerivAt (fun x : ℝ ↦ ((A + x • B) ^ k) i j)
      (∑ r ∈ Finset.range k, ((A + t • B) ^ r * B * (A + t • B) ^ (k - 1 - r)) i j) t
  | 0, i, j => by
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      exact hasDerivAt_const t _
  | k + 1, i, j => by
      have hterm : ∀ l : Fin d, HasDerivAt
          (fun x : ℝ ↦ ((A + x • B) ^ k) i l * (A + x • B) l j)
          ((∑ r ∈ Finset.range k, ((A + t • B) ^ r * B * (A + t • B) ^ (k - 1 - r)) i l) *
            (A + t • B) l j + ((A + t • B) ^ k) i l * B l j) t := fun l ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ A l j + x * B l j) (B l j) t := by
          simpa using ((hasDerivAt_id t).mul_const (B l j)).const_add (A l j)
        exact (hasDerivAt_add_smul_pow_apply A B t k i l).mul hlin
      have hsum := HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
      have hsum_fn : (∑ l : Fin d, fun x : ℝ ↦ ((A + x • B) ^ k) i l * (A + x • B) l j) =
          (fun x : ℝ ↦ ∑ l : Fin d, ((A + x • B) ^ k) i l * (A + x • B) l j) := by
        ext x; simp
      have heq_fn : (fun x : ℝ ↦ ((A + x • B) ^ (k + 1)) i j) =
          (fun x : ℝ ↦ ∑ l : Fin d, ((A + x • B) ^ k) i l * (A + x • B) l j) := by
        ext x; rw [pow_succ, Matrix.mul_apply]
      rw [heq_fn, ← hsum_fn]
      convert hsum using 1
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ rfl
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      have hsub : k - r = (k - 1 - r) + 1 := by omega
      rw [← Matrix.mul_apply, hsub, pow_succ]
      simp only [Matrix.mul_assoc]

/-- Convexity of `H ↦ Tr(H ^ (2 * s))` on symmetric matrices for `s ≥ 1`. -/
theorem convexOn_isHermitian_trace_pow_two_mul {d : ℕ} {s : ℕ} (hs : 1 ≤ s) :
    ConvexOn ℝ {H : Matrix (Fin d) (Fin d) ℝ | H.IsHermitian}
      (fun H ↦ (H ^ (2 * s)).trace) := by
  have hconv_set : Convex ℝ {H : Matrix (Fin d) (Fin d) ℝ | H.IsHermitian} := by
    intro H₁ hH₁ H₂ hH₂ a b _ _ _
    exact (hH₁.smul (star_trivial a)).add (hH₂.smul (star_trivial b))
  refine ⟨hconv_set, fun H₁ hH₁ H₂ hH₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • H₁ + b • H₂ = H₁ + b • (H₂ - H₁) := by
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul, smul_sub]
    abel
  have hH2_eq : H₂ = H₁ + (1 : ℝ) • (H₂ - H₁) := by simp
  have hH1_eq : H₁ = H₁ + (0 : ℝ) • (H₂ - H₁) := by simp
  let B : Matrix (Fin d) (Fin d) ℝ := H₂ - H₁
  have hB : B.IsHermitian := hH₂.sub hH₁
  let φ : ℝ → ℝ := fun t ↦ ((H₁ + t • B) ^ (2 * s)).trace
  let φ' : ℝ → ℝ := fun t ↦ (2 * s : ℝ) * ((H₁ + t • B) ^ (2 * s - 1) * B).trace
  let φ'' : ℝ → ℝ := fun t ↦ (2 * s : ℝ) *
    ∑ r ∈ Finset.range (2 * s - 1),
      ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 2 - r) * B).trace
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hd := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_add_smul_pow_apply H₁ B t (2 * s) i i
    have hsum_fn : (∑ i : Fin d, fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s)) i i) = φ := by
      ext x; simp [φ, Matrix.trace]
    rw [hsum_fn] at hd
    convert hd using 1
    have hterm : ∀ r ∈ Finset.range (2 * s),
        ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 1 - r)).trace =
          ((H₁ + t • B) ^ (2 * s - 1) * B).trace := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      calc ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 1 - r)).trace
          = ((H₁ + t • B) ^ (2 * s - 1 - r) * ((H₁ + t • B) ^ r * B)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((H₁ + t • B) ^ (2 * s - 1 - r) * (H₁ + t • B) ^ r * B).trace := by
              rw [Matrix.mul_assoc]
        _ = ((H₁ + t • B) ^ (2 * s - 1) * B).trace := by
              rw [← pow_add, show 2 * s - 1 - r + r = 2 * s - 1 by omega]
    calc φ' t = (2 * s : ℝ) * ((H₁ + t • B) ^ (2 * s - 1) * B).trace := rfl
      _ = ∑ r ∈ Finset.range (2 * s),
            ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 1 - r)).trace := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
      _ = ∑ i : Fin d, ∑ r ∈ Finset.range (2 * s),
            ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 1 - r)) i i := by
          simp only [Matrix.trace, diag_apply]
          rw [Finset.sum_comm]
  have hderiv2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hdiag_deriv : ∀ i : Fin d, HasDerivAt
        (fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1) * B) i i)
        (∑ r ∈ Finset.range (2 * s - 1),
          ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 2 - r) * B) i i) t := fun i ↦ by
      have hrow : ∀ l : Fin d, HasDerivAt
          (fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1)) i l * B l i)
          ((∑ r ∈ Finset.range (2 * s - 1),
            ((H₁ + t • B) ^ r * B * (H₁ + t • B) ^ (2 * s - 1 - 1 - r)) i l) * B l i) t := fun l ↦
        (hasDerivAt_add_smul_pow_apply H₁ B t (2 * s - 1) i l).mul_const (B l i)
      have hsum := HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hrow l
      have hsum_fn : (∑ l : Fin d, fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1)) i l * B l i) =
          (fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1) * B) i i) := by
        ext x; simp [Matrix.mul_apply]
      rw [hsum_fn] at hsum
      convert hsum using 1
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show 2 * s - 1 - 1 - r = 2 * s - 2 - r by omega]
    have hd := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hdiag_deriv i).const_mul (2 * s : ℝ)
    have hsum_fn : (∑ i : Fin d, fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1) * B) i i) =
        (fun x : ℝ ↦ ((H₁ + x • B) ^ (2 * s - 1) * B).trace) := by
      ext x; simp [Matrix.trace]
    rw [hsum_fn] at hd
    convert hd using 1
    dsimp [φ'']
    congr 1
    simp only [Matrix.trace, diag_apply]
    rw [Finset.sum_comm]
  have hφ''_nn : ∀ t : ℝ, 0 ≤ φ'' t := fun t ↦ by
    dsimp [φ'']
    refine mul_nonneg (by positivity) ?_
    set X : Matrix (Fin d) (Fin d) ℝ := H₁ + t • B
    have hX : X.IsHermitian := hH₁.add (hB.smul (star_trivial t))
    obtain ⟨U, ev, hUtU, _, hX_dec⟩ := exists_orth_diag_of_isHermitian hX
    have hstarU : star U * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUtU
    let W : Matrix (Fin d) (Fin d) ℝ := Uᵀ * B * U
    have hB_symm : Bᵀ = B := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB
    have hWt : Wᵀ = W := by simp [W, transpose_mul, hB_symm, Matrix.mul_assoc]
    have hterm_eq : ∀ r ∈ Finset.range (2 * s - 1),
        (X ^ r * B * X ^ (2 * s - 2 - r) * B).trace =
          ∑ i : Fin d, ∑ j : Fin d, ev i ^ r * ev j ^ (2 * s - 2 - r) * W i j ^ 2 := fun r _ ↦ by
      have hXr : X ^ r = U * diagonal (fun i ↦ ev i ^ r) * Uᵀ := by
        rw [hX_dec]
        have hp := conj_pow_of_star_mul_self U (diagonal ev) hstarU r
        simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
        exact hp
      have hXr2 : X ^ (2 * s - 2 - r) = U * diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Uᵀ := by
        rw [hX_dec]
        have hp := conj_pow_of_star_mul_self U (diagonal ev) hstarU (2 * s - 2 - r)
        simp only [Matrix.star_eq_conjTranspose, diagonal_pow] at hp
        exact hp
      have hcyc : (X ^ r * B * X ^ (2 * s - 2 - r) * B).trace =
          (diagonal (fun i ↦ ev i ^ r) * W *
            diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Wᵀ).trace := by
        rw [hXr, hXr2]
        calc (U * diagonal (fun i ↦ ev i ^ r) * Uᵀ * B *
              (U * diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Uᵀ) * B).trace
            = (U * (diagonal (fun i ↦ ev i ^ r) * Uᵀ * B *
                (U * diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Uᵀ) * B)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (diagonal (fun i ↦ ev i ^ r) * Uᵀ * B *
                (U * diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Uᵀ) * B * U).trace := by
                rw [Matrix.trace_mul_comm U]
          _ = (diagonal (fun i ↦ ev i ^ r) * W *
                diagonal (fun i ↦ ev i ^ (2 * s - 2 - r)) * Wᵀ).trace := by
                rw [hWt]
                simp only [W, Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [diag_apply, Matrix.mul_apply, diagonal_apply, transpose_apply, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hfactor : ∑ r ∈ Finset.range (2 * s - 1), ev i ^ r * ev j ^ (2 * s - 2 - r) * W i j ^ 2 =
        (∑ r ∈ Finset.range (2 * s - 1), ev i ^ r * ev j ^ (2 * s - 2 - r)) * W i j ^ 2 := by
      rw [Finset.sum_mul]
    rw [hfactor]
    refine mul_nonneg ?_ (sq_nonneg _)
    by_cases hij : ev i = ev j
    · rw [hij]
      have hsame : ∀ r ∈ Finset.range (2 * s - 1),
          ev j ^ r * ev j ^ (2 * s - 2 - r) = ev j ^ (2 * s - 2) := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [← pow_add, show r + (2 * s - 2 - r) = 2 * s - 2 by omega]
      rw [Finset.sum_congr rfl hsame, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Even.pow_nonneg ⟨s - 1, by omega⟩ _)
    · have hgeom : (ev i - ev j) *
          ∑ r ∈ Finset.range (2 * s - 1), ev i ^ r * ev j ^ (2 * s - 2 - r) =
            ev i ^ (2 * s - 1) - ev j ^ (2 * s - 1) := by
        have h := geom_sum₂_mul (ev i) (ev j) (2 * s - 1)
        have hsub_r : ∀ r ∈ Finset.range (2 * s - 1),
            ev i ^ r * ev j ^ (2 * s - 1 - 1 - r) =
              ev i ^ r * ev j ^ (2 * s - 2 - r) := fun r _ ↦ by
          rw [show 2 * s - 1 - 1 - r = 2 * s - 2 - r by omega]
        rw [Finset.sum_congr rfl hsub_r] at h
        simpa [mul_comm] using h
      have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hdiff_neg : ev i - ev j < 0 := sub_neg.mpr hlt
        have hpow_le : ev i ^ (2 * s - 1) ≤ ev j ^ (2 * s - 1) :=
          hodd.strictMono_pow.monotone hlt.le
        nlinarith
      · have hdiff_pos : 0 < ev i - ev j := sub_pos.mpr hgt
        have hpow_le : ev j ^ (2 * s - 1) ≤ ev i ^ (2 * s - 1) :=
          hodd.strictMono_pow.monotone hgt.le
        nlinarith
  have hconv_phi : ConvexOn ℝ Set.univ φ := by
    refine convexOn_of_deriv2_nonneg' convex_univ
      (fun t _ ↦ (hderiv1 t).differentiableAt.differentiableWithinAt) ?_ ?_
    · have hderiv1_eq : deriv φ = φ' := funext fun t ↦ (hderiv1 t).deriv
      rw [hderiv1_eq]
      exact fun t _ ↦ (hderiv2 t).differentiableAt.differentiableWithinAt
    · intro t _
      have hderiv1_eq : deriv φ = φ' := funext fun t ↦ (hderiv1 t).deriv
      have hderiv2_eq : deriv^[2] φ = φ'' := by
        change deriv (deriv φ) = φ''
        rw [hderiv1_eq]
        exact funext fun t ↦ (hderiv2 t).deriv
      rw [hderiv2_eq]
      exact hφ''_nn t
  have hstep := hconv_phi.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  dsimp [φ, B] at hstep
  simpa [smul_eq_mul, ← hH1_eq, ← hH2_eq, ← hcomb] using hstep

/-- Inner product identity `⟪y, Bᵀ x⟫ = ⟪B y, x⟫` in Euclidean space. -/
private lemma inner_transpose_toEuclideanLin {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ y (Bᵀ.toEuclideanLin x) = inner ℝ (B.toEuclideanLin y) x := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean operator norm is invariant under transposition: `‖Bᵀ‖₂ = ‖B‖₂`. -/
theorem opNorm_transpose_eq {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    ‖Bᵀ.toEuclideanLin.toContinuousLinearMap‖ =
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  have hle_symm : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
    intro p q M
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases hx : Mᵀ.toEuclideanLin x = 0
    · simp only [LinearMap.coe_toContinuousLinearMap', hx, norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · set y : EuclideanSpace ℝ (Fin q) := Mᵀ.toEuclideanLin x
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hx
      have hinner : inner ℝ x (M.toEuclideanLin y) = ‖y‖ ^ 2 := by
        rw [real_inner_comm, ← inner_transpose_toEuclideanLin, real_inner_self_eq_norm_sq]
      have hle : ‖y‖ ^ 2 ≤ ‖x‖ * (‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) := by
        calc ‖y‖ ^ 2 = inner ℝ x (M.toEuclideanLin y) := hinner.symm
          _ ≤ ‖x‖ * ‖M.toEuclideanLin y‖ := real_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.le_opNorm (M.toEuclideanLin.toContinuousLinearMap) y)
                (norm_nonneg _)
      change ‖y‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖
      nlinarith
  have h1 := hle_symm B
  have h2 := hle_symm Bᵀ
  rw [Matrix.transpose_transpose] at h2
  exact le_antisymm h1 h2

/-- `‖B‖₂^2 ≤ ‖B * Bᵀ‖₂` for any real matrix `B`. -/
theorem opNorm_sq_le_opNorm_mul_transpose {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
  have hbound : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
    by_cases hy : B.toEuclideanLin y = 0
    · simp only [LinearMap.coe_toContinuousLinearMap', hy, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · set x : EuclideanSpace ℝ (Fin d) := B.toEuclideanLin y
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hy
      have hinner_eq : inner ℝ y (Bᵀ.toEuclideanLin x) = ‖x‖ ^ 2 := by
        rw [inner_transpose_toEuclideanLin, real_inner_self_eq_norm_sq]
      have hinner_x : inner ℝ x ((B * Bᵀ).toEuclideanLin x) = ‖Bᵀ.toEuclideanLin x‖ ^ 2 := by
        have hcomp : (B * Bᵀ).toEuclideanLin x = B.toEuclideanLin (Bᵀ.toEuclideanLin x) := by
          ext i; simp [Matrix.toLpLin_apply, mulVec_mulVec]
        calc inner ℝ x ((B * Bᵀ).toEuclideanLin x)
            = inner ℝ x (B.toEuclideanLin (Bᵀ.toEuclideanLin x)) := by rw [hcomp]
          _ = inner ℝ (B.toEuclideanLin (Bᵀ.toEuclideanLin x)) x := real_inner_comm _ _
          _ = inner ℝ (Bᵀ.toEuclideanLin x) (Bᵀ.toEuclideanLin x) :=
              (inner_transpose_toEuclideanLin B _ _).symm
          _ = ‖Bᵀ.toEuclideanLin x‖ ^ 2 := real_inner_self_eq_norm_sq _
      have h4 : ‖x‖ ^ 4 ≤
          ‖y‖ ^ 2 * (‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2) := by
        have hcs := abs_real_inner_le_norm y (Bᵀ.toEuclideanLin x)
        have hcs_sq : (inner ℝ y (Bᵀ.toEuclideanLin x)) ^ 2 ≤
            ‖y‖ ^ 2 * ‖Bᵀ.toEuclideanLin x‖ ^ 2 := by
          have h2 := sq_le_sq.mpr (hcs.trans_eq
            (abs_of_nonneg (mul_nonneg (norm_nonneg y) (norm_nonneg (Bᵀ.toEuclideanLin x)))).symm)
          simpa [mul_pow] using h2
        calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
          _ = (inner ℝ y (Bᵀ.toEuclideanLin x)) ^ 2 := by rw [hinner_eq]
          _ ≤ ‖y‖ ^ 2 * ‖Bᵀ.toEuclideanLin x‖ ^ 2 := hcs_sq
          _ = ‖y‖ ^ 2 * inner ℝ x ((B * Bᵀ).toEuclideanLin x) := by rw [hinner_x]
          _ ≤ ‖y‖ ^ 2 * (‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hop_x := ContinuousLinearMap.le_opNorm
                ((B * Bᵀ).toEuclideanLin.toContinuousLinearMap) x
              calc inner ℝ x ((B * Bᵀ).toEuclideanLin x)
                  ≤ ‖x‖ * ‖(B * Bᵀ).toEuclideanLin x‖ := real_inner_le_norm _ _
                _ ≤ ‖x‖ * (‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
                    mul_le_mul_of_nonneg_left hop_x (norm_nonneg _)
                _ = ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring
      have h2 : ‖x‖ ^ 2 ≤ ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by
        have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
        nlinarith
      change ‖x‖ ≤ Real.sqrt ‖(B * Bᵀ).toEuclideanLin.toContinuousLinearMap‖ * ‖y‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact h2
  rw [sq]
  exact (mul_self_le_mul_self (norm_nonneg _) hbound).trans_eq (Real.mul_self_sqrt (norm_nonneg _))

/-- `‖A * Aᵀ‖₂ ≤ ‖A‖₂^2` for any real matrix `A`. -/
theorem opNorm_mul_transpose_le_opNorm_sq {d N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) :
    ‖(A * Aᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
  have hAAT_psd : (A * Aᵀ).PosSemidef := posSemidef_self_mul_conjTranspose A
  obtain ⟨U, ev, hUtU, hUUt, hdecomp⟩ := exists_orth_diag_of_isHermitian hAAT_psd.1
  have hev_le : ∀ a : Fin d, |ev a| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := fun a ↦ by
    let e_a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single a (1 : ℝ))
    obtain ⟨u_a, hu_def⟩ : ∃ u_a, u_a = U.toEuclideanLin e_a := ⟨_, rfl⟩
    have hu_norm : ‖u_a‖ = 1 := by
      rw [hu_def, norm_toEuclideanLin_orth hUtU]; simp [e_a, PiLp.norm_single]
    have hAATu : (A * Aᵀ).toEuclideanLin u_a = ev a • u_a := by
      rw [hu_def, hdecomp]
      ext i
      simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
      rw [mulVec_mulVec e_a.ofLp (U * diagonal ev * Uᵀ) U, Matrix.mul_assoc (U * diagonal ev),
        hUtU, Matrix.mul_one]
      simp only [e_a, mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hinner : inner ℝ u_a ((A * Aᵀ).toEuclideanLin u_a) = ‖Aᵀ.toEuclideanLin u_a‖ ^ 2 := by
      have hcomp : (A * Aᵀ).toEuclideanLin u_a = A.toEuclideanLin (Aᵀ.toEuclideanLin u_a) := by
        ext i; simp [Matrix.toLpLin_apply, mulVec_mulVec]
      calc inner ℝ u_a ((A * Aᵀ).toEuclideanLin u_a)
          = inner ℝ u_a (A.toEuclideanLin (Aᵀ.toEuclideanLin u_a)) := by rw [hcomp]
        _ = inner ℝ (A.toEuclideanLin (Aᵀ.toEuclideanLin u_a)) u_a := real_inner_comm _ _
        _ = inner ℝ (Aᵀ.toEuclideanLin u_a) (Aᵀ.toEuclideanLin u_a) :=
            (inner_transpose_toEuclideanLin A _ _).symm
        _ = ‖Aᵀ.toEuclideanLin u_a‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hev_eq : ev a = ‖Aᵀ.toEuclideanLin u_a‖ ^ 2 := by
      rw [← hinner, hAATu, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [hev_eq, abs_of_nonneg (sq_nonneg _), ← opNorm_transpose_eq A]
    have hop_u := ContinuousLinearMap.le_opNorm (Aᵀ.toEuclideanLin.toContinuousLinearMap) u_a
    calc ‖Aᵀ.toEuclideanLin u_a‖ ^ 2
        ≤ (‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖u_a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop_u 2
      _ = ‖Aᵀ.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by rw [hu_norm, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun x ↦ ?_
  have hmul : (A * Aᵀ).toEuclideanLin.toContinuousLinearMap x =
      U.toEuclideanLin ((diagonal ev).toEuclideanLin (Uᵀ.toEuclideanLin x)) := by
    rw [hdecomp]
    ext i
    simp [Matrix.toLpLin_apply, mulVec_mulVec]
  rw [hmul, norm_toEuclideanLin_orth hUtU]
  have hUUt' : Uᵀ.transpose * Uᵀ = 1 := by simpa [Matrix.transpose_transpose] using hUUt
  have hnorm_y : ‖Uᵀ.toEuclideanLin x‖ = ‖x‖ := norm_toEuclideanLin_orth hUUt' x
  set y : EuclideanSpace ℝ (Fin d) := Uᵀ.toEuclideanLin x
  have hsq : ‖(diagonal ev).toEuclideanLin y‖ ^ 2 ≤
      (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ 2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, mulVec_diagonal]
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ev a ^ 2 = |ev a| ^ 2 := (sq_abs _).symm
      _ ≤ (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hev_le a) 2
  rw [← hnorm_y, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _)), mul_pow]
  exact hsq

/-- Non-vacuity witness for `opNorm_pow_two_mul_le_trace_of_isHermitian` on `I₁ ∈ ℝ^{1 × 1}`
with `s = 1`. -/
theorem hermitianTracePowers_fin_one_witness :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ ^ (2 * 1) ≤
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ^ (2 * 1)).trace :=
  opNorm_pow_two_mul_le_trace_of_isHermitian isHermitian_one le_rfl

end Matrix
