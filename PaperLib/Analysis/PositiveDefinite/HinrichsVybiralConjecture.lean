module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The Hinrichs–Vybíral Conjecture, Vybíral's Schur Product Lemma, and Bochner Squares

This module formalizes Vybíral's variant of Schur's product theorem for Hermitian positive
semidefinite matrices (Vybíral, *Adv. Math.* 368, 2020), the Fourier-analytic equivalence between
positive semidefiniteness and real nonnegative Fourier transform for continuous integrable
functions on finite-dimensional real inner-product spaces, Conjecture 2 of Hinrichs and Vybíral
(*J. Complexity* 27, 2011), and Vybíral's affirmative proof of the conjecture for squares of
real-valued positive-definite functions.

## Main declarations

* `Matrix.PosSemidef.hadamard_conj_sub_div_rank`: for a nonzero positive-semidefinite matrix
  `M : Matrix ι ι 𝕜` (`[RCLike 𝕜]`),
  `M ⊙ M.map star - (M.rank : 𝕜)⁻¹ • Matrix.of fun i j ↦ M i i * star (M j j)` is positive
  semidefinite.
* `Matrix.PosSemidef.hadamard_conj_sub_diag_mul_conj`,
  `Matrix.PosSemidef.hadamard_self_sub_diag_mul`: rank-independent dimension bounds over nonempty
  finite index sets `ι` (in particular `Fin n` with `1 ≤ n`), and the specialization to real
  symmetric positive-semidefinite matrices.
* `Matrix.vybiralSchur_finTwo_witness`: concrete `2 × 2` strict positive-definiteness and
  rank-`1` saturation witnesses.
* `PositiveDefinite.integrable_fourier_of_im_eq_zero_of_re_nonneg`,
  `PositiveDefinite.posSemidef_of_fourier_nonneg`, `PositiveDefinite.posSemidef_iff_fourier_nonneg`,
  `PositiveDefinite.posSemidef_real_iff_fourier_nonneg`: Bochner–Fourier characterization showing
  that a continuous integrable function has a real nonnegative Fourier transform if and only if its
  subtraction kernel `(a, b) ↦ f (a - b)` is positive semidefinite.
* `PositiveDefinite.hinrichsVybiralConjecture`,
  `PositiveDefinite.hinrichsVybiralConjecture_def`,
  `PositiveDefinite.hinrichsVybiralConjecture_iff`,
  `PositiveDefinite.hinrichsVybiralConjecture_iff_posSemidef`: statement and definitional/Bochner
  equivalences for Hinrichs–Vybíral Conjecture 2 on `EuclideanSpace ℝ (Fin d)`.
* `PositiveDefinite.hinrichsVybiral_sq_posSemidef`,
  `PositiveDefinite.hinrichsVybiral_sq_posSemidef_of_fourier_nonneg`,
  `PositiveDefinite.hinrichsVybiral_sq_admissible`: affirmative resolution of the Hinrichs–Vybíral
  matrix inequality for `f x = (g x) ^ 2` when `g` is positive semidefinite (or continuous and
  integrable with real nonnegative Fourier transform).
* `PositiveDefinite.gaussian_hinrichsVybiral_witness`: non-vacuity witness on Gaussians
  `x ↦ Real.exp (-(c * ‖x‖ ^ 2))` (`0 < c`) and `x ↦ Real.exp (-‖x‖ ^ 2)`.
-/

public section

noncomputable section

/-! ### 1. Vybíral's Schur Product Lemma -/

namespace Matrix

section VybiralSchur

open scoped ComplexOrder Matrix

private lemma posSemidef_real_iff_complex {α : Type*} (K : α → α → ℝ) :
    Matrix.PosSemidef K ↔ Matrix.PosSemidef (fun a b : α ↦ (K a b : ℂ)) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}, TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  constructor
  · rintro ⟨hHerm, hquad⟩
    simp only [star_trivial] at hHerm
    refine ⟨fun a b ↦ ?_, fun {ι} _ v z ↦ ?_⟩
    · simp only [RCLike.star_def, Complex.conj_ofReal, hHerm a b]
    · let u : ι → ℝ := fun i ↦ (z i).re
      let w : ι → ℝ := fun i ↦ (z i).im
      have hu := hquad v u
      have hw := hquad v w
      have hre : (∑ i, ∑ j, star (z i) * (K (v i) (v j) : ℂ) * z j).re =
          (∑ i, ∑ j, star (u i) * K (v i) (v j) * u j) +
            (∑ i, ∑ j, star (w i) * K (v i) (v j) * w j) := by
        simp only [Complex.re_sum, star_trivial, u, w]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          RCLike.star_def, Complex.conj_re, Complex.conj_im]
        ring
      have him : (∑ i, ∑ j, star (z i) * (K (v i) (v j) : ℂ) * z j).im = 0 := by
        have hconj :
            (starRingEnd ℂ) (∑ i, ∑ j, star (z i) * (K (v i) (v j) : ℂ) * z j) =
              ∑ i, ∑ j, star (z i) * (K (v i) (v j) : ℂ) * z j := by
          rw [map_sum]
          simp_rw [map_sum, map_mul, Complex.conj_ofReal, RCLike.star_def, Complex.conj_conj]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hHerm (v j) (v i)]
          ring
        have h := congrArg Complex.im hconj
        rw [Complex.conj_im] at h
        linarith
      rw [Complex.nonneg_iff]
      exact ⟨by rw [hre]; exact add_nonneg hu hw, him.symm⟩
  · rintro ⟨hHerm, hquad⟩
    refine ⟨fun a b ↦ ?_, fun {ι} _ v x ↦ ?_⟩
    · have h := hHerm a b
      simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_inj] at h
      simpa only [star_trivial] using h
    · have hc := hquad v (fun i ↦ (x i : ℂ))
      have hre := (Complex.nonneg_iff.mp hc).1
      simpa [Complex.re_sum] using hre

private lemma posSemidef_diag_outer {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] (M : Matrix ι ι 𝕜) :
    (Matrix.of fun i j ↦ M i i * star (M j j)).PosSemidef := by
  have heq : (Matrix.of fun i j ↦ M i i * star (M j j)) =
      Matrix.vecMulVec M.diag (star M.diag) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star M.diag

/-- **Vybíral's Schur product lemma (rank form)**: for any positive-semidefinite matrix
`M : Matrix ι ι 𝕜` (`[RCLike 𝕜]`) with `1 ≤ M.rank`, the matrix
`M ⊙ M.map star - (M.rank : 𝕜)⁻¹ • Matrix.of fun i j ↦ M i i * star (M j j)` is positive
semidefinite. -/
theorem PosSemidef.hadamard_conj_sub_div_rank {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) (hr : 1 ≤ M.rank) :
    (M ⊙ M.map star -
      (M.rank : 𝕜)⁻¹ • Matrix.of fun i j ↦ M i i * star (M j j)).PosSemidef := by
  classical
  have hHerm : M.IsHermitian := hM.isHermitian
  let U : Matrix ι ι 𝕜 := hHerm.eigenvectorUnitary
  let ev : ι → ℝ := hHerm.eigenvalues
  let S : Finset ι := Finset.univ.filter fun k ↦ ev k ≠ 0
  have hS_card : S.card = M.rank := by
    rw [hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hS_pos : (0 : ℝ) < S.card := by
    rw [hS_card]
    exact Nat.cast_pos.mpr hr
  let a : ι → ι → 𝕜 := fun i k ↦ U i k * (Real.sqrt (ev k) : 𝕜)
  have hM_eq : ∀ i j : ι, M i j = ∑ k ∈ S, a i k * star (a j k) := by
    intro i j
    let Ddiag : Matrix ι ι 𝕜 := diagonal (RCLike.ofReal ∘ ev)
    have hspec : M = (U * Ddiag) * star U := by
      simpa only [Ddiag, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
    conv_lhs => rw [hspec]
    rw [Matrix.mul_apply]
    have hmul : ∀ k : ι,
        (U * Ddiag) i k * (star U) k j =
          if ev k ≠ 0 then a i k * star (a j k) else 0 := by
      intro k
      rw [Matrix.mul_diagonal, Function.comp_apply, Matrix.star_apply]
      change U i k * (ev k : 𝕜) * star (U j k) = _
      split_ifs with hk
      · have hsqrt : (Real.sqrt (ev k) : 𝕜) * (Real.sqrt (ev k) : 𝕜) = (ev k : 𝕜) := by
          rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg k)]
        simp only [a, star_mul, RCLike.star_def, RCLike.conj_ofReal]
        rw [← hsqrt]
        ring
      · push Not at hk
        simp [hk]
    simp_rw [hmul, ← Finset.sum_filter]
    rfl
  let C : Matrix ι ι 𝕜 := Matrix.of fun i j ↦ M i i * star (M j j)
  let D : Matrix ι ι 𝕜 := M ⊙ M.map star - (M.rank : 𝕜)⁻¹ • C
  have hD_herm : D.IsHermitian := by
    ext i j
    simp only [RCLike.star_def, smul_of, conjTranspose_apply, Matrix.sub_apply, hadamard_apply,
      map_apply, of_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul',
      RingHomCompTriple.comp_apply, RingHom.id_apply, star_inv₀, star_natCast, D, C]
    have h1 : (starRingEnd 𝕜) (M j i) = M i j := hHerm.apply i j
    have h2 : (starRingEnd 𝕜) (M i j) = M j i := hHerm.apply j i
    rw [h1, h2]
    ring
  refine PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun z ↦ ?_
  let w : ι → ι → 𝕜 := fun k l ↦ ∑ i : ι, star (z i) * a i k * star (a i l)
  let u : 𝕜 := ∑ i : ι, star (z i) * M i i
  have hquad_hadamard :
      star z ⬝ᵥ ((M ⊙ M.map star) *ᵥ z) =
        ∑ k ∈ S, ∑ l ∈ S, ((‖w k l‖ ^ 2 : ℝ) : 𝕜) := by
    have hterm : ∀ k l : ι,
        ((‖w k l‖ ^ 2 : ℝ) : 𝕜) =
          ∑ i : ι, ∑ j : ι,
            star (z i) * ((a i k * star (a j k)) * (star (a i l) * a j l)) * z j := by
      intro k l
      have hnorm : ((‖w k l‖ ^ 2 : ℝ) : 𝕜) = w k l * star (w k l) := by
        rw [RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.star_def]
      rw [hnorm]
      simp only [w, star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    symm
    calc
      ∑ k ∈ S, ∑ l ∈ S, ((‖w k l‖ ^ 2 : ℝ) : 𝕜)
        = ∑ k ∈ S, ∑ l ∈ S, ∑ i : ι, ∑ j : ι,
            star (z i) * ((a i k * star (a j k)) * (star (a i l) * a j l)) * z j := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm k l
      _ = ∑ k ∈ S, ∑ i : ι, ∑ j : ι, ∑ l ∈ S,
            star (z i) * ((a i k * star (a j k)) * (star (a i l) * a j l)) * z j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∑ k ∈ S, ∑ l ∈ S,
            star (z i) * ((a i k * star (a j k)) * (star (a i l) * a j l)) * z j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι,
            star (z i) * ((∑ k ∈ S, a i k * star (a j k)) *
              (∑ l ∈ S, star (a i l) * a j l)) * z j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : ι, ∑ j : ι, star (z i) * (M i j * star (M i j)) * z j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ∑ k ∈ S, a i k * star (a j k) = M i j := (hM_eq i j).symm
          have h2 : ∑ l ∈ S, star (a i l) * a j l = star (M i j) := by
            rw [hM_eq i j, star_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [star_mul (a i l), star_star, mul_comm]
          rw [h1, h2]
      _ = star z ⬝ᵥ ((M ⊙ M.map star) *ᵥ z) := by
          simp only [dotProduct, Matrix.mulVec, hadamard_apply, map_apply, Pi.star_apply,
            Finset.mul_sum, mul_assoc]
  have hquad_C : star z ⬝ᵥ (C *ᵥ z) = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
    have hnorm : ((‖u‖ ^ 2 : ℝ) : 𝕜) = u * star u := by
      rw [RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.star_def]
    rw [hnorm]
    simp only [u, C, dotProduct, Matrix.mulVec, of_apply, Pi.star_apply, star_sum, star_mul,
      star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hu_eq : u = ∑ k ∈ S, w k k := by
    simp only [u, w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM_eq i i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcs : (M.rank : ℝ)⁻¹ * ‖u‖ ^ 2 ≤ ∑ k ∈ S, ∑ l ∈ S, ‖w k l‖ ^ 2 := by
    have hu_norm_sq : ‖u‖ ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖w k k‖ ^ 2 := by
      have h1 : ‖u‖ ≤ ∑ k ∈ S, (1 : ℝ) * ‖w k k‖ := by
        rw [hu_eq]
        simpa only [one_mul] using norm_sum_le S fun k ↦ w k k
      calc
        ‖u‖ ^ 2 ≤ (∑ k ∈ S, (1 : ℝ) * ‖w k k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ _k ∈ S, (1 : ℝ) ^ 2) * ∑ k ∈ S, ‖w k k‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq S _ _
        _ = (S.card : ℝ) * ∑ k ∈ S, ‖w k k‖ ^ 2 := by simp
    have hdiv : (M.rank : ℝ)⁻¹ * ‖u‖ ^ 2 ≤ ∑ k ∈ S, ‖w k k‖ ^ 2 := by
      rw [← hS_card]
      calc
        (S.card : ℝ)⁻¹ * ‖u‖ ^ 2
          ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ∑ k ∈ S, ‖w k k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_norm_sq (inv_nonneg.mpr hS_pos.le)
        _ = ∑ k ∈ S, ‖w k k‖ ^ 2 := by
            rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
    exact hdiv.trans (Finset.sum_le_sum fun k hk ↦
      Finset.single_le_sum (f := fun l ↦ ‖w k l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hk)
  have hD_quad :
      star z ⬝ᵥ (D *ᵥ z) =
        (((∑ k ∈ S, ∑ l ∈ S, ‖w k l‖ ^ 2) - (M.rank : ℝ)⁻¹ * ‖u‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [D, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad_hadamard, hquad_C]
    push_cast
    rfl
  rw [hD_quad]
  exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hcs)

/-- **Vybíral's Schur product lemma (dimension form)**: for any positive-semidefinite matrix
`M : Matrix ι ι 𝕜` (`[RCLike 𝕜]`) over a nonempty finite index type `ι`,
`M ⊙ M.map star - (Fintype.card ι : 𝕜)⁻¹ • Matrix.of fun i j ↦ M i i * star (M j j)` is positive
semidefinite. -/
theorem PosSemidef.hadamard_conj_sub_diag_mul_conj {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) :
    (M ⊙ M.map star -
      (Fintype.card ι : 𝕜)⁻¹ • Matrix.of fun i j ↦ M i i * star (M j j)).PosSemidef := by
  classical
  have hHerm := hM.isHermitian
  let r' : ℕ := max 1 M.rank
  have hr'_pos : 0 < r' := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M.rank)
  have hrank_le : M.rank ≤ Fintype.card ι := by
    rw [hHerm.rank_eq_card_non_zero_eigs]
    exact Fintype.card_subtype_le _
  have hle : r' ≤ Fintype.card ι := max_le Fintype.card_pos hrank_le
  let C : Matrix ι ι 𝕜 := Matrix.of fun i j ↦ M i i * star (M j j)
  have hbase : (M ⊙ M.map star - (r' : 𝕜)⁻¹ • C).PosSemidef := by
    by_cases hr : 1 ≤ M.rank
    · rw [show r' = M.rank from max_eq_right hr]
      exact hM.hadamard_conj_sub_div_rank hr
    · have hev0 : hHerm.eigenvalues = 0 := by
        ext k
        by_contra hk
        have hpos : 1 ≤ M.rank := by
          rw [hHerm.rank_eq_card_non_zero_eigs]
          exact Fintype.card_pos_iff.mpr ⟨⟨k, hk⟩⟩
        exact hr hpos
      have hM0 : M = 0 := hHerm.eigenvalues_eq_zero_iff.mp hev0
      have hzero : M ⊙ M.map star - (r' : 𝕜)⁻¹ • C = 0 := by
        ext i j
        simp [C, hM0]
      rw [hzero]
      exact PosSemidef.zero
  let δ : ℝ := (r' : ℝ)⁻¹ - (Fintype.card ι : ℝ)⁻¹
  have hδ : 0 ≤ δ := sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr hr'_pos) (Nat.cast_le.mpr hle))
  have hsplit :
      M ⊙ M.map star - (Fintype.card ι : 𝕜)⁻¹ • C =
        (M ⊙ M.map star - (r' : 𝕜)⁻¹ • C) + δ • C := by
    ext i j
    simp [C, δ, RCLike.real_smul_eq_coe_mul]
    ring
  rw [show (Matrix.of fun i j ↦ M i i * star (M j j)) = C from rfl, hsplit]
  exact hbase.add ((posSemidef_diag_outer M).smul hδ)

/-- Real symmetric specialization of Vybíral's Schur product lemma: for any real
positive-semidefinite matrix `M : Matrix ι ι ℝ` over a nonempty finite index type `ι`,
`M ⊙ M - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun i j ↦ M i i * M j j` is positive
semidefinite. -/
theorem PosSemidef.hadamard_self_sub_diag_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (M ⊙ M - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun i j ↦ M i i * M j j).PosSemidef := by
  have hMC : (Matrix.of fun i j : ι ↦ (M i j : ℂ)).PosSemidef :=
    (posSemidef_real_iff_complex M).mp hM
  have hD := hMC.hadamard_conj_sub_diag_mul_conj
  have heq :
      (fun a b : ι ↦
        ((M ⊙ M - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun i j ↦ M i i * M j j) a b : ℂ)) =
      (Matrix.of fun i j : ι ↦ (M i j : ℂ)) ⊙ (Matrix.of fun i j : ι ↦ (M i j : ℂ)).map star -
        (Fintype.card ι : ℂ)⁻¹ • Matrix.of fun i j ↦ (M i i : ℂ) * star (M j j : ℂ) := by
    ext i j
    simp [Complex.conj_ofReal]
  exact (posSemidef_real_iff_complex _).mpr (heq ▸ hD)

/-- Non-vacuity and sharpness witnesses for Vybíral's Schur product lemma on `Fin 2`:
(i) `M₀ = [[2, 1], [1, 2]]` satisfies that `M₀ ⊙ M₀.map star - 2⁻¹ • diag(M₀) diag(M₀)^*`
is strictly positive definite;
(ii) the rank-`1` complex Hermitian matrix `N₀ = [[1, i], [-i, 1]]` saturates the rank bound
`N₀ ⊙ N₀.map star - (N₀.rank)⁻¹ • diag(N₀) diag(N₀)^* = 0` while the dimension-`2` bound leaves a
positive-semidefinite rank-`1` remainder. -/
theorem vybiralSchur_finTwo_witness :
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let N₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ![1, -Complex.I] (star ![1, -Complex.I])
    M₀.PosDef ∧
      (M₀ ⊙ M₀.map star - (2 : ℂ)⁻¹ • Matrix.of fun i j ↦ M₀ i i * star (M₀ j j)).PosDef ∧
      N₀.PosSemidef ∧
      N₀.rank = 1 ∧
      (N₀ ⊙ N₀.map star - (N₀.rank : ℂ)⁻¹ • Matrix.of fun i j ↦ N₀ i i * star (N₀ j j)) = 0 := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let N₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ![1, -Complex.I] (star ![1, -Complex.I])
  have hM₀_herm : M₀.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [M₀, hij, eq_comm]
  have hM₀_pd : M₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hM₀_herm fun x hx ↦ ?_
    have hval : star x ⬝ᵥ (M₀ *ᵥ x) =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [M₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        ring
      · rw [Complex.ofReal_im]
        simp [M₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
    rw [hval]
    refine Complex.zero_lt_real.mpr ?_
    have hpos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      have h1 : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      apply hx
      ext i
      fin_cases i
      · exact norm_eq_zero.mp h0
      · exact norm_eq_zero.mp h1
    linarith [sq_nonneg ‖x 0 + x 1‖]
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    M₀ ⊙ M₀.map star - (2 : ℂ)⁻¹ • Matrix.of fun i j ↦ M₀ i i * star (M₀ j j)
  have hD₀_herm : D₀.IsHermitian :=
    (hM₀_pd.posSemidef.hadamard_conj_sub_diag_mul_conj).isHermitian
  have hD₀_pd : D₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hD₀_herm fun x hx ↦ ?_
    have hval : star x ⬝ᵥ (D₀ *ᵥ x) =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [D₀, M₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        ring
      · rw [Complex.ofReal_im]
        simp [D₀, M₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
    rw [hval]
    refine Complex.zero_lt_real.mpr ?_
    have hpos : 0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ‖x 0‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      have h1 : ‖x 1‖ = 0 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      apply hx
      ext i
      fin_cases i
      · exact norm_eq_zero.mp h0
      · exact norm_eq_zero.mp h1
    linarith [sq_nonneg ‖x 0 - x 1‖]
  have hN₀_psd : N₀.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hN₀_rank : N₀.rank = 1 := by
    have hle : N₀.rank ≤ 1 :=
      Matrix.rank_vecMulVec_le (![1, -Complex.I] : Fin 2 → ℂ) (star ![1, -Complex.I])
    have hge : 1 ≤ N₀.rank := by
      have hne : N₀ ≠ 0 := by
        intro h0
        have h00 := congrFun (congrFun h0 0) 0
        simp [N₀] at h00
      have hev : hN₀_psd.isHermitian.eigenvalues ≠ 0 := by
        rwa [ne_eq, hN₀_psd.isHermitian.eigenvalues_eq_zero_iff]
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hev
      rw [hN₀_psd.isHermitian.rank_eq_card_non_zero_eigs]
      exact Fintype.card_pos_iff.mpr ⟨⟨k₀, hk₀⟩⟩
    exact le_antisymm hle hge
  have hN₀_sat :
      (N₀ ⊙ N₀.map star - (N₀.rank : ℂ)⁻¹ • Matrix.of fun i j ↦ N₀ i i * star (N₀ j j)) = 0 := by
    rw [hN₀_rank]
    ext i j
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, N₀, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨hM₀_pd, hD₀_pd, hN₀_psd, hN₀_rank, hN₀_sat⟩

end VybiralSchur

end Matrix

/-! ### 2. Bochner–Fourier Equivalence and Hinrichs–Vybíral Conjecture 2 -/

namespace PositiveDefinite

open Complex Filter MeasureTheory
open scoped ComplexOrder FourierTransform Matrix Topology

section FourierEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private lemma fourier_gaussian_inv_eq (c : ℝ) (hc : 0 < c) (w : V) :
    𝓕 (fun v : V ↦ Complex.exp (-((c⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ))) w =
      (Real.pi * c : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) *
        Complex.exp (-Real.pi ^ 2 * c * ‖0 - w‖ ^ 2) := by
  have hb_re : 0 < ((c : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_inv]
    simpa using inv_pos.mpr hc
  have hfg := fourier_gaussian_innerProductSpace (V := V) (b := (c : ℂ)⁻¹) hb_re w
  have heq : (fun v : V ↦ Complex.exp (-((c⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ))) =
      fun v : V ↦ Complex.exp (-(c : ℂ)⁻¹ * (‖v‖ : ℂ) ^ 2) := by
    ext v
    push_cast
    ring_nf
  rw [heq, hfg]
  congr 1
  · congr 1
    rw [div_inv_eq_mul]
  · congr 1
    rw [zero_sub, norm_neg]
    rw [div_inv_eq_mul]
    ring

/-- If `F : V → ℂ` on a finite-dimensional real inner-product space is continuous and integrable,
and its Fourier transform `𝓕 F` is real-valued and nonnegative everywhere, then `𝓕 F` is itself
integrable. -/
theorem integrable_fourier_of_im_eq_zero_of_re_nonneg (F : V → ℂ)
    (hcont : Continuous F) (hint : Integrable F)
    (hft : ∀ ξ : V, (𝓕 F ξ).im = 0 ∧ 0 ≤ (𝓕 F ξ).re) :
    Integrable (𝓕 F) := by
  have hft_cont : Continuous (𝓕 F) := hint.continuous_fourier
  have hbound : ∀ ξ : V, ‖𝓕 F ξ‖ ≤ ∫ x, ‖F x‖ := fun ξ ↦
    VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ V) F ξ
  have hbridge : ∀ (f : V → ℂ) (ξ : V),
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) f ξ = 𝓕 f ξ := fun f ξ ↦ by
    rw [Real.fourier_eq]
    simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply]
  have hlim_peak :
      Tendsto
        (fun c : ℝ ↦ ∫ ξ : V, Complex.exp (-((c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 F ξ)
        atTop (𝓝 (F 0)) := by
    have hpeak := Real.tendsto_integral_gaussian_smul' hint (hcont.continuousAt (x := 0))
    refine hpeak.congr' ?_
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with c (hc : 0 < c)
    have hgauss_int :
        Integrable (fun v : V ↦ Complex.exp (-((c⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ))) :=
      TauCeti.integrable_cexp_neg_mul_sq_norm (V := V) (inv_pos.mpr hc)
    have hpars := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using continuous_inner :
        Continuous fun p : V × V ↦ (innerₗ V) p.1 p.2) hgauss_int hint
    simp only [flip_innerₗ, smul_eq_mul, hbridge] at hpars
    rw [← hpars]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [fourier_gaussian_inv_eq c hc w, smul_eq_mul]
  let cn : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hcn_pos : ∀ n : ℕ, 0 < cn n := fun n ↦ by positivity
  have hcn_top : Tendsto cn atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim_nat :
      Tendsto
        (fun n : ℕ ↦ ∫ ξ : V, Complex.exp (-(((cn n)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 F ξ)
        atTop (𝓝 (F 0)) :=
    hlim_peak.comp hcn_top
  let Gn : ℕ → V → ℂ := fun n ξ ↦ Complex.exp (-(((cn n)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 F ξ
  have hGn_int : ∀ n : ℕ, Integrable (Gn n) := fun n ↦ by
    have hg : Integrable fun ξ : V ↦ Complex.exp (-(((cn n)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      TauCeti.integrable_cexp_neg_mul_sq_norm (V := V) (inv_pos.mpr (hcn_pos n))
    have hmul := hg.bdd_mul hft_cont.aestronglyMeasurable (.of_forall hbound)
    simpa only [Gn, mul_comm] using hmul
  have hGn_re_nonneg : ∀ n : ℕ, ∀ ξ : V,
      Gn n ξ = ((Real.exp (-((cn n)⁻¹ * ‖ξ‖ ^ 2)) * (𝓕 F ξ).re : ℝ) : ℂ) ∧
        0 ≤ Real.exp (-((cn n)⁻¹ * ‖ξ‖ ^ 2)) * (𝓕 F ξ).re := by
    intro n ξ
    have hre_eq : 𝓕 F ξ = ((𝓕 F ξ).re : ℂ) :=
      Complex.ext rfl (by simp [(hft ξ).1])
    refine ⟨?_, mul_nonneg (Real.exp_nonneg _) (hft ξ).2⟩
    dsimp [Gn]
    nth_rewrite 1 [hre_eq]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hGn_lintegral : ∀ n : ℕ,
      ∫⁻ ξ : V, ‖Gn n ξ‖ₑ = ENNReal.ofReal ((∫ ξ : V, Gn n ξ).re) := by
    intro n
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hGn_int n)]
    congr 1
    have hnorm : ∀ ξ : V, ‖Gn n ξ‖ = (Gn n ξ).re := fun ξ ↦ by
      rcases hGn_re_nonneg n ξ with ⟨heq, hnn⟩
      rw [heq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hnn]
    calc
      ∫ ξ : V, ‖Gn n ξ‖ = ∫ ξ : V, (Gn n ξ).re := integral_congr_ae (.of_forall hnorm)
      _ = (∫ ξ : V, Gn n ξ).re := by
        simpa only [RCLike.re_to_complex] using integral_re (hGn_int n)
  have hmeas : ∀ n : ℕ, Measurable fun ξ : V ↦ ‖Gn n ξ‖ₑ := fun n ↦ by
    have hcont_n : Continuous (Gn n) := by
      refine Continuous.mul ?_ hft_cont
      have harg : Continuous fun ξ : V ↦ (-(((cn n)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      exact Complex.continuous_exp.comp harg
    exact hcont_n.measurable.eNorm
  have htend : ∀ ξ : V, Tendsto (fun n : ℕ ↦ ‖Gn n ξ‖ₑ) atTop (𝓝 ‖𝓕 F ξ‖ₑ) := by
    intro ξ
    have hinv0 : Tendsto (fun n : ℕ ↦ (cn n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hcn_top
    have hexp1 :
        Tendsto (fun n : ℕ ↦ Complex.exp (-(((cn n)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ))) atTop (𝓝 1) := by
      have hc : Continuous fun r : ℝ ↦ Complex.exp (-((r * ‖ξ‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      have h0 : Complex.exp (-((0 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) = 1 := by norm_num
      simpa only [Function.comp_def, h0] using (hc.tendsto 0).comp hinv0
    have hmul : Tendsto (fun n : ℕ ↦ Gn n ξ) atTop (𝓝 (𝓕 F ξ)) := by
      simpa [Gn] using hexp1.mul tendsto_const_nhds
    exact hmul.eNorm
  have hlim_enorm :
      Tendsto (fun n : ℕ ↦ ∫⁻ ξ : V, ‖Gn n ξ‖ₑ) atTop (𝓝 (ENNReal.ofReal (F 0).re)) := by
    simp_rw [hGn_lintegral]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Complex.continuous_re.tendsto _).comp hlim_nat)
  have hfatou : ∫⁻ ξ : V, ‖𝓕 F ξ‖ₑ ≤ ENNReal.ofReal (F 0).re := by
    calc
      ∫⁻ ξ : V, ‖𝓕 F ξ‖ₑ
        = ∫⁻ ξ : V, liminf (fun n : ℕ ↦ ‖Gn n ξ‖ₑ) atTop :=
          lintegral_congr fun ξ ↦ ((htend ξ).liminf_eq).symm
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ξ : V, ‖Gn n ξ‖ₑ) atTop :=
          lintegral_liminf_le hmeas
      _ = ENNReal.ofReal (F 0).re := hlim_enorm.liminf_eq
  exact ⟨hft_cont.aestronglyMeasurable, hfatou.trans_lt ENNReal.ofReal_lt_top⟩

/-- If `F : V → ℂ` on a finite-dimensional real inner-product space is continuous and integrable,
and its Fourier transform `𝓕 F` is real-valued and nonnegative everywhere, then the subtraction
kernel `(a, b) ↦ F (a - b)` is positive semidefinite. -/
theorem posSemidef_of_fourier_nonneg (F : V → ℂ) (hcont : Continuous F) (hint : Integrable F)
    (hft : ∀ ξ : V, (𝓕 F ξ).im = 0 ∧ 0 ≤ (𝓕 F ξ).re) :
    Matrix.PosSemidef fun a b : V ↦ F (a - b) := by
  have hft_int : Integrable (𝓕 F) :=
    integrable_fourier_of_im_eq_zero_of_re_nonneg F hcont hint hft
  let μ : Measure V := volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 F ξ).re
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hft_int.re.2
  have hmeas : Measurable fun ξ : V ↦ ENNReal.ofReal (𝓕 F ξ).re :=
    ENNReal.measurable_ofReal.comp (Complex.measurable_re.comp hint.continuous_fourier.measurable)
  have hrep : ∀ v : V, F v = ∫ ξ : V, TauCeti.fourierAtom (-v) ξ ∂μ := by
    intro v
    have hinv : 𝓕⁻ (𝓕 F) v = F v := congrFun (hcont.fourierInv_fourier_eq hint hft_int) v
    rw [← hinv, Real.fourierInv_eq,
      integral_withDensity_eq_integral_toReal_smul₀ hmeas.aemeasurable
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hreal : 𝓕 F ξ = ((𝓕 F ξ).re : ℂ) := Complex.ext rfl (by simp [(hft ξ).1])
    rw [ENNReal.toReal_ofReal (hft ξ).2, Complex.real_smul, TauCeti.fourierAtom_apply,
      Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    nth_rewrite 1 [hreal]
    rw [inner_neg_right]
    push_cast
    ring_nf
  have hker := (TauCeti.posSemidef_fourierConventionCharFun_sub (ν := μ)).submatrix Neg.neg
  have heq : (Matrix.of fun a b : V ↦ ∫ q, TauCeti.fourierAtom (a - b) q ∂μ).submatrix
      Neg.neg Neg.neg = fun a b : V ↦ F (a - b) := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.of_apply, hrep (a - b)]
    congr 1
    ext ξ
    rw [show -a - -b = -(a - b) by abel]
  exact heq ▸ hker

/-- **Bochner–Fourier equivalence (complex-valued)**: a continuous integrable function
`F : V → ℂ` on a finite-dimensional real inner-product space has positive-semidefinite subtraction
kernel `(a, b) ↦ F (a - b)` if and only if its Fourier transform `𝓕 F` is real-valued and
nonnegative everywhere. -/
theorem posSemidef_iff_fourier_nonneg (F : V → ℂ) (hcont : Continuous F) (hint : Integrable F) :
    Matrix.PosSemidef (fun a b : V ↦ F (a - b)) ↔
      ∀ ξ : V, (𝓕 F ξ).im = 0 ∧ 0 ≤ (𝓕 F ξ).re :=
  ⟨fun hpd ξ ↦
      ⟨TauCeti.fourier_im_eq_zero_of_posSemidef F hpd ξ,
       TauCeti.fourier_re_nonneg_of_posSemidef F hpd hcont ξ⟩,
    fun hft ↦ posSemidef_of_fourier_nonneg F hcont hint hft⟩

/-- **Bochner–Fourier equivalence (real-valued)**: a continuous integrable function
`f : V → ℝ` on a finite-dimensional real inner-product space has positive-semidefinite subtraction
kernel `(a, b) ↦ f (a - b)` if and only if its Fourier transform `𝓕 (fun x ↦ (f x : ℂ))` is
real-valued and nonnegative everywhere. -/
theorem posSemidef_real_iff_fourier_nonneg (f : V → ℝ) (hcont : Continuous f)
    (hint : Integrable f) :
    Matrix.PosSemidef (fun a b : V ↦ f (a - b)) ↔
      ∀ ξ : V, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re := by
  rw [Matrix.posSemidef_real_iff_complex]
  exact posSemidef_iff_fourier_nonneg (fun x ↦ (f x : ℂ))
    (Complex.continuous_ofReal.comp hcont) hint.ofReal

end FourierEquiv

/-! ### 3. Hinrichs–Vybíral Conjecture 2 -/

/-- **Hinrichs–Vybíral Conjecture 2 (2011)**: for every dimension `d : ℕ` and every continuous,
integrable, pointwise nonnegative function `f : EuclideanSpace ℝ (Fin d) → ℝ` whose Fourier
transform `𝓕 (fun x ↦ (f x : ℂ))` is real-valued and nonnegative everywhere, for every `n ≥ 1`
and every node tuple `x : Fin n → EuclideanSpace ℝ (Fin d)`, the `n × n` matrix
`(f (x j - x k) - f 0 / n)_{j,k}` is positive semidefinite. -/
def hinrichsVybiralConjecture : Prop :=
  ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
    Continuous f →
    Integrable f →
    (∀ x, 0 ≤ f x) →
    (∀ ξ, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re) →
    ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (Matrix.of fun j k : Fin n ↦ f (x j - x k) - f 0 / (n : ℝ)).PosSemidef

/-- Definitional equivalence for `PositiveDefinite.hinrichsVybiralConjecture`. -/
@[simp, grind =]
theorem hinrichsVybiralConjecture_iff :
    hinrichsVybiralConjecture ↔
      ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f →
        Integrable f →
        (∀ x, 0 ≤ f x) →
        (∀ ξ, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re) →
        ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          (Matrix.of fun j k : Fin n ↦ f (x j - x k) - f 0 / (n : ℝ)).PosSemidef :=
  Iff.rfl

/-- Definitional unfolding equality for `PositiveDefinite.hinrichsVybiralConjecture`. -/
theorem hinrichsVybiralConjecture_def :
    hinrichsVybiralConjecture =
      (∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f →
        Integrable f →
        (∀ x, 0 ≤ f x) →
        (∀ ξ, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re) →
        ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          (Matrix.of fun j k : Fin n ↦ f (x j - x k) - f 0 / (n : ℝ)).PosSemidef) :=
  propext hinrichsVybiralConjecture_iff

/-- Equivalent formulation of `PositiveDefinite.hinrichsVybiralConjecture` replacing the
real nonnegative Fourier transform hypothesis by positive semidefiniteness of the subtraction kernel
`(a, b) ↦ f (a - b)`. -/
theorem hinrichsVybiralConjecture_iff_posSemidef :
    hinrichsVybiralConjecture ↔
      ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        Continuous f →
        Integrable f →
        (∀ x, 0 ≤ f x) →
        Matrix.PosSemidef (fun a b : EuclideanSpace ℝ (Fin d) ↦ f (a - b)) →
        ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          (Matrix.of fun j k : Fin n ↦ f (x j - x k) - f 0 / (n : ℝ)).PosSemidef := by
  rw [hinrichsVybiralConjecture_iff]
  constructor
  · intro h d f hf_cont hf_int hf_nn hf_psd n hn x
    exact h d f hf_cont hf_int hf_nn
      ((posSemidef_real_iff_fourier_nonneg f hf_cont hf_int).mp hf_psd) n hn x
  · intro h d f hf_cont hf_int hf_nn hf_ft n hn x
    exact h d f hf_cont hf_int hf_nn
      ((posSemidef_real_iff_fourier_nonneg f hf_cont hf_int).mpr hf_ft) n hn x

/-! ### 4. Affirmative Resolution for Bochner Squares and Gaussian Witness -/

/-- **Vybíral's affirmative theorem for squares of positive-definite functions**: if `g : E → ℝ`
on an additive commutative group has positive-semidefinite subtraction kernel
`(a, b) ↦ g (a - b)`, then for every `n ≥ 1` and every `x : Fin n → E`, the matrix
`((g (x j - x k)) ^ 2 - (g 0) ^ 2 / n)_{j,k}` is positive semidefinite. -/
theorem hinrichsVybiral_sq_posSemidef {E : Type*} [AddCommGroup E] (g : E → ℝ)
    (hg : Matrix.PosSemidef fun a b : E ↦ g (a - b))
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E) :
    (Matrix.of fun j k : Fin n ↦ (g (x j - x k)) ^ 2 - (g 0) ^ 2 / (n : ℝ)).PosSemidef := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ g (x j - x k)
  have hM : M.PosSemidef := hg.submatrix x
  have hschur := hM.hadamard_self_sub_diag_mul
  have heq : (M ⊙ M - (Fintype.card (Fin n) : ℝ)⁻¹ • Matrix.of fun j k ↦ M j j * M k k) =
      Matrix.of fun j k : Fin n ↦ (g (x j - x k)) ^ 2 - (g 0) ^ 2 / (n : ℝ) := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.of_apply,
      Fintype.card_fin, smul_eq_mul, M, sub_self, sq, div_eq_inv_mul]
  exact heq ▸ hschur

/-- **Fourier-hypothesis form of Vybíral's theorem for squares**: if `g : V → ℝ` on a
finite-dimensional real inner-product space is continuous and integrable with real nonnegative
Fourier transform everywhere, then for every `n ≥ 1` and every `x : Fin n → V`, the matrix
`((g (x j - x k)) ^ 2 - (g 0) ^ 2 / n)_{j,k}` is positive semidefinite. -/
theorem hinrichsVybiral_sq_posSemidef_of_fourier_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (g : V → ℝ)
    (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_ft : ∀ ξ : V,
      (𝓕 (fun x ↦ (g x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → V) :
    (Matrix.of fun j k : Fin n ↦ (g (x j - x k)) ^ 2 - (g 0) ^ 2 / (n : ℝ)).PosSemidef :=
  hinrichsVybiral_sq_posSemidef g
    ((posSemidef_real_iff_fourier_nonneg g hg_cont hg_int).mpr hg_ft) hn x

/-- Whenever `g : V → ℝ` is continuous and integrable with real nonnegative Fourier transform
everywhere, its square `f x = (g x) ^ 2` satisfies all hypotheses of Hinrichs–Vybíral Conjecture 2
(nonnegativity, continuity, integrability, and real nonnegative Fourier transform) as well as the
positive-semidefiniteness conclusion for every `n ≥ 1`. -/
theorem hinrichsVybiral_sq_admissible
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (g : V → ℝ)
    (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_ft : ∀ ξ : V,
      (𝓕 (fun x ↦ (g x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (g x : ℂ)) ξ).re) :
    Continuous (fun x ↦ (g x) ^ 2) ∧
      Integrable (fun x ↦ (g x) ^ 2) ∧
      (∀ x, 0 ≤ (g x) ^ 2) ∧
      (∀ ξ : V,
        (𝓕 (fun x ↦ (((g x) ^ 2 : ℝ) : ℂ)) ξ).im = 0 ∧
          0 ≤ (𝓕 (fun x ↦ (((g x) ^ 2 : ℝ) : ℂ)) ξ).re) := by
  have hg_pd : Matrix.PosSemidef fun a b : V ↦ g (a - b) :=
    (posSemidef_real_iff_fourier_nonneg g hg_cont hg_int).mpr hg_ft
  have hg_pdC : Matrix.PosSemidef fun a b : V ↦ (g (a - b) : ℂ) :=
    (Matrix.posSemidef_real_iff_complex fun a b ↦ g (a - b)).mp hg_pd
  have hg_sub : TauCeti.IsPositiveDefiniteSub fun x : V ↦ (g x : ℂ) :=
    TauCeti.IsPositiveDefiniteSub.of_posSemidef hg_pdC
  have hf_cont : Continuous fun x : V ↦ (g x) ^ 2 := hg_cont.pow 2
  have hf_int : Integrable fun x : V ↦ (g x) ^ 2 := by
    have hbd : ∀ x : V, ‖(g x) ^ 2‖ ≤ g 0 * ‖g x‖ := fun x ↦ by
      have hgx : |g x| ≤ g 0 := by
        simpa [Complex.norm_real] using hg_sub.norm_apply_le_map_zero_re x
      rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hgx (abs_nonneg _)
    exact (hg_int.norm.const_mul (g 0)).mono' hf_cont.aestronglyMeasurable (.of_forall hbd)
  have hf_psd : Matrix.PosSemidef fun a b : V ↦ (g (a - b)) ^ 2 := by
    let G : Matrix V V ℂ := Matrix.of fun a b ↦ (g (a - b) : ℂ)
    have hGC : G.PosSemidef := hg_pdC
    have heq : (fun a b : V ↦ ((g (a - b) ^ 2 : ℝ) : ℂ)) = (G ⊙ G) := by
      ext a b
      rw [Matrix.hadamard_apply]
      simp only [G, Matrix.of_apply, sq, Complex.ofReal_mul]
    exact (Matrix.posSemidef_real_iff_complex _).mpr (heq ▸ hGC.hadamard hGC)
  have hf_ft := (posSemidef_real_iff_fourier_nonneg (fun x ↦ (g x) ^ 2) hf_cont hf_int).mp hf_psd
  exact ⟨hf_cont, hf_int, fun x ↦ sq_nonneg (g x), hf_ft⟩

/-- **Non-vacuity witness on Gaussians**: for every dimension `d : ℕ` and scaling `0 < c` (and in
particular `c = 1`, giving `f x = Real.exp (-‖x‖ ^ 2)`), the Gaussian
`f x = Real.exp (-(c * ‖x‖ ^ 2))` satisfies all hypotheses of
`PositiveDefinite.hinrichsVybiralConjecture` and satisfies the Hinrichs–Vybíral
positive-semidefinite matrix inequality for all `n ≥ 1` and `x`. -/
theorem gaussian_hinrichsVybiral_witness (d : ℕ) {c : ℝ} (hc : 0 < c) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-(c * ‖x‖ ^ 2))
    Continuous f ∧
      Integrable f ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ ξ, (𝓕 (fun x ↦ (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x ↦ (f x : ℂ)) ξ).re) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        (Matrix.of fun j k : Fin n ↦ f (x j - x k) - f 0 / (n : ℝ)).PosSemidef := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-((c / 2) * ‖x‖ ^ 2))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-(c * ‖x‖ ^ 2))
  have hf_eq_sq : f = fun x ↦ (g x) ^ 2 := by
    ext x
    simp only [f, g, ← Real.exp_nat_mul]
    congr 1
    ring
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g := by
    have hc2 : 0 < c / 2 := half_pos hc
    have hC := TauCeti.integrable_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hc2
    have hre : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Complex.exp (-((c / 2 * ‖x‖ ^ 2 : ℝ) : ℂ))).re) = g := by
      ext x
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact hre ▸ hC.re
  have hg_pd : Matrix.PosSemidef fun a b : EuclideanSpace ℝ (Fin d) ↦ g (a - b) := by
    have hC := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
      (half_pos hc).le
    have heq : (fun a b : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-((c / 2 * ‖a - b‖ ^ 2 : ℝ) : ℂ))) =
        fun a b : EuclideanSpace ℝ (Fin d) ↦ (g (a - b) : ℂ) := by
      ext a b
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact (Matrix.posSemidef_real_iff_complex _).mpr (heq ▸ hC)
  have hg_ft := (posSemidef_real_iff_fourier_nonneg g hg_cont hg_int).mp hg_pd
  obtain ⟨hf_cont, hf_int, hf_nn, hf_ft⟩ := hinrichsVybiral_sq_admissible g hg_cont hg_int hg_ft
  have hf_apply : ∀ x, f x = (g x) ^ 2 := fun x ↦ congrFun hf_eq_sq x
  have hexp_apply : ∀ x, Real.exp (-(c * ‖x‖ ^ 2)) = (g x) ^ 2 := hf_apply
  rw [← hf_eq_sq] at hf_cont hf_int
  simp only [← hf_apply] at hf_nn hf_ft
  refine ⟨hf_cont, hf_int, hf_nn, hf_ft, fun n hn x ↦ ?_⟩
  simpa only [← hexp_apply] using hinrichsVybiral_sq_posSemidef g hg_pd hn x

end PositiveDefinite

