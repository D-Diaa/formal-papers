module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic

import PaperLib.Analysis.Matrix.ToeplitzSymbol
import Mathlib.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Discrete-Time Transfer Matrices, Unit-Circle Resolvent Invertibility, and Parseval Bounds

Discrete-time frequency-response transfer matrices
$G(e^{i\theta}) = C(e^{i\theta} I - A)^{-1} B + D$, unit-circle invertibility and continuity of
the resolvent for Schur-stable matrices, compact uniform frequency-response bounds, and
finite-horizon forced/unforced energy bounds via Parseval's identity and truncated resolvent
polynomials.

## Main declarations

- `Matrix.discreteTransferMatrix`, `Matrix.discreteTransferMatrix_def`,
  `Matrix.discreteTransferMatrix_apply`.
- `Matrix.isUnit_exp_smul_sub_of_tendsto_pow_zero`,
  `Matrix.isUnit_exp_smul_sub_of_isSchurStable`, `Matrix.continuous_exp_smul_sub_inv`.
- `Matrix.sum_forced_norm_sq_le`, `Matrix.sum_unforced_norm_sq_le`,
  `Matrix.forall_freq_bound_of_compact`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### Discrete-time transfer matrix and unit-circle resolvent invertibility -/

section TransferMatrix

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- The **discrete-time frequency-response transfer matrix**
$G(e^{i\theta}) = C(e^{i\theta} I - A)^{-1} B + D \in M_{p \times m}(\mathbb{C})$. -/
noncomputable def discreteTransferMatrix (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (D : Matrix p m ℂ) (θ : ℝ) : Matrix p m ℂ :=
  C * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A)⁻¹ * B + D

/-- Definitional formula for `Matrix.discreteTransferMatrix`. -/
theorem discreteTransferMatrix_def (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (D : Matrix p m ℂ) (θ : ℝ) :
    discreteTransferMatrix A B C D θ =
      C * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A)⁻¹ * B + D := rfl

/-- Entrywise evaluation of `Matrix.discreteTransferMatrix`. -/
@[simp, grind =]
lemma discreteTransferMatrix_apply (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (D : Matrix p m ℂ) (θ : ℝ) (i : p) (j : m) :
    discreteTransferMatrix A B C D θ i j =
      (C * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A)⁻¹ * B + D) i j := rfl

/-- For any complex square matrix `A` with `A ^ k → 0`, the unit-circle shifted resolvent matrix
`exp (I * θ) • 1 - A` is invertible (`IsUnit`) for every `θ : ℝ`. -/
theorem isUnit_exp_smul_sub_of_tendsto_pow_zero {A : Matrix n n ℂ}
    (hA : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0)) (θ : ℝ) :
    IsUnit (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A) := by
  by_contra hnot
  have hmem : Complex.exp (Complex.I * θ) ∈ spectrum ℂ A := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := Function.ne_iff.mp hv_ne
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (Complex.exp (Complex.I * θ)) ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, ← pow_succ]
  have hv_lim : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℂ ↦ (M *ᵥ v) i) := by fun_prop
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hA
  have hv_eq : (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) =
      fun k ↦ Complex.exp (Complex.I * θ) ^ k * v i := funext fun k ↦ by simp [hpow k]
  rw [hv_eq] at hv_lim
  have hz_lim : Tendsto (fun k : ℕ ↦ Complex.exp (Complex.I * θ) ^ k) atTop (𝓝 0) := by
    simpa [hi] using hv_lim.mul_const (v i)⁻¹
  have hnorm := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hz_lim
  have hunit : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  linarith

/-- For any Schur-stable real square matrix `A`, `exp (I * θ) • 1 - A.map Complex.ofRealHom`
is invertible (`IsUnit`) for every `θ : ℝ`. -/
theorem isUnit_exp_smul_sub_of_isSchurStable {A : Matrix n n ℝ} (hA : A.IsSchurStable) (θ : ℝ) :
    IsUnit (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) := by
  let Aℂ : Matrix n n ℂ := A.map Complex.ofRealHom
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M.map Complex.ofRealHom) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hAℂ : Tendsto (fun k : ℕ ↦ Aℂ ^ k) atTop (𝓝 0) :=
    ((hcont.tendsto 0).comp (isSchurStable_iff.mp hA)).congr fun k ↦ by
      simpa [Aℂ] using map_pow Complex.ofRealHom.mapMatrix A k
  exact isUnit_exp_smul_sub_of_tendsto_pow_zero hAℂ θ

private lemma continuousAt_matrix_inv_of_det_ne_zero {𝕜 r : Type*} [NormedField 𝕜]
    [Fintype r] [DecidableEq r] {M : Matrix r r 𝕜} (hdet : M.det ≠ 0) :
    ContinuousAt Inv.inv M :=
  continuousAt_matrix_inv M (NormedRing.inverse_continuousAt (IsUnit.mk0 M.det hdet).unit)

/-- Continuity on `ℝ` of the unit-circle resolvent `θ ↦ (exp (I * θ) • 1 - A)⁻¹` for a
Schur-stable real matrix `A`. -/
theorem continuous_exp_smul_sub_inv {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    Continuous fun θ : ℝ ↦
      (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
  have hdet :
      (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_smul_sub_of_isSchurStable hA θ))
  have hcont : Continuous fun φ : ℝ ↦
      Complex.exp (Complex.I * φ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom := by fun_prop
  exact ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv_of_det_ne_zero hdet)
    hcont.continuousAt

end TransferMatrix

/-! ### Finite-horizon Parseval forced-response and unforced energy bounds -/

section QuantitativeParseval

open scoped Matrix.Norms.Frobenius

private lemma norm_toLp_two_mulVec_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) (v : n → 𝕜) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  have hrep : M * replicateCol Unit v = replicateCol Unit (M *ᵥ v) := by
    ext i u; simp [mulVec, dotProduct, Matrix.mul_apply]
  rw [← frobenius_norm_replicateCol (ι := Unit) (M *ᵥ v),
    ← frobenius_norm_replicateCol (ι := Unit) v, ← hrep]
  exact frobenius_norm_mul M (replicateCol Unit v)

private lemma sum_norm_sq_mulVec_le {𝕜 r c : Type*} [RCLike 𝕜] [Fintype r] [Fintype c]
    (M : Matrix r c 𝕜) (v : c → 𝕜) :
    ∑ i : r, ‖(M *ᵥ v) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : c, ‖v j‖ ^ 2 := by
  have h1 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = ∑ i : r, ‖(M *ᵥ v) i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : c, ‖v j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_two_mulVec_le M v) 2

private noncomputable def truncatedResolventPoly {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : ℕ) (θ : ℝ) : Matrix n n ℂ :=
  ∑ s ∈ Finset.range M,
    Complex.exp (Complex.I * ((s + 1 : ℕ) : ℂ) * θ) • ((A.map Complex.ofRealHom) ^ s)

private lemma truncatedResolventPoly_id {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (M : ℕ) (θ : ℝ) :
    truncatedResolventPoly A M θ =
      (Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ -
        Complex.exp (Complex.I * (M : ℂ) * θ) •
          ((Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ *
            ((A.map Complex.ofRealHom) ^ M)) := by
  let Aℂ := A.map Complex.ofRealHom
  let Z : Matrix n n ℂ := Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - Aℂ
  have hZ_det := (Matrix.isUnit_iff_isUnit_det Z).mp
    (by simpa only [Aℂ] using isUnit_exp_smul_sub_of_isSchurStable hA (-θ))
  have htele : Z * truncatedResolventPoly A M θ =
      1 - Complex.exp (Complex.I * (M : ℂ) * θ) • (Aℂ ^ M) := by
    rw [sub_mul]
    have h1 : (Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ)) *
        truncatedResolventPoly A M θ =
        ∑ s ∈ Finset.range M, Complex.exp (Complex.I * (s : ℂ) * θ) • (Aℂ ^ s) := by
      dsimp only [truncatedResolventPoly, Aℂ]; rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
    have h2 : Aℂ * truncatedResolventPoly A M θ =
        ∑ s ∈ Finset.range M,
          Complex.exp (Complex.I * ((s + 1 : ℕ) : ℂ) * θ) • (Aℂ ^ (s + 1)) := by
      dsimp only [truncatedResolventPoly, Aℂ]; rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.mul_smul, pow_succ']
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact (Finset.sum_range_sub'
      (fun s ↦ Complex.exp (Complex.I * (s : ℂ) * θ) • (Aℂ ^ s)) M).trans (by simp)
  have hmul_inv := congrArg (fun X ↦ Z⁻¹ * X) htele
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZ_det, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hmul_inv

private lemma forced_truncation_trigPoly {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype q] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (F : Matrix q n ℝ) (DF : Matrix q m ℝ)
    {k M : ℕ} (hkM : k ≤ M) (u : ℕ → m → ℝ) :
    let U : ℝ → m → ℂ := fun θ j ↦ trigPoly (fun r : Fin k ↦ (u r.1 j : ℂ)) θ
    ∃ η : Fin (k + M) → q → ℂ,
      (∀ t : Fin k, ∑ i : q, ‖η (Fin.castAdd M t) i‖ ^ 2 =
          (F *ᵥ controlTrajectory A B 0 u t.1 + DF *ᵥ u t.1) ⬝ᵥ
            (F *ᵥ controlTrajectory A B 0 u t.1 + DF *ᵥ u t.1)) ∧
        (∀ (θ : ℝ) (i : q), trigPoly (fun t : Fin (k + M) ↦ η t i) θ =
          ((F.map Complex.ofRealHom * truncatedResolventPoly A M θ * B.map Complex.ofRealHom +
            DF.map Complex.ofRealHom) *ᵥ U θ) i) := by
  intro U
  let ξℝ : Fin (k + M) → n → ℝ := fun t ↦
    ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range M,
      if r + s + 1 = t.1 then (A ^ s * B) *ᵥ u r else 0
  let ηℝ : Fin (k + M) → q → ℝ := fun t ↦ F *ᵥ ξℝ t + (if t.1 < k then DF *ᵥ u t.1 else 0)
  let η : Fin (k + M) → q → ℂ := fun t i ↦ (ηℝ t i : ℂ)
  refine ⟨η, fun t ↦ ?_, fun θ i ↦ ?_⟩
  · have hinner : ∀ r ∈ Finset.range k,
        (∑ s ∈ Finset.range M, if r + s + 1 = t.1 then (A ^ s * B) *ᵥ u r else 0) =
          if r < t.1 then (A ^ (t.1 - 1 - r) * B) *ᵥ u r else 0 := fun r _ ↦ by
      split_ifs with hr
      · refine (Finset.sum_eq_single (t.1 - 1 - r) (fun s _ hs ↦ by
            split_ifs with heq <;> [omega; rfl])
          (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (by omega))))).trans ?_
        have heq : r + (t.1 - 1 - r) + 1 = t.1 := by omega
        simp [heq]
      · exact Finset.sum_eq_zero fun s _ ↦ by split_ifs with heq <;> [omega; rfl]
    have hξ_lt : ξℝ (Fin.castAdd M t) = controlTrajectory A B 0 u t.1 := by
      have hconv : ξℝ (Fin.castAdd M t) =
          ∑ r ∈ Finset.range t.1, (A ^ (t.1 - 1 - r) * B) *ᵥ u r := by
        change (∑ r ∈ Finset.range k, ∑ s ∈ Finset.range M,
            if r + s + 1 = t.1 then (A ^ s * B) *ᵥ u r else 0) = _
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hconv, controlTrajectory_eq_pow_add_sum A B 0 u t.1, mulVec_zero, zero_add]
    have hη_eq : ηℝ (Fin.castAdd M t) = F *ᵥ controlTrajectory A B 0 u t.1 + DF *ᵥ u t.1 := by
      simp [ηℝ, hξ_lt]
    simp only [η, hη_eq, dotProduct, sq, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self]
  · let Aℂ := A.map Complex.ofRealHom; let Bℂ := B.map Complex.ofRealHom
    let Fℂ := F.map Complex.ofRealHom; let DFℂ := DF.map Complex.ofRealHom
    let uℂ : ℕ → m → ℂ := fun r j ↦ (u r j : ℂ)
    let ξℂ : Fin (k + M) → n → ℂ := fun t a ↦ (ξℝ t a : ℂ)
    have hU_vec : U θ = ∑ r ∈ Finset.range k, Complex.exp (Complex.I * (r : ℂ) * θ) • uℂ r := by
      ext j; rw [show U θ j = trigPoly (fun r : Fin k ↦ uℂ r.1 j) θ from rfl, trigPoly_apply,
        Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ uℂ r j * Complex.exp (Complex.I * (r : ℂ) * θ)) k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hξ_coe : ∀ t : Fin (k + M), ξℂ t =
        ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range M,
          if r + s + 1 = t.1 then (Aℂ ^ s * Bℂ) *ᵥ uℂ r else 0 := fun t ↦ by
      ext a; simp only [ξℂ, ξℝ, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs
      · have hpow : (A ^ s).map Complex.ofRealHom = Aℂ ^ s :=
          map_pow Complex.ofRealHom.mapMatrix A s
        simp [← hpow, Aℂ, Bℂ, uℂ, mulVec, dotProduct, Matrix.mul_apply]
      · rfl
    have hξ_sum : ∑ t : Fin (k + M), Complex.exp (Complex.I * (t.1 : ℂ) * θ) • ξℂ t =
        truncatedResolventPoly A M θ *ᵥ (Bℂ *ᵥ U θ) := by
      simp_rw [hξ_coe, Finset.smul_sum]; rw [Finset.sum_comm]
      have hswap : (∑ r ∈ Finset.range k, ∑ t : Fin (k + M), ∑ s ∈ Finset.range M,
          Complex.exp (Complex.I * (t.1 : ℂ) * θ) •
            (if r + s + 1 = t.1 then (Aℂ ^ s * Bℂ) *ᵥ uℂ r else 0)) =
          ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range M,
            Complex.exp (Complex.I * ((r + s + 1 : ℕ) : ℂ) * θ) • ((Aℂ ^ s * Bℂ) *ᵥ uℂ r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hlt : r + s + 1 < k + M := by
          have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
        refine (Finset.sum_eq_single ⟨r + s + 1, hlt⟩
          (fun t _ ht ↦ by simp [show r + s + 1 ≠ t.1 from fun h ↦ ht (Fin.ext h.symm)])
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
      rw [hswap, truncatedResolventPoly, sum_mulVec, hU_vec, mulVec_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [mulVec_sum, mulVec_smul, smul_mulVec, smul_smul, mulVec_mulVec]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hD_sum : ∑ t : Fin (k + M), Complex.exp (Complex.I * (t.1 : ℂ) * θ) •
        (if t.1 < k then DFℂ *ᵥ uℂ t.1 else 0) = DFℂ *ᵥ U θ := by
      rw [Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      rw [hU_vec, mulVec_sum,
        Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ Complex.exp (Complex.I * (r : ℂ) * θ) •
          if r < k then DFℂ *ᵥ uℂ r else 0) k]
      have h0 : ∑ x : Fin M, Complex.exp (Complex.I * ((k + x.1 : ℕ) : ℂ) * θ) •
          (if k + x.1 < k then DFℂ *ᵥ uℂ (k + x.1) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr, mulVec_smul]
    have hη_coe : ∀ t : Fin (k + M), η t =
        Fℂ *ᵥ ξℂ t + (if t.1 < k then DFℂ *ᵥ uℂ t.1 else 0) := fun t ↦ by
      ext j
      dsimp only [η, ηℝ, ξℂ, Fℂ, DFℂ, uℂ]
      split_ifs <;>
        simp [mulVec, dotProduct, Complex.ofRealHom_eq_coe]
    rw [trigPoly_apply]
    calc ∑ t : Fin (k + M), η t i * Complex.exp (Complex.I * (t.1 : ℂ) * θ)
        = (∑ t : Fin (k + M), Complex.exp (Complex.I * (t.1 : ℂ) * θ) • η t) i := by
            rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun t _ ↦ by simp [mul_comm]
      _ = (Fℂ *ᵥ (∑ t : Fin (k + M), Complex.exp (Complex.I * (t.1 : ℂ) * θ) • ξℂ t) +
            ∑ t : Fin (k + M), Complex.exp (Complex.I * (t.1 : ℂ) * θ) •
              (if t.1 < k then DFℂ *ᵥ uℂ t.1 else 0)) i := by
            simp_rw [hη_coe, smul_add, Finset.sum_add_distrib, ← mulVec_smul, ← mulVec_sum]
      _ = ((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i := by
            simp only [hξ_sum, hD_sum, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- **Finite-horizon Parseval forced-response bound**: if `A` is Schur stable and
$\sup_\theta \|F (e^{i\theta} I - A)^{-1} B + D_F\|_2 \le M_{\mathrm{bd}}$, then for every `k`
and input sequence `u`, the zero-initial-state trajectory satisfies
$\sum_{j=0}^{k-1} \|F x_j + D_F u_j\|_2^2 \le M_{\mathrm{bd}}^2 \sum_{j=0}^{k-1} \|u_j\|_2^2$. -/
theorem sum_forced_norm_sq_le {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype q] {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (F : Matrix q n ℝ) (DF : Matrix q m ℝ) {M_bound : ℝ} (hM_nn : 0 ≤ M_bound)
    (hfreq : ∀ (θ : ℝ) (v : m → ℂ),
      ∑ i : q, ‖((F.map Complex.ofRealHom * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom +
          DF.map Complex.ofRealHom) *ᵥ v) i‖ ^ 2 ≤ M_bound ^ 2 * ∑ j : m, ‖v j‖ ^ 2)
    (k : ℕ) (u : ℕ → m → ℝ) :
    ∑ j ∈ Finset.range k,
        (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j) ⬝ᵥ
          (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j) ≤
      M_bound ^ 2 * ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j) := by
  let Aℂ := A.map Complex.ofRealHom; let Bℂ := B.map Complex.ofRealHom
  let Fℂ := F.map Complex.ofRealHom; let DFℂ := DF.map Complex.ofRealHom
  let Zinv : ℝ → Matrix n n ℂ := fun θ ↦
    (Complex.exp (Complex.I * (-θ : ℝ)) • (1 : Matrix n n ℂ) - Aℂ)⁻¹
  let U : ℝ → m → ℂ := fun θ j ↦ trigPoly (fun r : Fin k ↦ (u r.1 j : ℂ)) θ
  let Nu : ℝ := ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j)
  let Lhs : ℝ := ∑ j ∈ Finset.range k,
    (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j) ⬝ᵥ
      (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j)
  have hU_cont : Continuous U := continuous_pi fun j ↦ continuous_trigPoly _
  have hU_parseval :
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ∑ j : m, ‖U θ j‖ ^ 2 = Nu := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun θ ↦ ‖U θ j‖ ^ 2).intervalIntegrable _ _, Finset.mul_sum]
    have hcoord : ∀ j : m, (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, ‖U θ j‖ ^ 2 =
        ∑ r ∈ Finset.range k, u r j * u r j := fun j ↦ by
      rw [parseval_trigPoly (fun r : Fin k ↦ (u r.1 j : ℂ)),
        Fin.sum_univ_eq_sum_range (fun r ↦ ‖(u r j : ℂ)‖ ^ 2)]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [Complex.norm_real, Real.norm_eq_abs, sq]
    simp_rw [hcoord]; rw [Finset.sum_comm]; rfl
  have hinv_cont : Continuous Zinv := (continuous_exp_smul_sub_inv hA).comp continuous_neg
  obtain ⟨Rinv, hRinv⟩ :=
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hinv_cont.norm.continuousOn
  let Rinv₀ : ℝ := max Rinv 0
  have hRinv₀ : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, ‖Zinv θ‖ ≤ Rinv₀ := fun θ hθ ↦ by
    have hle := hRinv θ hθ; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  let Cerr : ℝ := ‖Fℂ‖ * Rinv₀ * ‖Bℂ‖
  have hCerr_nn : 0 ≤ Cerr := by have : 0 ≤ Rinv₀ := le_max_right _ _; positivity
  have hM_bound : ∀ M : ℕ, k ≤ M → Lhs ≤ (M_bound + Cerr * ‖A ^ M‖) ^ 2 * Nu := by
    intro M hkM
    obtain ⟨η, hη_lt, htrig_eq⟩ := forced_truncation_trigPoly A B F DF hkM u
    have hLhs_le : Lhs ≤ ∑ t : Fin (k + M), ∑ i : q, ‖η t i‖ ^ 2 := by
      rw [Fin.sum_univ_add]
      refine le_add_of_le_of_nonneg ?_
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [show Lhs = ∑ j ∈ Finset.range k,
          (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j) ⬝ᵥ
            (F *ᵥ controlTrajectory A B 0 u j + DF *ᵥ u j) from rfl, ← Fin.sum_univ_eq_sum_range]
      exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ (hη_lt t).symm)
    have hSM_cont : Continuous (truncatedResolventPoly A M) := by
      unfold truncatedResolventPoly; fun_prop
    have hOut_cont : ∀ i : q, Continuous fun θ ↦
        ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 := fun i ↦ by fun_prop
    have hparseval_M : ∑ t : Fin (k + M), ∑ i : q, ‖η t i‖ ^ 2 = (2 * Real.pi)⁻¹ *
        ∫ θ in -Real.pi..Real.pi,
          ∑ i : q, ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 := by
      rw [Finset.sum_comm]
      have hsum_i : ∑ i : q, ∑ t : Fin (k + M), ‖η t i‖ ^ 2 = ∑ i : q, (2 * Real.pi)⁻¹ *
          ∫ θ in -Real.pi..Real.pi,
            ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← parseval_trigPoly (fun t : Fin (k + M) ↦ η t i)]
          congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by rw [htrig_eq θ i]
      rw [hsum_i, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
      exact fun i _ ↦ (hOut_cont i).intervalIntegrable _ _
    have hint_bound : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ∑ i : q, ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 ≤
          (M_bound + Cerr * ‖A ^ M‖) ^ 2 * ∑ j : m, ‖U θ j‖ ^ 2 := fun θ hθ ↦ by
      let Gθ := Fℂ * Zinv θ * Bℂ + DFℂ
      let Eθ := Complex.exp (Complex.I * (M : ℂ) * θ) • (Fℂ * Zinv θ * (Aℂ ^ M) * Bℂ)
      have hsplit : Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ = Gθ - Eθ := by
        rw [truncatedResolventPoly_id hA M θ, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        dsimp only [Gθ, Eθ, Zinv]; simp only [Matrix.mul_assoc]; abel
      have hG_norm : ‖WithLp.toLp 2 (Gθ *ᵥ U θ)‖ ≤ M_bound * ‖WithLp.toLp 2 (U θ)‖ := by
        have h1 : ‖WithLp.toLp 2 (Gθ *ᵥ U θ)‖ ^ 2 = ∑ i : q, ‖(Gθ *ᵥ U θ) i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
        have h2 : ‖WithLp.toLp 2 (U θ)‖ ^ 2 = ∑ j : m, ‖U θ j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
        have hsq := hfreq (-θ) (U θ); rw [← h1, ← h2] at hsq
        exact le_of_sq_le_sq (by linarith [mul_pow M_bound ‖WithLp.toLp 2 (U θ)‖])
          (mul_nonneg hM_nn (norm_nonneg _))
      have hE_mat : ‖Eθ‖ ≤ Cerr * ‖A ^ M‖ := by
        have hexp : ‖Complex.exp (Complex.I * (M : ℂ) * θ)‖ = 1 := by
          rw [show Complex.I * (M : ℂ) * θ = (((M : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hAM : ‖Aℂ ^ M‖ = ‖A ^ M‖ := by
          rw [show Aℂ ^ M = (A ^ M).map Complex.ofRealHom from
            (map_pow Complex.ofRealHom.mapMatrix A M).symm]
          exact frobenius_norm_map_eq _ Complex.ofRealHom Complex.norm_real
        dsimp only [Eθ, Cerr]; rw [norm_smul, hexp, one_mul]
        calc ‖Fℂ * Zinv θ * Aℂ ^ M * Bℂ‖
            ≤ ‖Fℂ * Zinv θ * Aℂ ^ M‖ * ‖Bℂ‖ := frobenius_norm_mul _ Bℂ
          _ ≤ (‖Fℂ * Zinv θ‖ * ‖Aℂ ^ M‖) * ‖Bℂ‖ :=
              mul_le_mul_of_nonneg_right (frobenius_norm_mul (Fℂ * Zinv θ) (Aℂ ^ M))
                (norm_nonneg _)
          _ ≤ ((‖Fℂ‖ * ‖Zinv θ‖) * ‖Aℂ ^ M‖) * ‖Bℂ‖ := by
              have h3 := frobenius_norm_mul Fℂ (Zinv θ)
              gcongr
          _ ≤ ((‖Fℂ‖ * Rinv₀) * ‖A ^ M‖) * ‖Bℂ‖ := by
              rw [hAM]; have h4 := hRinv₀ θ hθ; gcongr
          _ = ‖Fℂ‖ * Rinv₀ * ‖Bℂ‖ * ‖A ^ M‖ := by ring
      have hE_norm : ‖WithLp.toLp 2 (Eθ *ᵥ U θ)‖ ≤ Cerr * ‖A ^ M‖ * ‖WithLp.toLp 2 (U θ)‖ :=
        (norm_toLp_two_mulVec_le Eθ (U θ)).trans (mul_le_mul_of_nonneg_right hE_mat (norm_nonneg _))
      have htri : ‖WithLp.toLp 2 ((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ)‖ ≤
          (M_bound + Cerr * ‖A ^ M‖) * ‖WithLp.toLp 2 (U θ)‖ := by
        rw [hsplit, sub_mulVec]
        exact (norm_sub_le (WithLp.toLp 2 (Gθ *ᵥ U θ)) (WithLp.toLp 2 (Eθ *ᵥ U θ))).trans
          (by linarith)
      have hL : ‖WithLp.toLp 2 ((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ)‖ ^ 2 =
          ∑ i : q, ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq _
      have hR : ‖WithLp.toLp 2 (U θ)‖ ^ 2 = ∑ j : m, ‖U θ j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      rw [← hL, ← hR]; simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hOut_sum_cont : Continuous fun θ ↦
        ∑ i : q, ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 :=
      continuous_finsetSum _ fun i _ ↦ hOut_cont i
    have hRhs_cont : Continuous fun θ ↦
        (M_bound + Cerr * ‖A ^ M‖) ^ 2 * ∑ j : m, ‖U θ j‖ ^ 2 := by fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by linarith [Real.pi_pos])
      (hOut_sum_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi)
      (hRhs_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) Real.pi)
      hint_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    have h2pi : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by linarith [Real.pi_pos])
    calc Lhs ≤ ∑ t : Fin (k + M), ∑ i : q, ‖η t i‖ ^ 2 := hLhs_le
      _ = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
            ∑ i : q, ‖((Fℂ * truncatedResolventPoly A M θ * Bℂ + DFℂ) *ᵥ U θ) i‖ ^ 2 :=
          hparseval_M
      _ ≤ (2 * Real.pi)⁻¹ * ((M_bound + Cerr * ‖A ^ M‖) ^ 2 *
            ∫ θ in -Real.pi..Real.pi, ∑ j : m, ‖U θ j‖ ^ 2) := mul_le_mul_of_nonneg_left hmono h2pi
      _ = (M_bound + Cerr * ‖A ^ M‖) ^ 2 * Nu := by rw [← hU_parseval]; ring
  have hnorm_lim : Tendsto (fun M : ℕ ↦ ‖A ^ M‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (isSchurStable_iff.mp hA)
  have hrhs_lim :
      Tendsto (fun M : ℕ ↦ (M_bound + Cerr * ‖A ^ M‖) ^ 2 * Nu) atTop (𝓝 (M_bound ^ 2 * Nu)) := by
    simpa using (tendsto_const_nhds.add (hnorm_lim.const_mul Cerr)).pow 2 |>.mul_const Nu
  change Lhs ≤ M_bound ^ 2 * Nu
  exact ge_of_tendsto hrhs_lim (eventually_atTop.mpr ⟨k, hM_bound⟩)

/-- **Finite-horizon Parseval unforced-response bound**: if `A` is Schur stable and
$\sup_\theta \|F (e^{i\theta} I - A)^{-1}\|_2 \le K_{\mathrm{bd}}$, then for every `k` and initial
state `x₀`, $\sum_{s=0}^{k-1} \|F A^s x_0\|_2^2 \le K_{\mathrm{bd}}^2 \|x_0\|_2^2$. -/
theorem sum_unforced_norm_sq_le {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (F : Matrix q n ℝ) {K_bound : ℝ}
    (hK_nn : 0 ≤ K_bound)
    (hfreq : ∀ (θ : ℝ) (v : n → ℂ),
      ∑ i : q, ‖((F.map Complex.ofRealHom * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹) *ᵥ v) i‖ ^ 2 ≤ K_bound ^ 2 * ∑ j : n, ‖v j‖ ^ 2)
    (k : ℕ) (x₀ : n → ℝ) :
    ∑ s ∈ Finset.range k, (F *ᵥ ((A ^ s) *ᵥ x₀)) ⬝ᵥ (F *ᵥ ((A ^ s) *ᵥ x₀)) ≤
      K_bound ^ 2 * (x₀ ⬝ᵥ x₀) := by
  let u_imp : ℕ → n → ℝ := fun j ↦ if j = 0 then x₀ else 0
  have hforced := sum_forced_norm_sq_le hA (1 : Matrix n n ℝ) F (0 : Matrix q n ℝ)
    hK_nn (fun θ v ↦ by simpa using hfreq θ v) (k + 1) u_imp
  have htraj : ∀ s : ℕ, controlTrajectory A (1 : Matrix n n ℝ) 0 u_imp (s + 1) = (A ^ s) *ᵥ x₀ :=
    fun s ↦ by
      induction s with
      | zero => simp [u_imp]
      | succ s ih =>
        have h0 : u_imp (s + 1) = 0 := by simp [u_imp]
        rw [controlTrajectory_succ, ih, h0, one_mulVec, add_zero, mulVec_mulVec, ← pow_succ']
  have hlhs_eq : ∑ s ∈ Finset.range k, (F *ᵥ ((A ^ s) *ᵥ x₀)) ⬝ᵥ (F *ᵥ ((A ^ s) *ᵥ x₀)) ≤
      ∑ j ∈ Finset.range (k + 1),
        (F *ᵥ controlTrajectory A (1 : Matrix n n ℝ) 0 u_imp j + (0 : Matrix q n ℝ) *ᵥ u_imp j) ⬝ᵥ
          (F *ᵥ controlTrajectory A (1 : Matrix n n ℝ) 0 u_imp j +
            (0 : Matrix q n ℝ) *ᵥ u_imp j) := by
    rw [Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg ?_ (dotProduct_self_star_nonneg _)
    exact le_of_eq (Finset.sum_congr rfl fun s _ ↦ by simp only [htraj s, zero_mulVec, add_zero])
  have hrhs_eq : ∑ j ∈ Finset.range (k + 1), (u_imp j ⬝ᵥ u_imp j) = x₀ ⬝ᵥ x₀ := by
    rw [Finset.sum_range_succ']
    have h0 : ∑ x ∈ Finset.range k, (u_imp (x + 1) ⬝ᵥ u_imp (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [u_imp]
    rw [h0, zero_add]; simp [u_imp]
  rw [hrhs_eq] at hforced; exact hlhs_eq.trans hforced

/-- **Compactness frequency-domain gain bound**: for any Schur-stable real matrix `A` and constant
complex matrices `L`, `R`, the unit-circle product `L (e^{iθ} I - A)⁻¹ R` admits a finite uniform
$\ell^2$ operator bound `K ≥ 0` across all `θ : ℝ`. -/
theorem forall_freq_bound_of_compact {n c r : Type*} [Fintype n] [DecidableEq n]
    [Fintype c] [Fintype r] {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (L : Matrix r n ℂ) (R : Matrix n c ℂ) :
    ∃ K ≥ 0, ∀ (θ : ℝ) (v : c → ℂ),
      ∑ i : r, ‖((L * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ * R) *ᵥ v) i‖ ^ 2 ≤ K ^ 2 * ∑ j : c, ‖v j‖ ^ 2 := by
  let Φ : ℝ → Matrix r c ℂ := fun θ ↦
    L * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom)⁻¹ * R
  have hcont : Continuous Φ :=
    (continuous_const.matrix_mul (continuous_exp_smul_sub_inv hA)).matrix_mul continuous_const
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hcont.norm.continuousOn
  refine ⟨max K₀ 0, le_max_right _ _, fun θ v ↦ ?_⟩
  let q : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (q : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hq_le := mul_le_mul_of_nonneg_right (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
    h2pi_pos.le
  have hq_lt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
    h2pi_pos
  rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hq_le hq_lt
  have hexp_per : Complex.exp (Complex.I * θ) = Complex.exp (Complex.I * θ') := by
    have hsplit : Complex.I * θ = Complex.I * θ' + (q : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ']; push_cast; ring
    simp [hsplit, Complex.exp_add, Complex.exp_int_mul]
  have hK_θ : ‖Φ θ‖ ≤ max K₀ 0 := by
    rw [show Φ θ = Φ θ' by simp only [Φ, hexp_per]]
    have hle := hK₀ θ' ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  exact (sum_norm_sq_mulVec_le (Φ θ) v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hK_θ 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end QuantitativeParseval

end Matrix
