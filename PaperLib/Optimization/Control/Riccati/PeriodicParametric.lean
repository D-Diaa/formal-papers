module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Periodic Parametric Discrete-Time Algebraic Riccati Equations

Scalar-parameterized and $T$-periodic discrete-time algebraic Riccati equations (PDAREs) on
canonical `Matrix` carriers over $\mathbb{R}$, handling empty index types without extra
hypotheses:

1. **Woodbury Riccati identity and inverse invariance**: Loewner inverse antitonicity for
   positive-definite matrices (`Matrix.PosDef.inv_sub_inv_posSemidef`), Woodbury representation of
   `Matrix.riccatiStep A B 0 R P` and its inverse when `A` is a unit, factorization through the
   closed-loop matrix `A - B * lqrGain A B R P`, and invariance of `Matrix.IsControllable` and
   `Matrix.IsObservable` under matrix inversion over $\mathbb{R}$.
2. **Periodic PDARE definitions and inverse-Stein forcing**: `Matrix.IsPeriodicPDARE`, the
   inverse-Stein transition matrix `Matrix.periodicPDARESteinMat`, the periodic forcing matrix
   `Matrix.periodicPDARESteinQ`, and the canonical inverse-Stein candidate
   `Matrix.periodicPDARESolution`.
3. **Existence, uniqueness, and spectral criterion**: inverse-Stein reduction on `Fin T`
   (`[NeZero T]`), spectral characterization of `Matrix.periodicPDARESteinMat` in terms of
   `spectrum ℂ ((A ^ T).map Complex.ofRealHom)` and `spectrum ℂ (A.map Complex.ofRealHom)`, and
   exact iff existence/uniqueness (`Matrix.existsUnique_isPeriodicPDARE_iff`).

## Main declarations

- `Matrix.PosDef.inv_sub_inv_posSemidef`, `Matrix.riccatiStep_zero_eq_inv_add`,
  `Matrix.inv_riccatiStep_zero`, `Matrix.riccatiStep_zero_eq_mul_closedLoop`,
  `Matrix.isObservable_inv_iff`, `Matrix.isControllable_inv_iff`.
- `Matrix.IsPeriodicPDARE`, `Matrix.isPeriodicPDARE_def`, `Matrix.isPeriodicPDARE_iff`,
  `Matrix.periodicPDARESteinMat`, `Matrix.periodicPDARESteinMat_def`,
  `Matrix.periodicPDARESteinQ`, `Matrix.periodicPDARESteinQ_def`,
  `Matrix.isSymm_periodicPDARESteinQ`, `Matrix.posSemidef_periodicPDARESteinQ`,
  `Matrix.periodicPDARESolution`, `Matrix.periodicPDARESolution_def`.
- `Matrix.inv_eq_of_isPeriodicPDARE`, `Matrix.steinLinearMap_inv_of_isPeriodicPDARE`,
  `Matrix.isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE`,
  `Matrix.isSchurStable_periodicPDARESteinMat_iff_spectrum`,
  `Matrix.isSchurStable_periodicPDARESteinMat_iff_spectrum_base`,
  `Matrix.isPeriodicPDARE_periodicPDARESolution`,
  `Matrix.eq_periodicPDARESolution_of_isPeriodicPDARE`,
  `Matrix.existsUnique_isPeriodicPDARE_iff`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### Private linear-algebra, periodic-indexing, and positive-semidefinite helpers -/

section PrivateHelpers

private lemma isSymm_sum_real {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℝ) (h : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (h i hi).eq

private lemma posSemidef_transpose_mul_mul_real {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul_real {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma isUnit_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit Aᵀ :=
  (isUnit_iff_isUnit_det Aᵀ).mpr (by simpa [det_transpose] using (isUnit_iff_isUnit_det A).mp hA)

private lemma inv_pow_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) (k : ℕ) : (A ^ k)⁻¹ = A⁻¹ ^ k := by
  let _ := hA.invertible
  let _ := (hA.pow k).invertible
  rw [← Matrix.invOf_eq_nonsing_inv, ← Matrix.invOf_eq_nonsing_inv]
  exact invOf_pow A k

private lemma inv_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : c ≠ 0) {A : Matrix n n ℝ} (hA : IsUnit A) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have h1 : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)]
  exact Matrix.inv_eq_right_inv h1

private lemma fromBlocks_diag_zero_posSemidef {n : Type*} [Finite n]
    {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    (fromBlocks D (0 : Matrix n n ℝ) 0 0).PosSemidef := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have hsymm : (fromBlocks D (0 : Matrix n n ℝ) 0 0).IsHermitian :=
    hD.1.fromBlocks isHermitian_zero isHermitian_zero
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  have hdot : star x ⬝ᵥ (fromBlocks D (0 : Matrix n n ℝ) 0 0 *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (D *ᵥ (x ∘ Sum.inl)) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, add_zero]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    simp
  rw [hdot]
  exact hD.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma exists_pos_posSemidef_sub_smul_one_real {m : Type*} [Finite m] [DecidableEq m]
    {S : Matrix m m ℝ} (hS : S.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (S - μ • (1 : Matrix m m ℝ)).PosSemidef := by
  have _ : Fintype m := Fintype.ofFinite m
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ S) continuous_const fun _ ↦ hS
  have hsymm : (S - μ • (1 : Matrix m m ℝ)).IsSymm := hS.isHermitian.isSymm.sub (isSymm_one.smul μ)
  refine ⟨μ, hμ, PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm)
    fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ m)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma fin_ofNat_self (T : ℕ) [NeZero T] : Fin.ofNat T T = 0 := by
  ext; simp

private lemma fin_ofNat_add_one (T : ℕ) [NeZero T] (k : ℕ) :
    Fin.ofNat T (k + 1) = Fin.ofNat T k + 1 := by
  ext
  change (k + 1) % T = (k % T + 1 % T) % T
  rw [Nat.add_mod]

private lemma fin_prod_shift_sub {T : ℕ} [NeZero T] (γ : Fin T → ℝ) (τ : Fin T) :
    (∏ j ∈ Finset.range T, (1 - γ (τ + Fin.ofNat T j))) = ∏ σ : Fin T, (1 - γ σ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ 1 - γ (τ + Fin.ofNat T j)) T]
  have hcongr :
      (∏ j : Fin T, (1 - γ (τ + Fin.ofNat T (j : ℕ)))) = ∏ j : Fin T, (1 - γ (τ + j)) :=
    Fintype.prod_congr _ _ fun j ↦ by simp [Fin.ofNat_eq_cast]
  rw [hcongr]
  exact Fintype.prod_equiv (Equiv.addLeft τ) (fun j ↦ 1 - γ (τ + j)) (fun σ ↦ 1 - γ σ)
    (fun _ ↦ rfl)

private lemma prod_range_shift_succ {T : ℕ} [NeZero T] (γ : Fin T → ℝ) (τ : Fin T) (k : ℕ) :
    (1 - γ τ) * ∏ j ∈ Finset.range k, (1 - γ (τ + 1 + Fin.ofNat T j)) =
      ∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j)) := by
  rw [Finset.prod_range_succ', mul_comm (1 - γ τ)]
  simp only [Fin.ofNat_zero, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fin_ofNat_add_one, ← add_assoc, add_right_comm τ 1 (Fin.ofNat T j)]

private lemma transpose_pow_mul_conj_pow {n : Type*} [Fintype n] [DecidableEq n]
    (F X : Matrix n n ℝ) (k : ℕ) :
    Fᵀ ^ k * (Fᵀ * X * F) * F ^ k = Fᵀ ^ (k + 1) * X * F ^ (k + 1) := by
  rw [pow_succ Fᵀ k, pow_succ' F k]
  simp only [Matrix.mul_assoc]

private lemma stein_quad_eq_conjugate_symm {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix m m ℝ) :
    A⁻¹ * B * S * Bᵀ * A⁻¹ᵀ = (Bᵀ * A⁻¹ᵀ)ᵀ * S * (Bᵀ * A⁻¹ᵀ) := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

end PrivateHelpers

/-! ### Woodbury Riccati identities, Loewner inversion, and inverse invariance -/

section WoodburyAndInvariance

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- **Operator-antitone Loewner inversion**: for real positive-definite matrices `U` and `V`
with `U ≤ V` (`(V - U).PosSemidef`), we have `V⁻¹ ≤ U⁻¹` (`(U⁻¹ - V⁻¹).PosSemidef`). -/
theorem PosDef.inv_sub_inv_posSemidef {U V : Matrix n n ℝ} (hU : U.PosDef) (hV : V.PosDef)
    (hUV : (V - U).PosSemidef) : (U⁻¹ - V⁻¹).PosSemidef := by
  let _ := hU.isUnit.invertible
  let _ := hV.isUnit.invertible
  have hblkU : (fromBlocks U (1 : Matrix n n ℝ) 1 U⁻¹).PosSemidef := by
    have h0 := (PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) U⁻¹ hU).mpr (by
      simpa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self] using PosSemidef.zero)
    simpa only [conjTranspose_one] using h0
  have hblkVU : fromBlocks V (1 : Matrix n n ℝ) 1 U⁻¹ =
      fromBlocks U 1 1 U⁻¹ + fromBlocks (V - U) 0 0 0 := by
    rw [fromBlocks_add, add_sub_cancel]
    simp
  have hblkV : (fromBlocks V (1 : Matrix n n ℝ) 1 U⁻¹).PosSemidef := by
    rw [hblkVU]; exact hblkU.add (fromBlocks_diag_zero_posSemidef hUV)
  have hblkV' : (fromBlocks V (1 : Matrix n n ℝ) 1ᴴ U⁻¹).PosSemidef := by
    simpa only [conjTranspose_one] using hblkV
  have hschur := (PosDef.fromBlocks₁₁ (1 : Matrix n n ℝ) U⁻¹ hV).mp hblkV'
  simpa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using hschur

/-- **Woodbury formula for zero-state Riccati step**: when `P.PosDef` and `R.PosDef`,
`riccatiStep A B 0 R P = Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * A`. -/
theorem riccatiStep_zero_eq_inv_add [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosDef) :
    riccatiStep A B 0 R P = Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * A := by
  let _ := hP.isUnit.invertible
  let _ := hR.isUnit.invertible
  have hW := hP.inv.woodbury_inv_eq_sub hR.inv (Bᵀ : Matrix m n ℝ)
  have hPinv : (P⁻¹)⁻¹ = P := Matrix.inv_inv_of_invertible P
  have hRinv : (R⁻¹)⁻¹ = R := Matrix.inv_inv_of_invertible R
  have hBconj : (Bᵀ)ᴴ = B := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [hPinv, hRinv, hBconj] at hW
  have hW' : (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ =
      P - P * B * (lqrControlHessian B R P)⁻¹ * Bᵀ * P := by
    calc (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹
        = (P⁻¹ + B * (R⁻¹ * Bᵀ))⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P - P * (B * ((R + Bᵀ * (P * B))⁻¹ * (Bᵀ * P))) := by
          simpa only [Matrix.mul_assoc] using hW
      _ = P - P * B * (lqrControlHessian B R P)⁻¹ * Bᵀ * P := by
          simp only [lqrControlHessian_def, Matrix.mul_assoc]
  rw [riccatiStep_def, zero_add, hW']
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **Inverse of zero-state Riccati step**: when `A` is invertible, `P.PosDef`, and `R.PosDef`,
`(riccatiStep A B 0 R P)⁻¹ = A⁻¹ * P⁻¹ * (A⁻¹)ᵀ + A⁻¹ * B * R⁻¹ * Bᵀ * (A⁻¹)ᵀ`. -/
theorem inv_riccatiStep_zero [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : IsUnit A) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosDef) :
    (riccatiStep A B 0 R P)⁻¹ =
      A⁻¹ * P⁻¹ * A⁻¹ᵀ + A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ := by
  have hM : (P⁻¹ + B * R⁻¹ * Bᵀ).PosDef := by
    refine hP.inv.add_posSemidef ?_
    simpa only [transpose_transpose] using posSemidef_transpose_mul_mul_real Bᵀ hR.inv.posSemidef
  rw [riccatiStep_zero_eq_inv_add A B hR hP]
  have hinv : (Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * A)⁻¹ =
      A⁻¹ * (P⁻¹ + B * R⁻¹ * Bᵀ) * A⁻¹ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Aᵀ * (P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * A) * (A⁻¹ * (P⁻¹ + B * R⁻¹ * Bᵀ) * A⁻¹ᵀ)
        = Aᵀ * ((P⁻¹ + B * R⁻¹ * Bᵀ)⁻¹ * ((A * A⁻¹) * (P⁻¹ + B * R⁻¹ * Bᵀ))) * A⁻¹ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * A⁻¹ᵀ := by
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul,
            Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM.isUnit), Matrix.mul_one]
      _ = 1 := by
          rw [← Matrix.transpose_mul,
            Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA), Matrix.transpose_one]
  rw [hinv, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- **Closed-loop factorization of the zero-state Riccati step**:
`riccatiStep A B 0 R P = Aᵀ * P * (A - B * lqrGain A B R P)`. -/
theorem riccatiStep_zero_eq_mul_closedLoop [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    riccatiStep A B 0 R P = Aᵀ * P * (A - B * lqrGain A B R P) := by
  rw [riccatiStep_def, lqrGain_def, zero_add, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- Over $\mathbb{R}$, when `A` is invertible, `(A⁻¹, C)` is observable iff `(A, C)` is
observable. -/
theorem isObservable_inv_iff [Finite p] {A : Matrix n n ℝ} (hA : IsUnit A) (C : Matrix p n ℝ) :
    IsObservable A⁻¹ C ↔ IsObservable A C := by
  have _ : Fintype p := Fintype.ofFinite p
  rw [isObservable_real_iff_pbh, isObservable_real_iff_pbh]
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Ainvℂ : Matrix n n ℂ := A⁻¹.map (algebraMap ℝ ℂ)
  have hmul : Aℂ * Ainvℂ = 1 := by
    have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA)
    simpa [Aℂ, Ainvℂ, map_mul] using congrArg (algebraMap ℝ ℂ).mapMatrix h1
  have hmul' : Ainvℂ * Aℂ = 1 := by
    have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA)
    simpa [Aℂ, Ainvℂ, map_mul] using congrArg (algebraMap ℝ ℂ).mapMatrix h1
  constructor
  · intro h μ v hv hAv
    have hμ : μ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hAv
      have hv0 : v = 0 := by
        have h1 := congrArg (Ainvℂ *ᵥ ·) hAv
        rw [mulVec_mulVec, hmul', one_mulVec, mulVec_zero] at h1
        exact h1
      exact hv hv0
    have hAinv_v : Ainvℂ *ᵥ v = μ⁻¹ • v := by
      have h1 := congrArg (Ainvℂ *ᵥ ·) hAv
      rw [mulVec_mulVec, hmul', one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (μ⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
      exact h2.symm
    exact h μ⁻¹ v hv hAinv_v
  · intro h μ v hv hAinv_v
    have hμ : μ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hAinv_v
      have hv0 : v = 0 := by
        have h1 := congrArg (Aℂ *ᵥ ·) hAinv_v
        rw [mulVec_mulVec, hmul, one_mulVec, mulVec_zero] at h1
        exact h1
      exact hv hv0
    have hAv : Aℂ *ᵥ v = μ⁻¹ • v := by
      have h1 := congrArg (Aℂ *ᵥ ·) hAinv_v
      rw [mulVec_mulVec, hmul, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (μ⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
      exact h2.symm
    exact h μ⁻¹ v hv hAv

/-- Over $\mathbb{R}$, when `A` is invertible, `(A⁻¹, B)` is controllable iff `(A, B)` is
controllable. -/
theorem isControllable_inv_iff [Fintype m] {A : Matrix n n ℝ} (hA : IsUnit A) (B : Matrix n m ℝ) :
    IsControllable A⁻¹ B ↔ IsControllable A B := by
  rw [isControllable_iff_isObservable_transpose_field,
    isControllable_iff_isObservable_transpose_field, Matrix.transpose_nonsing_inv]
  exact isObservable_inv_iff (isUnit_transpose_of_isUnit hA) Bᵀ

end WoodburyAndInvariance

/-! ### Periodic PDARE definitions and inverse-Stein forcing -/

section PeriodicDefinitions

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] {T : ℕ}

/-- A $T$-periodic family `P : Fin T → Matrix n n ℝ` solves the **periodic parametric discrete-time
algebraic Riccati equation (PDARE)** for `(A, B, R, γ)` if each `P τ` is positive definite and
`(1 - γ τ) • P τ = riccatiStep A B 0 R (P (τ + 1))` for all `τ : Fin T`. -/
def IsPeriodicPDARE [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : Fin T → ℝ) (P : Fin T → Matrix n n ℝ) : Prop :=
  (∀ τ : Fin T, (P τ).PosDef) ∧ ∀ τ : Fin T, (1 - γ τ) • P τ = riccatiStep A B 0 R (P (τ + 1))

/-- Definitional equality for `Matrix.IsPeriodicPDARE`. -/
theorem isPeriodicPDARE_def [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : Fin T → ℝ) (P : Fin T → Matrix n n ℝ) :
    IsPeriodicPDARE A B R γ P =
      ((∀ τ : Fin T, (P τ).PosDef) ∧
        ∀ τ : Fin T, (1 - γ τ) • P τ = riccatiStep A B 0 R (P (τ + 1))) := rfl

/-- Characterization of `Matrix.IsPeriodicPDARE`. -/
@[simp, grind =]
lemma isPeriodicPDARE_iff [NeZero T] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {γ : Fin T → ℝ} {P : Fin T → Matrix n n ℝ} :
    IsPeriodicPDARE A B R γ P ↔
      (∀ τ : Fin T, (P τ).PosDef) ∧
        ∀ τ : Fin T, (1 - γ τ) • P τ = riccatiStep A B 0 R (P (τ + 1)) := Iff.rfl

/-- The **periodic inverse-Stein transition matrix**
$M = \sqrt{\prod_\tau (1 - \gamma(\tau))}\; ((A^\top)^{-1})^T$. -/
noncomputable def periodicPDARESteinMat [DecidableEq n] (A : Matrix n n ℝ)
    (γ : Fin T → ℝ) : Matrix n n ℝ :=
  Real.sqrt (∏ τ : Fin T, (1 - γ τ)) • ((Aᵀ)⁻¹ ^ T)

/-- Definitional formula for `Matrix.periodicPDARESteinMat`. -/
theorem periodicPDARESteinMat_def [DecidableEq n] (A : Matrix n n ℝ) (γ : Fin T → ℝ) :
    periodicPDARESteinMat A γ = Real.sqrt (∏ τ : Fin T, (1 - γ τ)) • ((Aᵀ)⁻¹ ^ T) := rfl

/-- The **periodic inverse-Stein forcing matrix** $Q_{\mathrm{per}}(\tau)$ at phase `τ : Fin T`:
$\sum_{k=0}^{T-1} (\prod_{j=0}^k (1 - \gamma(\tau + j))) (A^{-1})^{k+1} B R^{-1} B^\top
((A^{-1})^\top)^{k+1}$. -/
noncomputable def periodicPDARESteinQ [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : Fin T → ℝ) (τ : Fin T) : Matrix n n ℝ :=
  let F : Matrix n n ℝ := (Aᵀ)⁻¹
  let S : Matrix n n ℝ := A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ
  ∑ k ∈ Finset.range T,
    (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j))) • (Fᵀ ^ k * S * F ^ k)

/-- Definitional sum formula for `Matrix.periodicPDARESteinQ`. -/
theorem periodicPDARESteinQ_def [DecidableEq n] [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (γ : Fin T → ℝ) (τ : Fin T) :
    periodicPDARESteinQ A B R γ τ =
      ∑ k ∈ Finset.range T,
        (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j))) •
          ((Aᵀ)⁻¹ᵀ ^ k * (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) * (Aᵀ)⁻¹ ^ k) := rfl

/-- Symmetry of `Matrix.periodicPDARESteinQ` when `R` is symmetric. -/
theorem isSymm_periodicPDARESteinQ [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} (hR : R.IsSymm) (γ : Fin T → ℝ) (τ : Fin T) :
    (periodicPDARESteinQ A B R γ τ).IsSymm := by
  rw [periodicPDARESteinQ_def]
  refine isSymm_sum_real _ _ fun k _ ↦ IsSymm.smul ?_ _
  rw [stein_quad_eq_conjugate_symm A B R⁻¹, ← transpose_pow]
  exact isSymm_transpose_mul_mul_real ((Aᵀ)⁻¹ ^ k) (isSymm_transpose_mul_mul_real _ hR.inv)

/-- Positive semidefiniteness of `Matrix.periodicPDARESteinQ` when `R.PosDef` and `γ < 1`. -/
theorem posSemidef_periodicPDARESteinQ [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} (hR : R.PosDef) {γ : Fin T → ℝ}
    (hγ : ∀ σ : Fin T, γ σ < 1) (τ : Fin T) :
    (periodicPDARESteinQ A B R γ τ).PosSemidef := by
  rw [periodicPDARESteinQ_def]
  refine posSemidef_sum (Finset.range T) fun k _ ↦ PosSemidef.smul ?_ ?_
  · rw [stein_quad_eq_conjugate_symm A B R⁻¹, ← transpose_pow]
    exact posSemidef_transpose_mul_mul_real ((Aᵀ)⁻¹ ^ k)
      (posSemidef_transpose_mul_mul_real _ hR.inv.posSemidef)
  · exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hγ _).le

/-- Canonical candidate periodic PDARE solution `P τ = (steinSeries M (Q_per τ))⁻¹`. -/
noncomputable def periodicPDARESolution [DecidableEq n] [NeZero T] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : Fin T → ℝ) (τ : Fin T) : Matrix n n ℝ :=
  (steinSeries (periodicPDARESteinMat A γ) (periodicPDARESteinQ A B R γ τ))⁻¹

/-- Definitional inverse-Stein formula for `Matrix.periodicPDARESolution`. -/
theorem periodicPDARESolution_def [DecidableEq n] [NeZero T] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (γ : Fin T → ℝ) (τ : Fin T) :
    periodicPDARESolution A B R γ τ =
      (steinSeries (periodicPDARESteinMat A γ) (periodicPDARESteinQ A B R γ τ))⁻¹ := rfl

end PeriodicDefinitions

/-! ### Existence, uniqueness, and spectral criterion for periodic PDAREs -/

section PeriodicExistenceUniqueness

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {T : ℕ} [NeZero T]

/-- One-step inverse recurrence along any positive-definite periodic PDARE solution `P` when
`A` is invertible, `R.PosDef`, and `γ < 1`. -/
theorem inv_eq_of_isPeriodicPDARE {A : Matrix n n ℝ} (hA : IsUnit A) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef) {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1)
    {P : Fin T → Matrix n n ℝ} (hP : IsPeriodicPDARE A B R γ P) (τ : Fin T) :
    (P τ)⁻¹ =
      (1 - γ τ) • ((Aᵀ)⁻¹ᵀ * (P (τ + 1))⁻¹ * (Aᵀ)⁻¹ + A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) := by
  obtain ⟨hP_pos, hP_eq⟩ := isPeriodicPDARE_iff.mp hP
  have hτ_pos : 0 < 1 - γ τ := sub_pos.mpr (hγ τ)
  have hinv : ((1 - γ τ) • P τ)⁻¹ = (1 - γ τ)⁻¹ • (P τ)⁻¹ :=
    inv_smul_of_isUnit hτ_pos.ne' (hP_pos τ).isUnit
  have hrhs := congrArg (fun M : Matrix n n ℝ ↦ M⁻¹) (hP_eq τ)
  rw [hinv, inv_riccatiStep_zero hA B hR (hP_pos (τ + 1))] at hrhs
  have hATinvT : (Aᵀ)⁻¹ᵀ = A⁻¹ := by rw [← Matrix.transpose_nonsing_inv, transpose_transpose]
  have hmul := congrArg ((1 - γ τ) • ·) hrhs
  rw [smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul] at hmul
  simpa only [hATinvT, Matrix.transpose_nonsing_inv, Matrix.mul_assoc] using hmul

private lemma periodicPDARE_unroll {A : Matrix n n ℝ} {γ : Fin T → ℝ} {S : Matrix n n ℝ}
    {W : Fin T → Matrix n n ℝ}
    (hstep : ∀ σ : Fin T, W σ = (1 - γ σ) • ((Aᵀ)⁻¹ᵀ * W (σ + 1) * (Aᵀ)⁻¹ + S))
    (k : ℕ) (τ : Fin T) :
    W τ =
      (∏ j ∈ Finset.range k, (1 - γ (τ + Fin.ofNat T j))) •
        ((Aᵀ)⁻¹ᵀ ^ k * W (τ + Fin.ofNat T k) * (Aᵀ)⁻¹ ^ k) +
      ∑ r ∈ Finset.range k, (∏ j ∈ Finset.range (r + 1), (1 - γ (τ + Fin.ofNat T j))) •
        ((Aᵀ)⁻¹ᵀ ^ r * S * (Aᵀ)⁻¹ ^ r) := by
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  induction k with
  | zero => simp
  | succ k ih =>
    let p_k : ℝ := ∏ j ∈ Finset.range k, (1 - γ (τ + Fin.ofNat T j))
    let c_k : ℝ := 1 - γ (τ + Fin.ofNat T k)
    have hp_eq : p_k * c_k = ∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j)) := by
      dsimp only [p_k, c_k]; rw [Finset.prod_range_succ]
    have hstep_k : W (τ + Fin.ofNat T k) =
        c_k • (Fᵀ * W (τ + Fin.ofNat T (k + 1)) * F + S) := by
      rw [fin_ofNat_add_one, ← add_assoc]
      exact hstep (τ + Fin.ofNat T k)
    have hstep_rewrite :
        p_k • (Fᵀ ^ k * (c_k • (Fᵀ * W (τ + Fin.ofNat T (k + 1)) * F + S)) * F ^ k) =
          (p_k * c_k) • (Fᵀ ^ (k + 1) * W (τ + Fin.ofNat T (k + 1)) * F ^ (k + 1)) +
            (p_k * c_k) • (Fᵀ ^ k * S * F ^ k) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_add, Matrix.add_mul, smul_add,
        transpose_pow_mul_conj_pow F (W (τ + Fin.ofNat T (k + 1))) k]
    rw [ih, hstep_k]
    change p_k • (Fᵀ ^ k * (c_k • (Fᵀ * W (τ + Fin.ofNat T (k + 1)) * F + S)) * F ^ k) + _ = _
    rw [hstep_rewrite, hp_eq, Finset.sum_range_succ]
    abel

/-- Every positive-definite periodic PDARE solution `P` yields inverses `W τ = (P τ)⁻¹` solving
`steinLinearMap (periodicPDARESteinMat A γ) (P τ)⁻¹ = periodicPDARESteinQ A B R γ τ`. -/
theorem steinLinearMap_inv_of_isPeriodicPDARE {A : Matrix n n ℝ} (hA : IsUnit A)
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} (hR : R.PosDef) {γ : Fin T → ℝ}
    (hγ : ∀ σ : Fin T, γ σ < 1) {P : Fin T → Matrix n n ℝ}
    (hP : IsPeriodicPDARE A B R γ P) (τ : Fin T) :
    steinLinearMap (periodicPDARESteinMat A γ) (P τ)⁻¹ = periodicPDARESteinQ A B R γ τ := by
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  set S : Matrix n n ℝ := A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ
  have hstep : ∀ σ : Fin T,
      (P σ)⁻¹ = (1 - γ σ) • (Fᵀ * (P (σ + 1))⁻¹ * F + S) := fun σ ↦ by
    simpa only [F, S, Matrix.mul_assoc] using inv_eq_of_isPeriodicPDARE hA B hR hγ hP σ
  have hunroll := periodicPDARE_unroll hstep T τ
  rw [fin_ofNat_self, add_zero, fin_prod_shift_sub] at hunroll
  rw [steinLinearMap_apply, periodicPDARESteinMat_def, periodicPDARESteinQ_def]
  have hprodC : 0 ≤ ∏ σ : Fin T, (1 - γ σ) := Finset.prod_nonneg fun σ _ ↦ sub_nonneg.mpr (hγ σ).le
  have hM : (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) • F ^ T)ᵀ * (P τ)⁻¹ *
        (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) • F ^ T) =
      (∏ σ : Fin T, (1 - γ σ)) • (Fᵀ ^ T * (P τ)⁻¹ * F ^ T) := by
    simp only [transpose_smul, transpose_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hprodC, Matrix.mul_assoc]
  rw [hM]
  conv_lhs => lhs; rw [hunroll]
  dsimp only [F, S]
  exact add_sub_cancel_left _ _

omit [NeZero T] in
private lemma complex_mul_periodicPDARESteinMat {A : Matrix n n ℝ} (hA : IsUnit A)
    (γ : Fin T → ℝ) :
    let X : Matrix n n ℂ := ((A ^ T).map Complex.ofRealHom)ᵀ
    let Y : Matrix n n ℂ := (periodicPDARESteinMat A γ).map Complex.ofRealHom
    X * Y = (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) • 1 ∧
      Y * X = (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) • 1 := by
  intro X Y
  have hFT : (Aᵀ) ^ T * (Aᵀ)⁻¹ ^ T = 1 := by
    rw [← inv_pow_of_isUnit (isUnit_transpose_of_isUnit hA) T,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
        ((isUnit_transpose_of_isUnit hA).pow T))]
  have hFT' : (Aᵀ)⁻¹ ^ T * (Aᵀ) ^ T = 1 := by
    rw [← inv_pow_of_isUnit (isUnit_transpose_of_isUnit hA) T,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
        ((isUnit_transpose_of_isUnit hA).pow T))]
  have hXeq : X = ((Aᵀ) ^ T).map Complex.ofRealHom := by
    dsimp only [X]; rw [← transpose_pow]; rfl
  have hYeq : Y =
      (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) • (((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom) := by
    ext i j; simp [Y, periodicPDARESteinMat_def]
  constructor
  · rw [hXeq, hYeq, Matrix.mul_smul]
    have hmap : ((Aᵀ) ^ T).map Complex.ofRealHom * ((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom = 1 := by
      simpa [map_mul] using congrArg Complex.ofRealHom.mapMatrix hFT
    rw [hmap]
  · rw [hXeq, hYeq, Matrix.smul_mul]
    have hmap : ((Aᵀ)⁻¹ ^ T).map Complex.ofRealHom * ((Aᵀ) ^ T).map Complex.ofRealHom = 1 := by
      simpa [map_mul] using congrArg Complex.ofRealHom.mapMatrix hFT'
    rw [hmap]

omit [NeZero T] in
/-- Spectral equivalence for `Matrix.periodicPDARESteinMat`: `periodicPDARESteinMat A γ` is
Schur stable if and only if every eigenvalue `ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom)`
satisfies `∏ τ, (1 - γ τ) < ‖ν‖ ^ 2`. -/
theorem isSchurStable_periodicPDARESteinMat_iff_spectrum {A : Matrix n n ℝ} (hA : IsUnit A)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) :
    (periodicPDARESteinMat A γ).IsSchurStable ↔
      ∀ ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom),
        ∏ σ : Fin T, (1 - γ σ) < ‖ν‖ ^ 2 := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  have hprodC_pos : 0 < ∏ σ : Fin T, (1 - γ σ) := Finset.prod_pos fun σ _ ↦ sub_pos.mpr (hγ σ)
  have hsqrt_pos : 0 < Real.sqrt (∏ σ : Fin T, (1 - γ σ)) := Real.sqrt_pos.mpr hprodC_pos
  have hsqrt_ne : (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  set X : Matrix n n ℂ := ((A ^ T).map Complex.ofRealHom)ᵀ
  set Y : Matrix n n ℂ := (periodicPDARESteinMat A γ).map Complex.ofRealHom
  obtain ⟨hXY, hYX⟩ := complex_mul_periodicPDARESteinMat hA γ
  have hspecT : spectrum ℂ ((A ^ T).map Complex.ofRealHom) = spectrum ℂ X := by
    dsimp only [X]; exact (Matrix.spectrum_transpose _).symm
  rw [hspecT]
  constructor
  · intro h ν hν
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν
    obtain ⟨v, hv_ne, hXv⟩ := hν
    have hν_ne : ν ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hXv
      have hv0 : v = 0 := by
        have h1 := congrArg (Y *ᵥ ·) hXv
        rw [mulVec_mulVec, hYX, smul_mulVec, one_mulVec, mulVec_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hsqrt_ne
      exact hv_ne hv0
    have hYv : Y *ᵥ v = ((Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) / ν) • v := by
      have h1 := congrArg (Y *ᵥ ·) hXv
      rw [mulVec_mulVec, hYX, smul_mulVec, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (ν⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hν_ne, one_smul] at h2
      rw [← h2, div_eq_mul_inv, mul_comm]
    have hμ_lt : ‖(Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) / ν‖ < 1 :=
      h _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hYv⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_lt_one (norm_pos_iff.mpr hν_ne)] at hμ_lt
    calc ∏ σ : Fin T, (1 - γ σ)
        = (Real.sqrt (∏ σ : Fin T, (1 - γ σ))) ^ 2 := (Real.sq_sqrt hprodC_pos.le).symm
      _ < ‖ν‖ ^ 2 := by nlinarith [hsqrt_pos, hμ_lt]
  · intro h μ hμ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv_ne, hYv⟩ := hμ
    have hμ_ne : μ ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hYv
      have hv0 : v = 0 := by
        have h1 := congrArg (X *ᵥ ·) hYv
        rw [mulVec_mulVec, hXY, smul_mulVec, one_mulVec, mulVec_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hsqrt_ne
      exact hv_ne hv0
    have hXv : X *ᵥ v = ((Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) / μ) • v := by
      have h1 := congrArg (X *ᵥ ·) hYv
      rw [mulVec_mulVec, hXY, smul_mulVec, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (μ⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h2
      rw [← h2, div_eq_mul_inv, mul_comm]
    have hlt := h _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hXv⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, div_pow,
      Real.sq_sqrt hprodC_pos.le] at hlt
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    have hsq_lt : ‖μ‖ ^ 2 < 1 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hμ_pos)] at hlt
      exact lt_of_mul_lt_mul_left (by simpa [mul_one] using hlt) hprodC_pos.le
    nlinarith [norm_nonneg μ]

/-- Spectral equivalence in terms of eigenvalues of `A`: `periodicPDARESteinMat A γ` is Schur
stable if and only if every `lam ∈ spectrum ℂ (A.map Complex.ofRealHom)` satisfies
`∏ τ, (1 - γ τ) < ‖lam‖ ^ (2 * T)`. -/
theorem isSchurStable_periodicPDARESteinMat_iff_spectrum_base {A : Matrix n n ℝ} (hA : IsUnit A)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) :
    (periodicPDARESteinMat A γ).IsSchurStable ↔
      ∀ lam ∈ spectrum ℂ (A.map Complex.ofRealHom),
        ∏ σ : Fin T, (1 - γ σ) < ‖lam‖ ^ (2 * T) := by
  rw [isSchurStable_periodicPDARESteinMat_iff_spectrum hA hγ]
  have hpow : (A ^ T).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ T :=
    map_pow Complex.ofRealHom.mapMatrix A T
  rw [hpow, spectrum.map_pow_of_pos (𝕜 := ℂ) (A.map Complex.ofRealHom) (NeZero.pos T)]
  constructor
  · intro h lam hlam
    have hlt := h (lam ^ T) ⟨lam, hlam, rfl⟩
    simpa only [norm_pow, ← pow_mul, mul_comm T 2] using hlt
  · rintro h ν ⟨lam, hlam, rfl⟩
    have hlt := h lam hlam
    simpa only [norm_pow, ← pow_mul, mul_comm 2 T] using hlt

private noncomputable def periodicPDAREStackC (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (γ : Fin T → ℝ) (μ : ℝ) (τ : Fin T) : Matrix (Fin T × m) n ℝ :=
  Matrix.of fun p j ↦
    Real.sqrt (μ * ∏ r ∈ Finset.range (p.1.1 + 1), (1 - γ (τ + Fin.ofNat T r))) *
      (Bᵀ * (Aᵀ)⁻¹ ^ (p.1.1 + 1)) p.2 j

private lemma posSemidef_periodicPDARESteinQ_sub_stack (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) {μ : ℝ} (hμ : 0 < μ)
    (hRμ : (R⁻¹ - μ • (1 : Matrix m m ℝ)).PosSemidef) (τ : Fin T) :
    (periodicPDARESteinQ A B R γ τ -
      (periodicPDAREStackC A B γ μ τ)ᵀ * periodicPDAREStackC A B γ μ τ).PosSemidef := by
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  have hCTC : (periodicPDAREStackC A B γ μ τ)ᵀ * periodicPDAREStackC A B γ μ τ =
      ∑ k ∈ Finset.range T,
        (∏ r ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T r))) •
          (Fᵀ ^ k * (A⁻¹ * B * (μ • (1 : Matrix m m ℝ)) * Bᵀ * A⁻¹ᵀ) * F ^ k) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply a b,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ((∏ r ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T r))) •
          (Fᵀ ^ k * (A⁻¹ * B * (μ • (1 : Matrix m m ℝ)) * Bᵀ * A⁻¹ᵀ) * F ^ k)) a b) T]
    refine Fintype.sum_congr _ _ fun k ↦ ?_
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r)) :=
      Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hγ _).le
    have hsqrt_sq : Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) *
        Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) =
        μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r)) :=
      Real.mul_self_sqrt (mul_nonneg hμ.le hprod_nn)
    have hmat : (Bᵀ * F ^ (k.1 + 1))ᵀ * (Bᵀ * F ^ (k.1 + 1)) =
        Fᵀ ^ k.1 * (A⁻¹ * B * (1 : Matrix m m ℝ) * Bᵀ * A⁻¹ᵀ) * F ^ k.1 := by
      have hFT : Fᵀ = A⁻¹ := by
        dsimp only [F]
        rw [← Matrix.transpose_nonsing_inv, transpose_transpose]
      have hF : F = A⁻¹ᵀ := by
        dsimp only [F]
        rw [← Matrix.transpose_nonsing_inv]
      have hL : (Bᵀ * (F * F ^ k.1))ᵀ = Fᵀ ^ k.1 * (A⁻¹ * B) := by
        rw [transpose_mul, transpose_mul, transpose_transpose, ← transpose_pow, hFT,
          Matrix.mul_assoc]
      have hR_mul : Bᵀ * (F * F ^ k.1) = (Bᵀ * A⁻¹ᵀ) * F ^ k.1 := by
        rw [← Matrix.mul_assoc]; congr 1; rw [hF]
      rw [pow_succ' F k.1, hL, hR_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have hquad : (∑ i : m, (Bᵀ * F ^ (k.1 + 1)) i a * (Bᵀ * F ^ (k.1 + 1)) i b) =
        (Fᵀ ^ k.1 * (A⁻¹ * B * (1 : Matrix m m ℝ) * Bᵀ * A⁻¹ᵀ) * F ^ k.1) a b := by
      have hab := congrFun (congrFun hmat a) b
      simpa only [Matrix.mul_apply, transpose_apply] using hab
    calc ∑ i : m,
          (periodicPDAREStackC A B γ μ τ)ᵀ a (k, i) *
            periodicPDAREStackC A B γ μ τ (k, i) b
        = (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) *
            ∑ i : m, (Bᵀ * F ^ (k.1 + 1)) i a * (Bᵀ * F ^ (k.1 + 1)) i b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [transpose_apply, periodicPDAREStackC, Matrix.of_apply]
          change (Real.sqrt _ * (Bᵀ * F ^ (k.1 + 1)) i a) *
              (Real.sqrt _ * (Bᵀ * F ^ (k.1 + 1)) i b) = _
          rw [mul_mul_mul_comm, hsqrt_sq]
      _ = ((∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) •
            (Fᵀ ^ k.1 * (A⁻¹ * B * (μ • (1 : Matrix m m ℝ)) * Bᵀ * A⁻¹ᵀ) * F ^ k.1)) a b := by
          simp only [Matrix.smul_apply, smul_eq_mul, hquad, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
          ring
  rw [periodicPDARESteinQ_def, hCTC, ← Finset.sum_sub_distrib]
  refine posSemidef_sum (Finset.range T) fun k _ ↦ ?_
  have hconj_M : ∀ S : Matrix m m ℝ,
      Fᵀ ^ k * (A⁻¹ * B * S * Bᵀ * A⁻¹ᵀ) * F ^ k =
        (Bᵀ * A⁻¹ᵀ * F ^ k)ᵀ * S * (Bᵀ * A⁻¹ᵀ * F ^ k) := fun S ↦ by
    simp only [transpose_mul, transpose_transpose, ← transpose_pow, Matrix.mul_assoc]
  have hdiff :
      (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j))) •
          (Fᵀ ^ k * (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) * F ^ k) -
        (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j))) •
          (Fᵀ ^ k * (A⁻¹ * B * (μ • (1 : Matrix m m ℝ)) * Bᵀ * A⁻¹ᵀ) * F ^ k) =
      (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + Fin.ofNat T j))) •
        ((Bᵀ * A⁻¹ᵀ * F ^ k)ᵀ * (R⁻¹ - μ • (1 : Matrix m m ℝ)) * (Bᵀ * A⁻¹ᵀ * F ^ k)) := by
    rw [← smul_sub, hconj_M R⁻¹, hconj_M (μ • 1)]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact PosSemidef.smul (posSemidef_transpose_mul_mul_real _ hRμ)
    (Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (hγ _).le)

omit [DecidableEq m] in
private lemma isObservable_periodicPDAREStackC {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1)
    {μ : ℝ} (hμ : 0 < μ) (τ : Fin T) :
    IsObservable (periodicPDARESteinMat A γ) (periodicPDAREStackC A B γ μ τ) := by
  have hobsF : IsObservable (Aᵀ)⁻¹ Bᵀ :=
    (isObservable_inv_iff (isUnit_transpose_of_isUnit hA) Bᵀ).mpr
      (isControllable_iff_isObservable_transpose_field.mp hctrl)
  rw [isObservable_real_iff_pbh]
  intro α v hv hMv hCv
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  have hprodC_pos : 0 < ∏ σ : Fin T, (1 - γ σ) := Finset.prod_pos fun σ _ ↦ sub_pos.mpr (hγ σ)
  have hsqrt_ne : (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hprodC_pos).ne'
  let Fℂ : Matrix n n ℂ := F.map (algebraMap ℝ ℂ)
  let BTℂ : Matrix m n ℂ := Bᵀ.map (algebraMap ℝ ℂ)
  have hFTv : (Fℂ ^ T) *ᵥ v = (α / (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ)) • v := by
    have hmapM : (periodicPDARESteinMat A γ).map (algebraMap ℝ ℂ) =
        (Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ) • (Fℂ ^ T) := by
      have hpow : (F ^ T).map (algebraMap ℝ ℂ) = Fℂ ^ T :=
        map_pow (algebraMap ℝ ℂ).mapMatrix F T
      rw [← hpow, periodicPDARESteinMat_def]
      ext i j; simp [F]
    change (periodicPDARESteinMat A γ).map (algebraMap ℝ ℂ) *ᵥ v = α • v at hMv
    rw [hmapM, smul_mulVec] at hMv
    have h2 := congrArg ((Real.sqrt (∏ σ : Fin T, (1 - γ σ)) : ℂ)⁻¹ • ·) hMv
    simp only [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at h2
    rw [h2, div_eq_mul_inv, mul_comm]
  have hCzero : ∀ k : Fin T, (BTℂ * Fℂ ^ (k.1 + 1)) *ᵥ v = 0 := by
    intro k
    have hscale_pos :
        0 < Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) :=
      Real.sqrt_pos.mpr (mul_pos hμ (Finset.prod_pos fun r _ ↦ sub_pos.mpr (hγ _)))
    have hscale_ne :
        (Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hscale_pos.ne'
    ext i
    have hi := congrFun hCv (k, i)
    have hpow_eq : (Bᵀ * F ^ (k.1 + 1)).map (algebraMap ℝ ℂ) = BTℂ * Fℂ ^ (k.1 + 1) := by
      have hp : (F ^ (k.1 + 1)).map (algebraMap ℝ ℂ) = Fℂ ^ (k.1 + 1) := by
        simpa only [RingHom.mapMatrix_apply] using map_pow (algebraMap ℝ ℂ).mapMatrix F (k.1 + 1)
      ext r c
      simp only [map_apply, Matrix.mul_apply, map_sum, map_mul, BTℂ]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hrs := congrFun (congrFun hp s) c
      simp only [map_apply] at hrs
      rw [hrs]
    have hrow : ((periodicPDAREStackC A B γ μ τ).map (algebraMap ℝ ℂ) *ᵥ v) (k, i) =
        (Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1), (1 - γ (τ + Fin.ofNat T r))) : ℂ) *
          ((BTℂ * Fℂ ^ (k.1 + 1)) *ᵥ v) i := by
      simp only [mulVec, dotProduct, map_apply, periodicPDAREStackC, Matrix.of_apply, map_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjk := congrFun (congrFun hpow_eq i) j
      simp only [map_apply] at hjk
      dsimp only [F] at hjk ⊢
      simp only [← hjk]
      change ((Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1),
          (1 - γ (τ + Fin.ofNat T r))) : ℂ) *
          ((algebraMap ℝ ℂ) ((Bᵀ * (Aᵀ)⁻¹ ^ (k.1 + 1)) i j))) * v j =
        (Real.sqrt (μ * ∏ r ∈ Finset.range (k.1 + 1),
          (1 - γ (τ + Fin.ofNat T r))) : ℂ) *
          ((algebraMap ℝ ℂ) ((Bᵀ * (Aᵀ)⁻¹ ^ (k.1 + 1)) i j) * v j)
      ring
    change ((periodicPDAREStackC A B γ μ τ).map (algebraMap ℝ ℂ) *ᵥ v) (k, i) = 0 at hi
    rw [hrow] at hi
    exact (mul_eq_zero.mp hi).resolve_left hscale_ne
  have hHall : ∀ r : ℕ, (BTℂ * Fℂ ^ (r + 1)) *ᵥ v = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      by_cases hr : r < T
      · exact hCzero ⟨r, hr⟩
      · have hTpos : 0 < T := NeZero.pos T
        have hstep_eq : r + 1 = (r - T + 1) + T := by omega
        rw [hstep_eq, pow_add, ← Matrix.mul_assoc, ← mulVec_mulVec, hFTv, mulVec_smul,
          ih (r - T) (by omega), smul_zero]
  let w : n → ℂ := Fℂ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hFA : (Aᵀ.map (algebraMap ℝ ℂ)) * Fℂ = 1 := by
      have h1 : Aᵀ * (Aᵀ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_transpose_of_isUnit hA))
      simpa [Fℂ, F, map_mul] using congrArg (algebraMap ℝ ℂ).mapMatrix h1
    have hv0 : v = 0 := by
      have h1 := congrArg (Aᵀ.map (algebraMap ℝ ℂ) *ᵥ ·) hw0
      dsimp only [w] at h1
      rw [mulVec_mulVec, hFA, one_mulVec, mulVec_zero] at h1
      exact h1
    exact hv hv0
  have hobsℂ : IsObservable Fℂ BTℂ :=
    (isObservable_map_iff (algebraMap ℝ ℂ) F Bᵀ).mpr hobsF
  have hw0 : w = 0 := (isObservable_iff_forall_eq_zero.mp hobsℂ) w fun r ↦ by
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact hHall r
  exact hw_ne hw0

private lemma steinLinearMap_periodicPDARE_step_shift (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1)
    {W : Fin T → Matrix n n ℝ}
    (hW : ∀ σ : Fin T, steinLinearMap (periodicPDARESteinMat A γ) (W σ) =
      periodicPDARESteinQ A B R γ σ) (τ : Fin T) :
    steinLinearMap (periodicPDARESteinMat A γ)
      ((1 - γ τ) • ((Aᵀ)⁻¹ᵀ * W (τ + 1) * (Aᵀ)⁻¹ + A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ)) =
      periodicPDARESteinQ A B R γ τ := by
  set F : Matrix n n ℝ := (Aᵀ)⁻¹
  set S : Matrix n n ℝ := A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ
  set M : Matrix n n ℝ := periodicPDARESteinMat A γ
  have hprodC : 0 ≤ ∏ σ : Fin T, (1 - γ σ) := Finset.prod_nonneg fun σ _ ↦ sub_nonneg.mpr (hγ σ).le
  have hFM : F * M = M * F := by
    simp only [M, periodicPDARESteinMat_def, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact (pow_mul_comm' F T).symm
  have hFTMT : Mᵀ * Fᵀ = Fᵀ * Mᵀ := by
    have ht := congrArg Matrix.transpose hFM
    simpa [transpose_mul] using ht
  have hcongr_M : ∀ X : Matrix n n ℝ,
      steinLinearMap M (Fᵀ * X * F) = Fᵀ * steinLinearMap M X * F := fun X ↦ by
    simp only [steinLinearMap_apply, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc Mᵀ * (Fᵀ * X * F) * M
        = (Mᵀ * Fᵀ) * X * (F * M) := by simp only [Matrix.mul_assoc]
      _ = (Fᵀ * Mᵀ) * X * (M * F) := by rw [hFTMT, hFM]
      _ = Fᵀ * (Mᵀ * X * M) * F := by simp only [Matrix.mul_assoc]
  have hstep_S : steinLinearMap M S = S - (∏ σ : Fin T, (1 - γ σ)) • (Fᵀ ^ T * S * F ^ T) := by
    rw [steinLinearMap_apply]
    congr 1
    simp only [M, F, periodicPDARESteinMat_def, transpose_smul, transpose_pow,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hprodC]
  rw [map_smul, map_add, hcongr_M, hW (τ + 1), hstep_S, smul_add, smul_sub,
    periodicPDARESteinQ_def, periodicPDARESteinQ_def]
  have hshift :
      (1 - γ τ) • (Fᵀ * (∑ k ∈ Finset.range T,
          (∏ j ∈ Finset.range (k + 1), (1 - γ (τ + 1 + Fin.ofNat T j))) •
            (Fᵀ ^ k * S * F ^ k)) * F) =
        ∑ r ∈ Finset.range T,
          (∏ j ∈ Finset.range (r + 2), (1 - γ (τ + Fin.ofNat T j))) •
            (Fᵀ ^ (r + 1) * S * F ^ (r + 1)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconj_step : Fᵀ * (Fᵀ ^ k * S * F ^ k) * F = Fᵀ ^ (k + 1) * S * F ^ (k + 1) := by
      rw [pow_succ' Fᵀ k, pow_succ F k]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, prod_range_shift_succ γ τ (k + 1), hconj_step]
  rw [hshift]
  set f : ℕ → Matrix n n ℝ := fun r ↦
    (∏ j ∈ Finset.range (r + 1), (1 - γ (τ + Fin.ofNat T j))) • (Fᵀ ^ r * S * F ^ r)
  have hsplit1 : ∑ r ∈ Finset.range (T + 1), f r = (∑ r ∈ Finset.range T, f r) + f T :=
    Finset.sum_range_succ f T
  have hsplit2 : ∑ r ∈ Finset.range (T + 1), f r =
      (∑ k ∈ Finset.range T, f (k + 1)) + f 0 := by
    rw [Finset.sum_range_succ', add_comm]
  have hf0 : f 0 = (1 - γ τ) • S := by simp [f]
  have hfT : f T = (1 - γ τ) • ((∏ σ : Fin T, (1 - γ σ)) • (Fᵀ ^ T * S * F ^ T)) := by
    dsimp only [f]
    rw [Finset.prod_range_succ, fin_ofNat_self, add_zero, fin_prod_shift_sub, smul_smul, mul_comm]
  have hsum_eq : (∑ k ∈ Finset.range T, f (k + 1)) + (1 - γ τ) • S -
      (1 - γ τ) • ((∏ σ : Fin T, (1 - γ σ)) • (Fᵀ ^ T * S * F ^ T)) =
      ∑ r ∈ Finset.range T, f r := by
    rw [← hf0, ← hfT, ← hsplit2, hsplit1, add_sub_cancel_right]
  dsimp only [F, S] at hsum_eq ⊢
  calc (∑ r ∈ Finset.range T, f (r + 1)) +
        ((1 - γ τ) • (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) -
          (1 - γ τ) • ((∏ σ : Fin T, (1 - γ σ)) • ((Aᵀ)⁻¹ᵀ ^ T * (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) *
            (Aᵀ)⁻¹ ^ T)))
      = (∑ k ∈ Finset.range T, f (k + 1)) + (1 - γ τ) • (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) -
          (1 - γ τ) • ((∏ σ : Fin T, (1 - γ σ)) • ((Aᵀ)⁻¹ᵀ ^ T * (A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) *
            (Aᵀ)⁻¹ ^ T)) := by abel
    _ = ∑ r ∈ Finset.range T, f r := hsum_eq

/-- Whenever a positive-definite periodic PDARE solution exists under invertibility and
controllability, `Matrix.periodicPDARESteinMat A γ` is Schur stable. -/
theorem isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) {P : Fin T → Matrix n n ℝ}
    (hP : IsPeriodicPDARE A B R γ P) :
    (periodicPDARESteinMat A γ).IsSchurStable := by
  obtain ⟨hP_pos, _⟩ := isPeriodicPDARE_iff.mp hP
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one_real hR.inv
  exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable (hP_pos 0).inv.posSemidef
    (by
      rw [steinLinearMap_inv_of_isPeriodicPDARE hA B hR hγ hP 0]
      exact posSemidef_periodicPDARESteinQ_sub_stack A B hγ hμ_pos hRμ 0)
    (isObservable_periodicPDAREStackC hA hctrl hγ hμ_pos 0).isDetectable

/-- **Existence theorem for periodic PDAREs**: when `A` is invertible, `(A, B)` is controllable,
`R.PosDef`, `γ < 1`, and every `ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom)` satisfies
`∏ τ, (1 - γ τ) < ‖ν‖ ^ 2`, `Matrix.periodicPDARESolution` solves `IsPeriodicPDARE`. -/
theorem isPeriodicPDARE_periodicPDARESolution {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1)
    (hspec : ∀ ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom),
      ∏ σ : Fin T, (1 - γ σ) < ‖ν‖ ^ 2) :
    IsPeriodicPDARE A B R γ (periodicPDARESolution A B R γ) := by
  have hM : (periodicPDARESteinMat A γ).IsSchurStable :=
    (isSchurStable_periodicPDARESteinMat_iff_spectrum hA hγ).mpr hspec
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one_real hR.inv
  let W : Fin T → Matrix n n ℝ := fun τ ↦
    steinSeries (periodicPDARESteinMat A γ) (periodicPDARESteinQ A B R γ τ)
  have hW_stein : ∀ τ : Fin T,
      steinLinearMap (periodicPDARESteinMat A γ) (W τ) = periodicPDARESteinQ A B R γ τ :=
    fun τ ↦ hM.steinLinearMap_steinSeries (periodicPDARESteinQ A B R γ τ)
  have hW_pos : ∀ τ : Fin T, (W τ).PosDef := fun τ ↦
    posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable hM
      (hM.posSemidef_steinSeries (posSemidef_periodicPDARESteinQ A B hR hγ τ))
      (by
        rw [hW_stein τ]
        exact posSemidef_periodicPDARESteinQ_sub_stack A B hγ hμ_pos hRμ τ)
      (isObservable_periodicPDAREStackC hA hctrl hγ hμ_pos τ)
  refine isPeriodicPDARE_iff.mpr ⟨fun τ ↦ (hW_pos τ).inv, fun τ ↦ ?_⟩
  have hW_step :
      W τ = (1 - γ τ) • ((Aᵀ)⁻¹ᵀ * W (τ + 1) * (Aᵀ)⁻¹ + A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ) :=
    (hM.eq_steinSeries_of_steinLinearMap_eq
      (steinLinearMap_periodicPDARE_step_shift A B R hγ hW_stein τ)).symm
  have hτ_pos : 0 < 1 - γ τ := sub_pos.mpr (hγ τ)
  have hP_pos : (periodicPDARESolution A B R γ (τ + 1)).PosDef := (hW_pos (τ + 1)).inv
  have hW_eq_inv :
      (Aᵀ)⁻¹ᵀ * W (τ + 1) * (Aᵀ)⁻¹ + A⁻¹ * B * R⁻¹ * Bᵀ * A⁻¹ᵀ =
        (riccatiStep A B 0 R (periodicPDARESolution A B R γ (τ + 1)))⁻¹ := by
    let _ := (hW_pos (τ + 1)).isUnit.invertible
    have hATinvT : (Aᵀ)⁻¹ᵀ = A⁻¹ := by rw [← Matrix.transpose_nonsing_inv, transpose_transpose]
    rw [inv_riccatiStep_zero hA B hR hP_pos, periodicPDARESolution_def,
      Matrix.inv_inv_of_invertible, hATinvT, Matrix.transpose_nonsing_inv]
  rw [hW_eq_inv] at hW_step
  have hricc_pos : (riccatiStep A B 0 R (periodicPDARESolution A B R γ (τ + 1))).PosDef := by
    rw [riccatiStep_zero_eq_inv_add A B hR hP_pos]
    have hM_pd :
        ((periodicPDARESolution A B R γ (τ + 1))⁻¹ + B * R⁻¹ * Bᵀ).PosDef := by
      refine hP_pos.inv.add_posSemidef ?_
      simpa only [transpose_transpose] using
        posSemidef_transpose_mul_mul_real Bᵀ hR.inv.posSemidef
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hM_pd.inv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hA)
  let _ := hricc_pos.isUnit.invertible
  have hP_eq : periodicPDARESolution A B R γ τ =
      (1 - γ τ)⁻¹ • riccatiStep A B 0 R (periodicPDARESolution A B R γ (τ + 1)) := by
    rw [periodicPDARESolution_def]
    change (W τ)⁻¹ = _
    rw [hW_step, inv_smul_of_isUnit hτ_pos.ne' hricc_pos.inv.isUnit,
      Matrix.inv_inv_of_invertible]
  rw [hP_eq, smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul]

/-- **Uniqueness theorem for periodic PDAREs**: every positive-definite periodic PDARE solution
equals `Matrix.periodicPDARESolution`. -/
theorem eq_periodicPDARESolution_of_isPeriodicPDARE {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) {P : Fin T → Matrix n n ℝ}
    (hP : IsPeriodicPDARE A B R γ P) :
    P = periodicPDARESolution A B R γ := by
  obtain ⟨hP_pos, _⟩ := isPeriodicPDARE_iff.mp hP
  have hM := isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE hA hctrl hR hγ hP
  funext τ
  have hW_eq : (P τ)⁻¹ =
      steinSeries (periodicPDARESteinMat A γ) (periodicPDARESteinQ A B R γ τ) :=
    hM.eq_steinSeries_of_steinLinearMap_eq
      (steinLinearMap_inv_of_isPeriodicPDARE hA B hR hγ hP τ)
  let _ := (hP_pos τ).isUnit.invertible
  rw [periodicPDARESolution_def, ← hW_eq, Matrix.inv_inv_of_invertible]

/-- **Characterization of periodic PDARE solvability (Zhou 2014)**: when `A` is invertible,
`(A, B)` is controllable, `R.PosDef`, and `γ < 1`, there exists a (necessarily unique)
positive-definite periodic PDARE solution if and only if every `ν ∈ spectrum ℂ ((A ^ T).map
Complex.ofRealHom)` satisfies `∏ τ, (1 - γ τ) < ‖ν‖ ^ 2`. -/
theorem existsUnique_isPeriodicPDARE_iff {A : Matrix n n ℝ} (hA : IsUnit A)
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) {R : Matrix m m ℝ} (hR : R.PosDef)
    {γ : Fin T → ℝ} (hγ : ∀ σ : Fin T, γ σ < 1) :
    (∃! P : Fin T → Matrix n n ℝ, IsPeriodicPDARE A B R γ P) ↔
      ∀ ν ∈ spectrum ℂ ((A ^ T).map Complex.ofRealHom),
        ∏ σ : Fin T, (1 - γ σ) < ‖ν‖ ^ 2 := by
  constructor
  · rintro ⟨P, hP, -⟩
    exact (isSchurStable_periodicPDARESteinMat_iff_spectrum hA hγ).mp
      (isSchurStable_periodicPDARESteinMat_of_isPeriodicPDARE hA hctrl hR hγ hP)
  · intro hspec
    exact ⟨periodicPDARESolution A B R γ,
      isPeriodicPDARE_periodicPDARESolution hA hctrl hR hγ hspec,
      fun P hP ↦ eq_periodicPDARESolution_of_isPeriodicPDARE hA hctrl hR hγ hP⟩

end PeriodicExistenceUniqueness

end Matrix
