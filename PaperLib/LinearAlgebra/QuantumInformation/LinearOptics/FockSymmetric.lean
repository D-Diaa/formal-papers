/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.QuantumInformation.LinearOptics.KrausTraceNorm
public import PaperLib.LinearAlgebra.Permanent.Repeated
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import TauCeti.Data.Sym.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Multi-Mode Bosonic Fock Representations and First-Quantized Partial Traces

This module develops the bosonic Fock unitary representation of $m$-mode linear optics in first
quantization on `Fin n → Fin m` and second quantization on `Sym (Fin m) n`, proving the permanent
transition-amplitude formula, unordered/ordered Born distribution pushforward, and exact
multivariate hypergeometric Dicke partial-trace decomposition under standard Lean axioms.

## Main declarations

* `PaperLib.LinearOptics.tensorPowMatrix`, `PaperLib.LinearOptics.tensorPowUnitary`,
  `PaperLib.LinearOptics.fockSymmetricProjector`, `PaperLib.LinearOptics.dickeVec`,
  `PaperLib.LinearOptics.dickeState`, `PaperLib.LinearOptics.dickeBasisMatrix`: first-quantized
  tensor powers, symmetric projector, and Dicke basis states.
* `PaperLib.LinearOptics.fockUnitary`,
  `PaperLib.LinearOptics.mul_sum_filter_ofFn_prod_eq_repeatedPermanent`,
  `PaperLib.LinearOptics.fockUnitary_mem_unitaryGroup`, `PaperLib.LinearOptics.fockTransitionProb`,
  `PaperLib.LinearOptics.fockTransitionPMF`, `PaperLib.LinearOptics.orderedOutputPMF`,
  `PaperLib.LinearOptics.orderedOutputPMF_map_ofFn`: second-quantized Fock unitaries via
  `Matrix.repeatedPermanent` and bosonic transition PMFs.
* `PaperLib.LinearOptics.tupleSplitEquiv`, `PaperLib.LinearOptics.partialTraceLastParticles`,
  `PaperLib.LinearOptics.dickePartialWeight`,
  `PaperLib.LinearOptics.partialTraceLastParticles_dickeState`,
  `PaperLib.LinearOptics.sum_dickePartialWeight_eq_one`,
  `PaperLib.LinearOptics.orderedOutputPMF_map_take_toReal`,
  `PaperLib.LinearOptics.orderedOutputPMF_map_ofFn_take_toReal`: partial trace over the last $n - l$
  particles and exact multivariate hypergeometric marginalization.
* `PaperLib.LinearOptics.witnessFockSymmetric_twoPhoton`: concrete $m = 2, n = 2$ Hong--Ou--Mandel
  bunching and rank-two Dicke partial-trace witness.
-/

public section

open scoped ComplexOrder Kronecker Matrix

namespace PaperLib.LinearOptics

/-! ### 1. First-Quantized Tensor-Power Operators, Symmetric Projector, and Dicke States -/

section FirstQuantization

/-- The $n$-fold first-quantized tensor power $U^{\otimes n}$ on `Fin n → Fin m`. -/
def tensorPowMatrix (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  U.kroneckerPower (Fin n)

/-- Definitional expansion of `PaperLib.LinearOptics.tensorPowMatrix`. -/
theorem tensorPowMatrix_def (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    tensorPowMatrix m n U = U.kroneckerPower (Fin n) := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.tensorPowMatrix`. -/
@[simp, grind =]
theorem tensorPowMatrix_apply (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (r c : Fin n → Fin m) :
    tensorPowMatrix m n U r c = ∏ k : Fin n, U (r k) (c k) :=
  Matrix.kroneckerPower_apply (Fin n) U r c

/-- The tensor power of `1` is `1`. -/
@[simp]
theorem tensorPowMatrix_one (m n : ℕ) : tensorPowMatrix m n 1 = 1 :=
  Matrix.kroneckerPower_one

/-- Multiplicativity `(U * V)^{\otimes n} = U^{\otimes n} * V^{\otimes n}`. -/
theorem tensorPowMatrix_mul (m n : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ) :
    tensorPowMatrix m n (U * V) = tensorPowMatrix m n U * tensorPowMatrix m n V :=
  Matrix.kroneckerPower_mul U V

/-- Conjugate transposition commutes with `PaperLib.LinearOptics.tensorPowMatrix`. -/
@[simp]
theorem tensorPowMatrix_conjTranspose (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    tensorPowMatrix m n Uᴴ = (tensorPowMatrix m n U)ᴴ := by
  ext r c; simp [tensorPowMatrix_apply, Matrix.conjTranspose_apply, star_prod]

private lemma tensorPowMatrix_eq_piKronecker (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    tensorPowMatrix m n U = Matrix.piKronecker (fun _ : Fin n ↦ U) := by
  ext r c; simp [tensorPowMatrix_apply, Matrix.piKronecker_apply]

/-- The tensor power of a Hermitian matrix is Hermitian. -/
theorem isHermitian_tensorPowMatrix_of_isHermitian (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U.IsHermitian) : (tensorPowMatrix m n U).IsHermitian := by
  rw [Matrix.IsHermitian, ← tensorPowMatrix_conjTranspose, hU.eq]

/-- The tensor power of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_tensorPowMatrix_of_posSemidef (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U.PosSemidef) : (tensorPowMatrix m n U).PosSemidef := by
  rw [tensorPowMatrix_eq_piKronecker]; exact Matrix.PosSemidef.piKronecker fun _ ↦ hU

/-- The trace of `tensorPowMatrix m n U` equals `(U.trace) ^ n`. -/
theorem trace_tensorPowMatrix (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    (tensorPowMatrix m n U).trace = U.trace ^ n := by
  rw [tensorPowMatrix_eq_piKronecker, Matrix.trace_piKronecker, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The $n$-fold tensor power of a density matrix is a density matrix. -/
theorem isDensityMatrix_tensorPowMatrix (m n : ℕ) {ρ : Matrix (Fin m) (Fin m) ℂ}
    (hρ : ρ.IsDensityMatrix) : (tensorPowMatrix m n ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_tensorPowMatrix_of_posSemidef m n hρ.posSemidef,
    by rw [trace_tensorPowMatrix, hρ.trace, one_pow]⟩

/-- Unitary $n$-fold tensor power `U^{\otimes n} ∈ U(Fin n → Fin m)`. -/
def tensorPowUnitary (m n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    Matrix.unitaryGroup (Fin n → Fin m) ℂ :=
  ⟨tensorPowMatrix m n U, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← tensorPowMatrix_conjTranspose, ← tensorPowMatrix_mul, ← Matrix.star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem U.2, tensorPowMatrix_one]⟩

/-- Underlying matrix of `PaperLib.LinearOptics.tensorPowUnitary`. -/
@[simp, grind =]
theorem tensorPowUnitary_coe (m n : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (tensorPowUnitary m n U : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) =
      tensorPowMatrix m n U := by rfl

/-- Orthoprojector `P_sym = (n!)⁻¹ ∑ σ, P_σ` onto the symmetric subspace of `(Fin n → Fin m)`. -/
noncomputable def fockSymmetricProjector (m n : ℕ) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  Matrix.of fun r c ↦ if Sym.ofFn r = Sym.ofFn c then
    (((Sym.ofFn r).multiplicityFactorial : ℝ) / (n.factorial : ℝ) : ℂ) else 0

/-- Definitional expansion of `PaperLib.LinearOptics.fockSymmetricProjector`. -/
theorem fockSymmetricProjector_def (m n : ℕ) :
    fockSymmetricProjector m n = Matrix.of fun r c ↦ if Sym.ofFn r = Sym.ofFn c then
      (((Sym.ofFn r).multiplicityFactorial : ℝ) / (n.factorial : ℝ) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.fockSymmetricProjector`. -/
@[simp, grind =]
theorem fockSymmetricProjector_apply (m n : ℕ) (r c : Fin n → Fin m) :
    fockSymmetricProjector m n r c = if Sym.ofFn r = Sym.ofFn c then
      (((Sym.ofFn r).multiplicityFactorial : ℝ) / (n.factorial : ℝ) : ℂ) else 0 := by rfl

private lemma card_filter_perm_comp_eq {m n : ℕ} {r c : Fin n → Fin m}
    (hrc : Sym.ofFn r = Sym.ofFn c) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ r ∘ ⇑σ = c).card =
      (Sym.ofFn r).multiplicityFactorial := by
  obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hrc.symm
  refine (Finset.card_bij (fun σ _ ↦ σ * τ)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦
      (congrFun (Finset.mem_filter.mp hσ).2 (τ i)).trans (congrFun hτ i)⟩)
    (fun _ _ _ _ h12 ↦ mul_right_cancel h12)
    (fun σ hσ ↦ ⟨σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by
      calc r ((σ * τ⁻¹) i) = r (σ (τ⁻¹ i)) := rfl
        _ = r (τ⁻¹ i) := congrFun (Finset.mem_filter.mp hσ).2 (τ⁻¹ i)
        _ = c (τ (τ⁻¹ i)) := (congrFun hτ (τ⁻¹ i)).symm
        _ = c i := by simp⟩, by simp⟩)).trans (Sym.card_filter_stabilizer_ofFn r)

/-- Symmetrizing permutation average `n!⁻¹ • ∑ σ, P_σ = fockSymmetricProjector m n`. -/
theorem fockSymmetricProjector_eq_perm_avg (m n : ℕ) :
    fockSymmetricProjector m n = ((n.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
      Matrix.of fun r c : Fin n → Fin m ↦ if r ∘ σ = c then (1 : ℂ) else 0 := by
  ext r c; rw [fockSymmetricProjector_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.of_apply, Finset.sum_boole]
  by_cases hrc : Sym.ofFn r = Sym.ofFn c
  · rw [ite_eq_left hrc, card_filter_perm_comp_eq hrc, div_eq_inv_mul]; simp
  · rw [ite_eq_right hrc]
    have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ r ∘ σ = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ _ hrσ ↦ hrc (by rw [← hrσ, Sym.ofFn_comp_perm])
    simp [hemp]

/-- `fockSymmetricProjector m n` is Hermitian. -/
theorem fockSymmetricProjector_isHermitian (m n : ℕ) :
    (fockSymmetricProjector m n).IsHermitian := by
  ext r c; rw [Matrix.conjTranspose_apply, fockSymmetricProjector_apply,
    fockSymmetricProjector_apply]
  by_cases h : Sym.ofFn c = Sym.ofFn r
  · rw [ite_eq_left h, ite_eq_left h.symm, h]; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), star_zero]

/-- `U^{\otimes n}` commutes with `fockSymmetricProjector m n`. -/
theorem commute_tensorPowMatrix_fockSymmetricProjector (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    Commute (tensorPowMatrix m n U) (fockSymmetricProjector m n) := by
  rw [Commute, SemiconjBy, fockSymmetricProjector_eq_perm_avg, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; ext r c; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ x, tensorPowMatrix m n U r x * (∑ σ : Equiv.Perm (Fin n),
      Matrix.of (fun r c : Fin n → Fin m ↦ if r ∘ σ = c then (1 : ℂ) else 0)) x c) =
      ∑ σ : Equiv.Perm (Fin n), ∏ k : Fin n, U (r k) (c (σ⁻¹ k)) := by
    simp_rw [Matrix.sum_apply, Matrix.of_apply, tensorPowMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single (c ∘ ⇑σ⁻¹)]
    · rw [ite_eq_left (by ext k; simp), mul_one]; rfl
    · intro x _ hx; rw [ite_eq_right (fun h ↦ hx <| funext fun k ↦ by
        simpa using congrFun h (σ⁻¹ k)), mul_zero]
    · simp
  have hR : (∑ x, (∑ σ : Equiv.Perm (Fin n), Matrix.of (fun r c : Fin n → Fin m ↦
      if r ∘ σ = c then (1 : ℂ) else 0)) r x * tensorPowMatrix m n U x c) =
      ∑ σ : Equiv.Perm (Fin n), ∏ k : Fin n, U (r (σ k)) (c k) := by
    simp_rw [Matrix.sum_apply, Matrix.of_apply, tensorPowMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single (r ∘ ⇑σ)]
    · simp
    · intro x _ hx; rw [ite_eq_right (Ne.symm hx), zero_mul]
    · simp
  rw [hL, hR]
  exact Finset.sum_congr rfl fun σ _ ↦ (Equiv.prod_comp σ fun k ↦ U (r k) (c (σ⁻¹ k))).symm.trans
    (Finset.prod_congr rfl fun k _ ↦ by simp)

/-- Normalized Dicke basis vector `|t⟩` in `(Fin n → Fin m) → ℂ` indexed by `t : Sym (Fin m) n`.
-/
noncomputable def dickeVec (m n : ℕ) (t : Sym (Fin m) n) : (Fin n → Fin m) → ℂ :=
  fun r ↦ if Sym.ofFn r = t then
    ((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) else 0

/-- Definitional expansion of `PaperLib.LinearOptics.dickeVec`. -/
theorem dickeVec_def (m n : ℕ) (t : Sym (Fin m) n) :
    dickeVec m n t = fun r ↦ if Sym.ofFn r = t then
      ((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.dickeVec`. -/
@[simp, grind =]
theorem dickeVec_apply (m n : ℕ) (t : Sym (Fin m) n) (r : Fin n → Fin m) :
    dickeVec m n t r = if Sym.ofFn r = t then
      ((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) else 0 := by rfl

/-- Every Dicke vector is real-valued (`star (dickeVec m n t) = dickeVec m n t`). -/
@[simp]
theorem star_dickeVec (m n : ℕ) (t : Sym (Fin m) n) :
    star (dickeVec m n t) = dickeVec m n t := by
  ext r; rw [Pi.star_apply, dickeVec_apply]; split_ifs <;> simp [RCLike.star_def]

/-- Orthonormality of Dicke vectors under `dotProduct`. -/
theorem dickeVec_dot_dickeVec (m n : ℕ) (t s : Sym (Fin m) n) :
    dickeVec m n t ⬝ᵥ dickeVec m n s = if t = s then 1 else 0 := by
  rw [dotProduct]; by_cases h : t = s
  · subst h; rw [ite_eq_left rfl]
    have hterm : ∀ r : Fin n → Fin m, dickeVec m n t r * dickeVec m n t r =
        if Sym.ofFn r = t then
          (((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ) : ℝ) : ℂ) else 0 := fun r ↦ by
      rw [dickeVec_apply]; split_ifs
      · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      · simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Sym.card_filter_sym_ofFn_eq]
    have hcast : ((n.factorial / t.multiplicityFactorial : ℕ) : ℝ) *
        (t.multiplicityFactorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel t.multiplicityFactorial_dvd_factorial
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_assoc', hcast, div_self hn,
      Complex.ofReal_one]
  · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [dickeVec_apply, dickeVec_apply]
    split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) h; simp; simp; simp]

/-- Hermitian orthonormality `star (dickeVec m n t) ⬝ᵥ dickeVec m n s = δ_{t, s}`. -/
theorem star_dickeVec_dot_dickeVec (m n : ℕ) (t s : Sym (Fin m) n) :
    star (dickeVec m n t) ⬝ᵥ dickeVec m n s = if t = s then 1 else 0 := by
  rw [star_dickeVec, dickeVec_dot_dickeVec]

/-- Rank-1 first-quantized Dicke density matrix `|t⟩⟨t|` on `Fin n → Fin m`. -/
noncomputable def dickeState (m n : ℕ) (t : Sym (Fin m) n) :
    Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ :=
  Matrix.of fun r₁ r₂ ↦ if Sym.ofFn r₁ = t ∧ Sym.ofFn r₂ = t then
    (((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℂ) else 0

/-- Definitional expansion of `PaperLib.LinearOptics.dickeState`. -/
theorem dickeState_def (m n : ℕ) (t : Sym (Fin m) n) :
    dickeState m n t = Matrix.of fun r₁ r₂ ↦ if Sym.ofFn r₁ = t ∧ Sym.ofFn r₂ = t then
      (((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.dickeState`. -/
@[simp, grind =]
theorem dickeState_apply (m n : ℕ) (t : Sym (Fin m) n) (r₁ r₂ : Fin n → Fin m) :
    dickeState m n t r₁ r₂ = if Sym.ofFn r₁ = t ∧ Sym.ofFn r₂ = t then
      (((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℂ) else 0 := by rfl

/-- Outer-product factorization `|t⟩⟨t| = vecMulVec |t⟩ (star |t⟩)`. -/
theorem dickeState_eq_vecMulVec (m n : ℕ) (t : Sym (Fin m) n) :
    dickeState m n t = Matrix.vecMulVec (dickeVec m n t) (star (dickeVec m n t)) := by
  ext r₁ r₂; rw [dickeState_apply, Matrix.vecMulVec_apply, star_dickeVec, dickeVec_apply,
    dickeVec_apply]
  by_cases h1 : Sym.ofFn r₁ = t <;> by_cases h2 : Sym.ofFn r₂ = t
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private noncomputable def dickeCol (m n : ℕ) (t : Sym (Fin m) n) :
    Matrix (Fin n → Fin m) Unit ℂ := Matrix.of fun r _ ↦ dickeVec m n t r

private lemma dickeState_eq_col_mul_conj (m n : ℕ) (t : Sym (Fin m) n) :
    dickeState m n t = dickeCol m n t * (dickeCol m n t)ᴴ := by
  ext r₁ r₂
  rw [dickeState_eq_vecMulVec, Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.sum_unique]; rfl

private lemma dickeCol_conj_mul (m n : ℕ) (t s : Sym (Fin m) n) :
    (dickeCol m n t)ᴴ * dickeCol m n s = if t = s then (1 : Matrix Unit Unit ℂ) else 0 := by
  ext ⟨⟩ ⟨⟩; rw [Matrix.mul_apply]
  have hdot : (∑ r, (dickeCol m n t)ᴴ () r * dickeCol m n s r ()) =
      star (dickeVec m n t) ⬝ᵥ dickeVec m n s := rfl
  rw [hdot, star_dickeVec_dot_dickeVec]; split_ifs <;> simp

/-- Every Dicke state is Hermitian. -/
theorem dickeState_isHermitian (m n : ℕ) (t : Sym (Fin m) n) :
    (dickeState m n t).IsHermitian := by
  rw [Matrix.IsHermitian, dickeState_eq_col_mul_conj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Every Dicke state is positive semidefinite. -/
theorem dickeState_posSemidef (m n : ℕ) (t : Sym (Fin m) n) : (dickeState m n t).PosSemidef := by
  rw [dickeState_eq_col_mul_conj]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self (dickeCol m n t)ᴴ

/-- Every Dicke state has unit trace. -/
@[simp]
theorem trace_dickeState (m n : ℕ) (t : Sym (Fin m) n) : (dickeState m n t).trace = 1 := by
  rw [dickeState_eq_col_mul_conj, Matrix.trace_mul_comm, dickeCol_conj_mul, ite_eq_left rfl]; simp

/-- Every Dicke state is a density matrix on `Fin n → Fin m`. -/
theorem dickeState_isDensityMatrix (m n : ℕ) (t : Sym (Fin m) n) :
    (dickeState m n t).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨dickeState_posSemidef m n t, trace_dickeState m n t⟩

/-- Orthogonality of Dicke state projectors: `|t₁⟩⟨t₁| * |t₂⟩⟨t₂| = δ_{t₁, t₂} |t₁⟩⟨t₁|`. -/
theorem dickeState_mul_dickeState (m n : ℕ) (t₁ t₂ : Sym (Fin m) n) :
    dickeState m n t₁ * dickeState m n t₂ = if t₁ = t₂ then dickeState m n t₁ else 0 := by
  rw [dickeState_eq_col_mul_conj, dickeState_eq_col_mul_conj, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dickeCol m n t₁)ᴴ, dickeCol_conj_mul]
  by_cases h : t₁ = t₂
  · subst h; simp
  · simp [h]

/-- Conjugating `|r⟩⟨r|` (`Sym.ofFn r = t`) by `fockSymmetricProjector` yields `dickeState m n t`
scaled by `t.multiplicityFactorial / n!`. -/
theorem dickeState_eq_projector_conjugation (m n : ℕ) {r : Fin n → Fin m} {t : Sym (Fin m) n}
    (hr : Sym.ofFn r = t) :
    (((n.factorial : ℝ) / (t.multiplicityFactorial : ℝ) : ℝ) : ℂ) •
        (fockSymmetricProjector m n * Matrix.single r r (1 : ℂ) * fockSymmetricProjector m n) =
      dickeState m n t := by
  ext r₁ r₂; rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, dickeState_apply]
  have hsingle : ∀ x, (fockSymmetricProjector m n * Matrix.single r r (1 : ℂ)) r₁ x =
      if x = r then fockSymmetricProjector m n r₁ r else 0 := fun x ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · by_cases hx : x = r <;> simp [hx, Ne.symm]
    · intro y _ hy; simp [hy.symm]
    · simp
  simp_rw [hsingle]; rw [Finset.sum_eq_single r]
  · rw [ite_eq_left rfl, fockSymmetricProjector_apply, fockSymmetricProjector_apply]
    by_cases h1 : Sym.ofFn r₁ = t <;> by_cases h2 : Sym.ofFn r₂ = t
    · rw [ite_eq_left (h1.trans hr.symm), ite_eq_left (hr.trans h2.symm),
        ite_eq_left ⟨h1, h2⟩, h1, hr]
      have htf : (t.multiplicityFactorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr t.multiplicityFactorial_ne_zero
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_div]
      congr 1; field_simp [htf, hnf]
    · simp [h1, h2, show Sym.ofFn r ≠ Sym.ofFn r₂ from fun h ↦ h2 (h.symm.trans hr)]
    · simp [h1, h2, show Sym.ofFn r₁ ≠ Sym.ofFn r from fun h ↦ h1 (h.trans hr)]
    · simp [h1, h2, show Sym.ofFn r₁ ≠ Sym.ofFn r from fun h ↦ h1 (h.trans hr)]
  · intro x _ hx; simp [hx]
  · simp

/-- Spectral decomposition `∑ t : Sym (Fin m) n, dickeState m n t = fockSymmetricProjector m n`.
-/
theorem sum_dickeState_eq_fockSymmetricProjector (m n : ℕ) :
    ∑ t : Sym (Fin m) n, dickeState m n t = fockSymmetricProjector m n := by
  ext r₁ r₂; rw [Matrix.sum_apply, fockSymmetricProjector_apply]; simp_rw [dickeState_apply]
  by_cases h : Sym.ofFn r₁ = Sym.ofFn r₂
  · rw [ite_eq_left h, Finset.sum_eq_single (Sym.ofFn r₁)]
    · simp [h]
    · intro t _ ht; simp [ht.symm]
    · simp
  · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun t _ ↦ by
      split_ifs with h12 <;> [exact absurd (h12.1.trans h12.2.symm) h; rfl]

/-- `fockSymmetricProjector m n` is idempotent (`P^2 = P`). -/
theorem fockSymmetricProjector_mul_self (m n : ℕ) :
    fockSymmetricProjector m n * fockSymmetricProjector m n = fockSymmetricProjector m n := by
  rw [← sum_dickeState_eq_fockSymmetricProjector, Finset.sum_mul]
  simp_rw [Finset.mul_sum, dickeState_mul_dickeState]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  rw [Finset.sum_eq_single t₁]
  · simp
  · intro t₂ _ ht₂; simp [Ne.symm ht₂]
  · simp

/-- `fockSymmetricProjector m n` is positive semidefinite. -/
theorem posSemidef_fockSymmetricProjector (m n : ℕ) :
    (fockSymmetricProjector m n).PosSemidef := by
  rw [← sum_dickeState_eq_fockSymmetricProjector]
  exact Matrix.posSemidef_sum _ fun t _ ↦ dickeState_posSemidef m n t

/-- Isometric Dicke basis matrix `B` with columns `dickeVec m n t`. -/
noncomputable def dickeBasisMatrix (m n : ℕ) : Matrix (Fin n → Fin m) (Sym (Fin m) n) ℂ :=
  Matrix.of fun r t ↦ dickeVec m n t r

/-- Definitional expansion of `PaperLib.LinearOptics.dickeBasisMatrix`. -/
theorem dickeBasisMatrix_def (m n : ℕ) :
    dickeBasisMatrix m n = Matrix.of fun r t ↦ dickeVec m n t r := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.dickeBasisMatrix`. -/
@[simp, grind =]
theorem dickeBasisMatrix_apply (m n : ℕ) (r : Fin n → Fin m) (t : Sym (Fin m) n) :
    dickeBasisMatrix m n r t = dickeVec m n t r := by rfl

/-- `dickeBasisMatrix m n` is an isometry (`Bᴴ * B = 1`). -/
@[simp]
theorem conjTranspose_mul_dickeBasisMatrix (m n : ℕ) :
    (dickeBasisMatrix m n)ᴴ * dickeBasisMatrix m n = 1 := by
  ext t s; rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot : (∑ r, (dickeBasisMatrix m n)ᴴ t r * dickeBasisMatrix m n r s) =
      star (dickeVec m n t) ⬝ᵥ dickeVec m n s := rfl
  rw [hdot, star_dickeVec_dot_dickeVec]

/-- Range projector identity `B * Bᴴ = fockSymmetricProjector m n`. -/
theorem dickeBasisMatrix_mul_conjTranspose (m n : ℕ) :
    dickeBasisMatrix m n * (dickeBasisMatrix m n)ᴴ = fockSymmetricProjector m n := by
  rw [← sum_dickeState_eq_fockSymmetricProjector]
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.conjTranspose_apply, dickeBasisMatrix_apply, dickeBasisMatrix_apply,
    dickeState_eq_vecMulVec, Matrix.vecMulVec_apply]; simp [RCLike.star_def]

end FirstQuantization

/-! ### 2. Bosonic Fock Unitary on `Sym (Fin m) n`, Permanent Formula, and Transition PMFs -/

section SecondQuantizationSym

/-- Bosonic Fock representation $U_F$ of `U` on `Sym (Fin m) n`, with entries
`U.repeatedPermanent t s / √(t.multiplicityFactorial * s.multiplicityFactorial)`. -/
noncomputable def fockUnitary (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Sym (Fin m) n) (Sym (Fin m) n) ℂ :=
  Matrix.of fun t s ↦ U.repeatedPermanent t s /
    ((Real.sqrt ((t.multiplicityFactorial * s.multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ)

/-- Definitional expansion of `PaperLib.LinearOptics.fockUnitary`. -/
theorem fockUnitary_def (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    fockUnitary m n U = Matrix.of fun t s ↦ U.repeatedPermanent t s /
      ((Real.sqrt ((t.multiplicityFactorial * s.multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) := by
  rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.fockUnitary`. -/
@[simp, grind =]
theorem fockUnitary_apply (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (t s : Sym (Fin m) n) :
    fockUnitary m n U t s = U.repeatedPermanent t s /
      ((Real.sqrt ((t.multiplicityFactorial * s.multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) := by
  rfl

/-- Summing $\prod_{k=0}^{n-1} U_{r(k), c'(k)}$ over all ordered tuples $c'$ in the `Sym.ofFn`
fiber of `s` and multiplying by `s.multiplicityFactorial` recovers
`U.repeatedPermanent (Sym.ofFn r) s`. -/
theorem mul_sum_filter_ofFn_prod_eq_repeatedPermanent {R : Type*} [CommSemiring R]
    {m n : ℕ} (U : Matrix (Fin m) (Fin m) R) (r : Fin n → Fin m) (s : Sym (Fin m) n) :
    (s.multiplicityFactorial : R) *
        (∑ c' ∈ Finset.univ.filter fun f : Fin n → Fin m ↦ Sym.ofFn f = s,
          ∏ k : Fin n, U (r k) (c' k)) =
      U.repeatedPermanent (Sym.ofFn r) s := by
  obtain ⟨c₀, rfl⟩ := Sym.ofFn_surjective s
  rw [Matrix.repeatedPermanent_ofFn, Matrix.permanent]
  have hprod_perm : ∀ σ : Equiv.Perm (Fin n),
      (∏ k : Fin n, U.repeatedSubmatrix r c₀ (σ k) k) =
        ∏ k : Fin n, U (r k) (c₀ (σ⁻¹ k)) := fun σ ↦
    (Equiv.prod_comp σ⁻¹ fun k ↦ U.repeatedSubmatrix r c₀ (σ k) k).symm.trans
      (Finset.prod_congr rfl fun k _ ↦ by simp)
  simp_rw [hprod_perm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.filter fun f : Fin n → Fin m ↦ Sym.ofFn f = Sym.ofFn c₀)
    (g := fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑σ⁻¹)
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym.ofFn_comp_perm σ⁻¹ c₀⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  have hsum : (∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑σ⁻¹ = c',
      ∏ k : Fin n, U (r k) (c₀ (σ⁻¹ k))) =
      ∑ _σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑σ⁻¹ = c',
        ∏ k : Fin n, U (r k) (c' k) :=
    Finset.sum_congr rfl fun σ hσ ↦ Finset.prod_congr rfl fun k _ ↦
      congrArg (U (r k)) (congrFun (Finset.mem_filter.mp hσ).2 k)
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑σ⁻¹ = c').card =
      (Sym.ofFn c₀).multiplicityFactorial := by
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑σ⁻¹ = c').card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ c₀ ∘ ⇑π = c').card :=
      Finset.card_bij (fun σ _ ↦ σ⁻¹)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h ↦ inv_injective h)
        (fun π hπ ↦ ⟨π⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hπ).2⟩, inv_inv π⟩)
    exact hbij.trans (card_filter_perm_comp_eq (Finset.mem_filter.mp hc').2.symm)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma tensorPowMatrix_mulVec_dickeVec_apply (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s : Sym (Fin m) n) (r : Fin n → Fin m) :
    (tensorPowMatrix m n U *ᵥ dickeVec m n s) r =
      ((Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
        (U.repeatedPermanent (Sym.ofFn r) s / (s.multiplicityFactorial : ℂ)) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ c', tensorPowMatrix m n U r c' * dickeVec m n s c' =
      if Sym.ofFn c' = s then
        ((Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ∏ k : Fin n, U (r k) (c' k) else 0 := fun c' ↦ by
    rw [tensorPowMatrix_apply, dickeVec_apply]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hs0 : (s.multiplicityFactorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero
  congr 1; exact (eq_div_iff hs0).mpr
    (by rw [mul_comm, mul_sum_filter_ofFn_prod_eq_repeatedPermanent U r s])

/-- First-quantized Dicke transition amplitude identity:
`star (dickeVec m n t) ⬝ᵥ (tensorPowMatrix m n U *ᵥ dickeVec m n s) = fockUnitary m n U t s`. -/
theorem dickeVec_dot_tensorPowMatrix_mulVec (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (t s : Sym (Fin m) n) :
    star (dickeVec m n t) ⬝ᵥ (tensorPowMatrix m n U *ᵥ dickeVec m n s) =
      fockUnitary m n U t s := by
  rw [star_dickeVec, dotProduct]
  have hterm : ∀ r, dickeVec m n t r * (tensorPowMatrix m n U *ᵥ dickeVec m n s) r =
      if Sym.ofFn r = t then
        ((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          (U.repeatedPermanent t s / (s.multiplicityFactorial : ℂ)) else 0 := fun r ↦ by
    rw [dickeVec_apply, tensorPowMatrix_mulVec_dickeVec_apply]; split_ifs with hr
    · rw [hr]; ring
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Sym.card_filter_sym_ofFn_eq, fockUnitary_apply]
  have htf_pos : 0 < (t.multiplicityFactorial : ℝ) :=
    Nat.cast_pos.mpr t.multiplicityFactorial_pos
  have hsf_pos : 0 < (s.multiplicityFactorial : ℝ) :=
    Nat.cast_pos.mpr s.multiplicityFactorial_pos
  have hnf_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcard_cast : ((n.factorial / t.multiplicityFactorial : ℕ) : ℝ) =
      (n.factorial : ℝ) / (t.multiplicityFactorial : ℝ) := by
    exact_mod_cast Nat.cast_div t.multiplicityFactorial_dvd_factorial htf_pos.ne'
  have hreal : ((n.factorial / t.multiplicityFactorial : ℕ) : ℝ) *
      (Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) *
        Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ))) /
      (s.multiplicityFactorial : ℝ) =
      (Real.sqrt ((t.multiplicityFactorial * s.multiplicityFactorial : ℕ) : ℝ))⁻¹ := by
    rw [hcard_cast, Real.sqrt_div htf_pos.le, Real.sqrt_div hsf_pos.le,
      Nat.cast_mul, Real.sqrt_mul htf_pos.le]
    field_simp [htf_pos.ne', hsf_pos.ne', hnf_pos.ne', (Real.sqrt_ne_zero'.mpr htf_pos),
      (Real.sqrt_ne_zero'.mpr hsf_pos), (Real.sqrt_ne_zero'.mpr hnf_pos)]
    rw [Real.sq_sqrt htf_pos.le, Real.sq_sqrt hsf_pos.le, Real.sq_sqrt hnf_pos.le]; ring
  have hcoefC := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_inv] at hcoefC
  calc ((n.factorial / t.multiplicityFactorial : ℕ) : ℂ) *
        (((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
          (U.repeatedPermanent t s / (s.multiplicityFactorial : ℂ)))
      = ((((n.factorial / t.multiplicityFactorial : ℕ) : ℂ) *
          (((Real.sqrt ((t.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ))) /
          (s.multiplicityFactorial : ℂ)) * U.repeatedPermanent t s := by ring
    _ = U.repeatedPermanent t s /
          ((Real.sqrt ((t.multiplicityFactorial * s.multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) :=
        by rw [hcoefC, div_eq_inv_mul]

/-- Matrix conjugation identity `fockUnitary m n U = Bᴴ * tensorPowMatrix m n U * B`. -/
theorem fockUnitary_eq_dickeBasisMatrix_conj (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    fockUnitary m n U =
      (dickeBasisMatrix m n)ᴴ * tensorPowMatrix m n U * dickeBasisMatrix m n := by
  ext t s; rw [← dickeVec_dot_tensorPowMatrix_mulVec m n U t s]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dickeBasisMatrix_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_assoc]

/-- Action of `tensorPowMatrix m n U` on `dickeVec m n s` expands in the Dicke basis. -/
theorem tensorPowMatrix_mulVec_dickeVec (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s : Sym (Fin m) n) :
    tensorPowMatrix m n U *ᵥ dickeVec m n s =
      ∑ t : Sym (Fin m) n, fockUnitary m n U t s • dickeVec m n t := by
  have hmat : tensorPowMatrix m n U * dickeBasisMatrix m n =
      dickeBasisMatrix m n * fockUnitary m n U := by
    have hPB : fockSymmetricProjector m n * dickeBasisMatrix m n = dickeBasisMatrix m n := by
      rw [← dickeBasisMatrix_mul_conjTranspose, Matrix.mul_assoc,
        conjTranspose_mul_dickeBasisMatrix, Matrix.mul_one]
    calc tensorPowMatrix m n U * dickeBasisMatrix m n
        = (tensorPowMatrix m n U * fockSymmetricProjector m n) * dickeBasisMatrix m n := by
            rw [Matrix.mul_assoc, hPB]
      _ = fockSymmetricProjector m n * (tensorPowMatrix m n U * dickeBasisMatrix m n) := by
            rw [(commute_tensorPowMatrix_fockSymmetricProjector m n U).eq, Matrix.mul_assoc]
      _ = dickeBasisMatrix m n * fockUnitary m n U := by
            rw [← dickeBasisMatrix_mul_conjTranspose, fockUnitary_eq_dickeBasisMatrix_conj]
            simp only [Matrix.mul_assoc]
  ext r; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
    congrArg (fun M : Matrix (Fin n → Fin m) (Sym (Fin m) n) ℂ ↦ M r s) hmat

/-- `fockUnitary` preserves the identity matrix. -/
@[simp]
theorem fockUnitary_one (m n : ℕ) : fockUnitary m n 1 = 1 := by
  rw [fockUnitary_eq_dickeBasisMatrix_conj, tensorPowMatrix_one, Matrix.mul_one,
    conjTranspose_mul_dickeBasisMatrix]

/-- Multiplicativity `fockUnitary m n (U * V) = fockUnitary m n U * fockUnitary m n V`. -/
theorem fockUnitary_mul (m n : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ) :
    fockUnitary m n (U * V) = fockUnitary m n U * fockUnitary m n V := by
  rw [fockUnitary_eq_dickeBasisMatrix_conj, fockUnitary_eq_dickeBasisMatrix_conj,
    fockUnitary_eq_dickeBasisMatrix_conj, tensorPowMatrix_mul]
  have hPB : fockSymmetricProjector m n * dickeBasisMatrix m n = dickeBasisMatrix m n := by
    rw [← dickeBasisMatrix_mul_conjTranspose, Matrix.mul_assoc,
      conjTranspose_mul_dickeBasisMatrix, Matrix.mul_one]
  calc (dickeBasisMatrix m n)ᴴ * (tensorPowMatrix m n U * tensorPowMatrix m n V) *
        dickeBasisMatrix m n
      = (dickeBasisMatrix m n)ᴴ * tensorPowMatrix m n U *
          (tensorPowMatrix m n V * (fockSymmetricProjector m n * dickeBasisMatrix m n)) := by
          rw [hPB]; simp only [Matrix.mul_assoc]
    _ = (dickeBasisMatrix m n)ᴴ * tensorPowMatrix m n U *
          ((fockSymmetricProjector m n * tensorPowMatrix m n V) * dickeBasisMatrix m n) := by
          rw [← Matrix.mul_assoc (tensorPowMatrix m n V),
            (commute_tensorPowMatrix_fockSymmetricProjector m n V).eq]
    _ = ((dickeBasisMatrix m n)ᴴ * tensorPowMatrix m n U * dickeBasisMatrix m n) *
          ((dickeBasisMatrix m n)ᴴ * tensorPowMatrix m n V * dickeBasisMatrix m n) := by
          rw [← dickeBasisMatrix_mul_conjTranspose]; simp only [Matrix.mul_assoc]

/-- Conjugate transposition commutes with `PaperLib.LinearOptics.fockUnitary`. -/
@[simp]
theorem fockUnitary_conjTranspose (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) :
    fockUnitary m n Uᴴ = (fockUnitary m n U)ᴴ := by
  rw [fockUnitary_eq_dickeBasisMatrix_conj, fockUnitary_eq_dickeBasisMatrix_conj,
    tensorPowMatrix_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- If `U` is unitary on `Fin m`, then `fockUnitary m n U` is unitary on `Sym (Fin m) n`. -/
theorem fockUnitary_mem_unitaryGroup (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    fockUnitary m n U ∈ Matrix.unitaryGroup (Sym (Fin m) n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← fockUnitary_conjTranspose,
    ← fockUnitary_mul, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
    fockUnitary_one]

/-- Bosonic multi-photon transition probability
$P_U(s \to t) = \lvert \langle t \mid U_F \mid s \rangle \rvert^2$. -/
noncomputable def fockTransitionProb (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s t : Sym (Fin m) n) : ℝ := ‖fockUnitary m n U t s‖ ^ 2

/-- Definitional expansion of `PaperLib.LinearOptics.fockTransitionProb`. -/
theorem fockTransitionProb_def (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (s t : Sym (Fin m) n) :
    fockTransitionProb m n U s t = ‖fockUnitary m n U t s‖ ^ 2 := by rfl

/-- `fockTransitionProb` is nonnegative. -/
theorem fockTransitionProb_nonneg (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s t : Sym (Fin m) n) : 0 ≤ fockTransitionProb m n U s t := sq_nonneg _

/-- Exact permanent formula `‖U.repeatedPermanent t s‖^2 / (s.multFac * t.multFac)`. -/
theorem fockTransitionProb_eq_normSq_repeatedPermanent (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s t : Sym (Fin m) n) :
    fockTransitionProb m n U s t =
      ‖U.repeatedPermanent t s‖ ^ 2 /
        ((s.multiplicityFactorial * t.multiplicityFactorial : ℕ) : ℝ) := by
  rw [fockTransitionProb_def, fockUnitary_apply, norm_div, Complex.norm_real, div_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm t.multiplicityFactorial]

/-- Total bosonic transition probability sums to `1` for any unitary `U`. -/
theorem sum_fockTransitionProb_eq_one (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) :
    ∑ t : Sym (Fin m) n, fockTransitionProb m n U s t = 1 := by
  have hunit : (fockUnitary m n U)ᴴ * fockUnitary m n U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (fockUnitary_mem_unitaryGroup m n hU)
  have hss : ((fockUnitary m n U)ᴴ * fockUnitary m n U) s s = 1 := by
    rw [hunit, Matrix.one_apply_eq]
  have hsumC : ∑ t : Sym (Fin m) n, (fockTransitionProb m n U s t : ℂ) = 1 := by
    have hterm : ∀ t, (fockTransitionProb m n U s t : ℂ) =
        star (fockUnitary m n U t s) * fockUnitary m n U t s := fun t ↦ by
      rw [fockTransitionProb_def, RCLike.star_def, mul_comm ((starRingEnd ℂ) _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hterm]; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hss
  exact_mod_cast hsumC

/-- First-quantized trace expression for the bosonic transition probability. -/
theorem fockTransitionProb_eq_trace_dickeState (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (s t : Sym (Fin m) n) :
    fockTransitionProb m n U s t =
      ((tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ *
        dickeState m n t).trace).re := by
  have htr : (tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ *
      dickeState m n t).trace = fockUnitary m n U t s * star (fockUnitary m n U t s) := by
    rw [dickeState_eq_col_mul_conj m n s, dickeState_eq_col_mul_conj m n t]
    let M : Matrix Unit Unit ℂ := (dickeCol m n t)ᴴ * tensorPowMatrix m n U * dickeCol m n s
    have hcyc : (tensorPowMatrix m n U * (dickeCol m n s * (dickeCol m n s)ᴴ) *
        (tensorPowMatrix m n U)ᴴ * (dickeCol m n t * (dickeCol m n t)ᴴ)).trace =
        (M * Mᴴ).trace := by
      rw [show tensorPowMatrix m n U * (dickeCol m n s * (dickeCol m n s)ᴴ) *
          (tensorPowMatrix m n U)ᴴ * (dickeCol m n t * (dickeCol m n t)ᴴ) =
          (tensorPowMatrix m n U * dickeCol m n s * Mᴴ) * (dickeCol m n t)ᴴ by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [M, Matrix.mul_assoc]
    have hM : M () () = fockUnitary m n U t s := by
      rw [← dickeVec_dot_tensorPowMatrix_mulVec m n U t s]
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, dickeCol, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; simp only [mul_assoc]
    rw [hcyc, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.conjTranspose_apply, hM]
  rw [htr, fockTransitionProb_def, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Bosonic transition probability distribution on `Sym (Fin m) n`. -/
noncomputable def fockTransitionPMF (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) : PMF (Sym (Fin m) n) :=
  ⟨fun t ↦ ENNReal.ofReal (fockTransitionProb m n U s t), by
    have hsum : (∑ t : Sym (Fin m) n, ENNReal.ofReal (fockTransitionProb m n U s t)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ fockTransitionProb_nonneg m n U s t),
        sum_fockTransitionProb_eq_one m n hU s, ENNReal.ofReal_one]
    rw [← hsum]; exact hasSum_fintype _⟩

/-- Definitional formula for `PaperLib.LinearOptics.fockTransitionPMF`. -/
theorem fockTransitionPMF_def (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) :
    (fockTransitionPMF m n U hU s : Sym (Fin m) n → ENNReal) =
      fun t ↦ ENNReal.ofReal (fockTransitionProb m n U s t) := by rfl

/-- Evaluation of `PaperLib.LinearOptics.fockTransitionPMF` at output `t`. -/
@[simp, grind =]
theorem fockTransitionPMF_apply (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s t : Sym (Fin m) n) :
    fockTransitionPMF m n U hU s t = ENNReal.ofReal (fockTransitionProb m n U s t) := by rfl

/-- Real probability value of `PaperLib.LinearOptics.fockTransitionPMF`. -/
@[grind =]
theorem fockTransitionPMF_toReal (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s t : Sym (Fin m) n) :
    (fockTransitionPMF m n U hU s t).toReal = fockTransitionProb m n U s t :=
  ENNReal.toReal_ofReal (fockTransitionProb_nonneg m n U s t)

private lemma tensorPowMatrix_conj_dickeState_isDensityMatrix (m n : ℕ)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (s : Sym (Fin m) n) :
    (tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ).IsDensityMatrix := by
  let Uu : Matrix.unitaryGroup (Fin m) ℂ := ⟨U, hU⟩
  have hW : (tensorPowMatrix m n U)ᴴ * tensorPowMatrix m n U = 1 := by
    change (tensorPowMatrix m n Uu)ᴴ * tensorPowMatrix m n Uu = 1
    rw [← tensorPowUnitary_coe, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem (tensorPowUnitary m n Uu).2
  exact (dickeState_isDensityMatrix m n s).conj_of_conjTranspose_mul_self hW

/-- Ordered first-quantized output probability distribution on `Fin n → Fin m`. -/
noncomputable def orderedOutputPMF (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) : PMF (Fin n → Fin m) :=
  diagPMF (tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ)
    (tensorPowMatrix_conj_dickeState_isDensityMatrix m n hU s)

/-- Definitional expansion of `PaperLib.LinearOptics.orderedOutputPMF`. -/
theorem orderedOutputPMF_def (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) :
    (orderedOutputPMF m n U hU s : (Fin n → Fin m) → ENNReal) =
      fun r ↦ ENNReal.ofReal
        ((tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ) r r).re := by
  rw [orderedOutputPMF, diagPMF_def]

/-- Exact permanent formula for the ordered first-quantized output probability. -/
@[simp, grind =]
theorem orderedOutputPMF_toReal (m n : ℕ) (U : Matrix (Fin m) (Fin m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) (r : Fin n → Fin m) :
    (orderedOutputPMF m n U hU s r).toReal =
      ‖U.repeatedPermanent (Sym.ofFn r) s‖ ^ 2 /
        ((n.factorial * s.multiplicityFactorial : ℕ) : ℝ) := by
  rw [orderedOutputPMF, diagPMF_toReal]
  have hdiag : (tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ) r r =
      (tensorPowMatrix m n U *ᵥ dickeVec m n s) r *
        star ((tensorPowMatrix m n U *ᵥ dickeVec m n s) r) := by
    rw [dickeState_eq_col_mul_conj]
    have hmul : (tensorPowMatrix m n U * (dickeCol m n s * (dickeCol m n s)ᴴ) *
        (tensorPowMatrix m n U)ᴴ) r r = ((tensorPowMatrix m n U * dickeCol m n s) *
          (tensorPowMatrix m n U * dickeCol m n s)ᴴ) r r := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hcol : (tensorPowMatrix m n U * dickeCol m n s) r () =
        (tensorPowMatrix m n U *ᵥ dickeVec m n s) r := rfl
    rw [hmul, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, hcol]
  rw [hdiag, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    tensorPowMatrix_mulVec_dickeVec_apply, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_natCast, mul_pow, div_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), Nat.cast_mul]
  field_simp [(Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Relating unordered transition probability to the sum of ordered probabilities on the fiber.
-/
theorem fockTransitionProb_eq_sum_ordered (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s t : Sym (Fin m) n) :
    fockTransitionProb m n U s t =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin m ↦ Sym.ofFn r = t),
        (orderedOutputPMF m n U hU s r).toReal := by
  have hcongr : (∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin m ↦ Sym.ofFn r = t),
      (orderedOutputPMF m n U hU s r).toReal) =
      ∑ _r ∈ Finset.univ.filter (fun r : Fin n → Fin m ↦ Sym.ofFn r = t),
        (‖U.repeatedPermanent t s‖ ^ 2 /
          ((n.factorial * s.multiplicityFactorial : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [orderedOutputPMF_toReal, (Finset.mem_filter.mp hr).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Sym.card_filter_sym_ofFn_eq,
    fockTransitionProb_eq_normSq_repeatedPermanent]
  have ht0 : (t.multiplicityFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr t.multiplicityFactorial_ne_zero
  have hdiv : ((n.factorial / t.multiplicityFactorial : ℕ) : ℝ) =
      (n.factorial : ℝ) / (t.multiplicityFactorial : ℝ) := by
    exact_mod_cast Nat.cast_div t.multiplicityFactorial_dvd_factorial ht0
  rw [hdiv, Nat.cast_mul, Nat.cast_mul]
  field_simp [ht0, (Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Mapping `orderedOutputPMF` under `Sym.ofFn` recovers `fockTransitionPMF`. -/
theorem orderedOutputPMF_map_ofFn (m n : ℕ) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (s : Sym (Fin m) n) :
    (orderedOutputPMF m n U hU s).map Sym.ofFn = fockTransitionPMF m n U hU s := by
  ext t
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ t) (PMF.apply_ne_top _ t)).mp ?_
  rw [fockTransitionPMF_toReal, fockTransitionProb_eq_sum_ordered m n hU s t,
    PMF.map_apply, tsum_fintype]
  trans (∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin m ↦ Sym.ofFn r = t),
      orderedOutputPMF m n U hU s r).toReal
  · congr 1; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs with h1 h2 <;> simp_all [eq_comm]
  · exact ENNReal.toReal_sum fun r _ ↦ PMF.apply_ne_top _ r

end SecondQuantizationSym

/-! ### 3. Partial Trace over Last $(n - l)$ Particles and Hypergeometric Dicke Decomposition -/

section PartialTraceDicke

private def finSplitEquiv (l n : ℕ) (hl : l ≤ n) : Fin n ≃ Fin l ⊕ Fin (n - l) where
  toFun k := if h : (k : ℕ) < l then Sum.inl ⟨k, h⟩ else Sum.inr ⟨(k : ℕ) - l, by omega⟩
  invFun s := Sum.elim (Fin.castLE hl) (fun j : Fin (n - l) ↦ ⟨l + j, by have := j.2; omega⟩) s
  left_inv k := by
    dsimp only; split_ifs with hk
    · rfl
    · exact Fin.ext (by simp; omega)
  right_inv s := by
    rcases s with i | j
    · dsimp only [Sum.elim_inl]
      split_ifs with hk
      · rfl
      · exact absurd i.2 hk
    · dsimp only [Sum.elim_inr]
      split_ifs with hk
      · omega
      · exact congrArg Sum.inr (Fin.ext (by simp))

/-- Splitting an ordered $n$-particle tuple `Fin n → Fin m` (`l ≤ n`) into its leading
$l$-particle prefix and trailing `(n - l)`-particle suffix. -/
def tupleSplitEquiv (m l n : ℕ) (hl : l ≤ n) :
    (Fin n → Fin m) ≃ (Fin l → Fin m) × (Fin (n - l) → Fin m) :=
  (Equiv.arrowCongr (finSplitEquiv l n hl) (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Forward action of `PaperLib.LinearOptics.tupleSplitEquiv`. -/
@[simp, grind =]
theorem tupleSplitEquiv_apply (m l n : ℕ) (hl : l ≤ n) (x : Fin n → Fin m) :
    tupleSplitEquiv m l n hl x =
      (fun i ↦ x (Fin.castLE hl i),
       fun j : Fin (n - l) ↦ x ⟨l + j, by have := j.2; omega⟩) := by rfl

/-- Inverse action of `PaperLib.LinearOptics.tupleSplitEquiv`. -/
@[simp, grind =]
theorem tupleSplitEquiv_symm_apply (m l n : ℕ) (hl : l ≤ n)
    (p : (Fin l → Fin m) × (Fin (n - l) → Fin m)) (k : Fin n) :
    (tupleSplitEquiv m l n hl).symm p k =
      if h : (k : ℕ) < l then p.1 ⟨k, h⟩ else p.2 ⟨(k : ℕ) - l, by omega⟩ := by
  simp only [tupleSplitEquiv, finSplitEquiv, Equiv.symm_trans, Equiv.arrowCongr_symm,
    Equiv.symm_mk, Equiv.refl_symm, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Equiv.coe_fn_mk, Function.comp_apply, id_eq]
  split_ifs <;> rfl

/-- Splitting an ordered tuple partitions every mode's multiplicity across prefix and suffix. -/
theorem multiplicity_ofFn_tupleSplitEquiv (m l n : ℕ) (hl : l ≤ n) (x : Fin n → Fin m)
    (i : Fin m) :
    (Sym.ofFn x).multiplicity i =
      (Sym.ofFn (tupleSplitEquiv m l n hl x).1).multiplicity i +
        (Sym.ofFn (tupleSplitEquiv m l n hl x).2).multiplicity i := by
  simp only [Sym.multiplicity_ofFn, Finset.card_filter]
  have hL : (∑ k : Fin n, if x k = i then 1 else 0) =
      ∑ p : Fin l ⊕ Fin (n - l), if x ((finSplitEquiv l n hl).symm p) = i then 1 else 0 :=
    (Equiv.sum_comp (finSplitEquiv l n hl).symm _).symm
  rw [hL, Fintype.sum_sum_type]; rfl

/-- Concatenating prefix `xL` and suffix `xR` adds their multiplicity vectors. -/
theorem multiplicity_ofFn_tupleSplitEquiv_symm (m l n : ℕ) (hl : l ≤ n)
    (xL : Fin l → Fin m) (xR : Fin (n - l) → Fin m) (i : Fin m) :
    (Sym.ofFn ((tupleSplitEquiv m l n hl).symm (xL, xR))).multiplicity i =
      (Sym.ofFn xL).multiplicity i + (Sym.ofFn xR).multiplicity i := by
  simpa using multiplicity_ofFn_tupleSplitEquiv m l n hl
    ((tupleSplitEquiv m l n hl).symm (xL, xR)) i

/-- Factorization of `tensorPowMatrix` across `tupleSplitEquiv`. -/
theorem tensorPowMatrix_tupleSplitEquiv_symm (m l n : ℕ) (hl : l ≤ n)
    (U : Matrix (Fin m) (Fin m) ℂ) (xL yL : Fin l → Fin m) (xR yR : Fin (n - l) → Fin m) :
    tensorPowMatrix m n U ((tupleSplitEquiv m l n hl).symm (xL, xR))
        ((tupleSplitEquiv m l n hl).symm (yL, yR)) =
      tensorPowMatrix m l U xL yL * tensorPowMatrix m (n - l) U xR yR := by
  simp only [tensorPowMatrix_apply]
  rw [← Equiv.prod_comp (finSplitEquiv l n hl).symm, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [tupleSplitEquiv_symm_apply, finSplitEquiv, k.2]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : ¬ (l + (k : ℕ) < l) := by omega
    simp [tupleSplitEquiv_symm_apply, finSplitEquiv, hk]

/-- Partial trace over the last `(n - l)` particles of an operator on `Fin n → Fin m`. -/
noncomputable def partialTraceLastParticles (m l n : ℕ) (hl : l ≤ n)
    (Y : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    Matrix (Fin l → Fin m) (Fin l → Fin m) ℂ :=
  Matrix.partialTraceRight
    (Y.submatrix (tupleSplitEquiv m l n hl).symm (tupleSplitEquiv m l n hl).symm)

/-- Definitional expansion of `PaperLib.LinearOptics.partialTraceLastParticles`. -/
theorem partialTraceLastParticles_def (m l n : ℕ) (hl : l ≤ n)
    (Y : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    partialTraceLastParticles m l n hl Y = Matrix.partialTraceRight
      (Y.submatrix (tupleSplitEquiv m l n hl).symm (tupleSplitEquiv m l n hl).symm) := by rfl

/-- Entrywise evaluation of `PaperLib.LinearOptics.partialTraceLastParticles`. -/
@[simp, grind =]
theorem partialTraceLastParticles_apply (m l n : ℕ) (hl : l ≤ n)
    (Y : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) (xL yL : Fin l → Fin m) :
    partialTraceLastParticles m l n hl Y xL yL =
      ∑ zR : Fin (n - l) → Fin m,
        Y ((tupleSplitEquiv m l n hl).symm (xL, zR))
          ((tupleSplitEquiv m l n hl).symm (yL, zR)) :=
  Matrix.partialTraceRight_apply _ xL yL

/-- `partialTraceLastParticles` preserves matrix trace. -/
@[simp]
theorem trace_partialTraceLastParticles (m l n : ℕ) (hl : l ≤ n)
    (Y : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    (partialTraceLastParticles m l n hl Y).trace = Y.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLastParticles_apply,
    ← Fintype.sum_prod_type']
  exact Equiv.sum_comp (tupleSplitEquiv m l n hl).symm fun r ↦ Y r r

/-- `partialTraceLastParticles` preserves positive semidefiniteness. -/
theorem partialTraceLastParticles_posSemidef (m l n : ℕ) (hl : l ≤ n)
    {Y : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ} (hY : Y.PosSemidef) :
    (partialTraceLastParticles m l n hl Y).PosSemidef :=
  (hY.submatrix (tupleSplitEquiv m l n hl).symm).partialTraceRight

/-- `partialTraceLastParticles` preserves density matrices. -/
theorem partialTraceLastParticles_isDensityMatrix (m l n : ℕ) (hl : l ≤ n)
    {ρ : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ} (hρ : ρ.IsDensityMatrix) :
    (partialTraceLastParticles m l n hl ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨partialTraceLastParticles_posSemidef m l n hl hρ.posSemidef,
    (trace_partialTraceLastParticles m l n hl ρ).trans hρ.trace⟩

/-- Covariance
`Tr_{n-l}(U^{\otimes n} ρ (U^{\otimes n})ᴴ) = U^{\otimes l} Tr_{n-l}(ρ) (U^{\otimes l})ᴴ`. -/
theorem partialTraceLastParticles_conj_tensorPowMatrix (m l n : ℕ) (hl : l ≤ n)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (ρ : Matrix (Fin n → Fin m) (Fin n → Fin m) ℂ) :
    partialTraceLastParticles m l n hl
        (tensorPowMatrix m n U * ρ * (tensorPowMatrix m n U)ᴴ) =
      tensorPowMatrix m l U * partialTraceLastParticles m l n hl ρ *
        (tensorPowMatrix m l U)ᴴ := by
  have hunitR : (tensorPowMatrix m (n - l) U)ᴴ * tensorPowMatrix m (n - l) U = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← tensorPowUnitary_coe m (n - l) ⟨U, hU⟩]
    exact Unitary.star_mul_self_of_mem (tensorPowUnitary m (n - l) ⟨U, hU⟩).2
  ext xL yL; rw [partialTraceLastParticles_apply]
  have hsum : ∀ zR, (tensorPowMatrix m n U * ρ * (tensorPowMatrix m n U)ᴴ)
      ((tupleSplitEquiv m l n hl).symm (xL, zR)) ((tupleSplitEquiv m l n hl).symm (yL, zR)) =
      ∑ b : (Fin l → Fin m) × (Fin (n - l) → Fin m),
        ∑ a : (Fin l → Fin m) × (Fin (n - l) → Fin m),
          (tensorPowMatrix m l U xL a.1 * star (tensorPowMatrix m l U yL b.1) *
            ρ ((tupleSplitEquiv m l n hl).symm a) ((tupleSplitEquiv m l n hl).symm b)) *
          ((tensorPowMatrix m (n - l) U)ᴴ b.2 zR * tensorPowMatrix m (n - l) U zR a.2) := by
    intro zR; simp only [Matrix.mul_apply]; rw [← Equiv.sum_comp (tupleSplitEquiv m l n hl).symm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, ← Equiv.sum_comp (tupleSplitEquiv m l n hl).symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases a with ⟨aL, aR⟩; rcases b with ⟨bL, bR⟩
    simp only [Matrix.conjTranspose_apply, tensorPowMatrix_tupleSplitEquiv_symm, star_mul]; ring
  simp_rw [hsum]; rw [Finset.sum_comm]
  trans ∑ b : (Fin l → Fin m) × (Fin (n - l) → Fin m),
      ∑ a : (Fin l → Fin m) × (Fin (n - l) → Fin m),
        (tensorPowMatrix m l U xL a.1 * star (tensorPowMatrix m l U yL b.1) *
          ρ ((tupleSplitEquiv m l n hl).symm a) ((tupleSplitEquiv m l n hl).symm b)) *
          ((tensorPowMatrix m (n - l) U)ᴴ * tensorPowMatrix m (n - l) U) b.2 a.2
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, Matrix.mul_apply]
  · simp_rw [hunitR, Matrix.one_apply, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    have hkill : ∀ bL bR aL, (∑ aR : Fin (n - l) → Fin m, if bR = aR then
        tensorPowMatrix m l U xL aL * star (tensorPowMatrix m l U yL bL) *
          ρ ((tupleSplitEquiv m l n hl).symm (aL, aR))
            ((tupleSplitEquiv m l n hl).symm (bL, bR)) else 0) =
        tensorPowMatrix m l U xL aL * star (tensorPowMatrix m l U yL bL) *
          ρ ((tupleSplitEquiv m l n hl).symm (aL, bR))
            ((tupleSplitEquiv m l n hl).symm (bL, bR)) := fun _ _ _ ↦ by simp
    have hswap : ∀ bL bR, (∑ aL, ∑ aR, if bR = aR then
        tensorPowMatrix m l U xL aL * star (tensorPowMatrix m l U yL bL) *
          ρ ((tupleSplitEquiv m l n hl).symm (aL, aR))
            ((tupleSplitEquiv m l n hl).symm (bL, bR)) else 0) =
        ∑ aL, tensorPowMatrix m l U xL aL * star (tensorPowMatrix m l U yL bL) *
          ρ ((tupleSplitEquiv m l n hl).symm (aL, bR))
            ((tupleSplitEquiv m l n hl).symm (bL, bR)) := fun bL bR ↦
      Finset.sum_congr rfl fun aL _ ↦ hkill bL bR aL
    simp_rw [hswap]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceLastParticles_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bL _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aL _ ↦ Finset.sum_congr rfl fun bR _ ↦ by ring

/-- Multivariate hypergeometric weight `∏ i, choose (s.mult i) (s'.mult i) / choose n l`
when `∀ i, s'.mult i ≤ s.mult i`, and `0` otherwise. -/
noncomputable def dickePartialWeight (m l n : ℕ) (s : Sym (Fin m) n)
    (s' : Sym (Fin m) l) : ℝ :=
  if ∀ i : Fin m, s'.multiplicity i ≤ s.multiplicity i then
    (∏ i : Fin m, (Nat.choose (s.multiplicity i) (s'.multiplicity i) : ℝ)) /
      (Nat.choose n l : ℝ) else 0

/-- Definitional expansion of `PaperLib.LinearOptics.dickePartialWeight`. -/
theorem dickePartialWeight_def (m l n : ℕ) (s : Sym (Fin m) n) (s' : Sym (Fin m) l) :
    dickePartialWeight m l n s s' =
      if ∀ i : Fin m, s'.multiplicity i ≤ s.multiplicity i then
        (∏ i : Fin m, (Nat.choose (s.multiplicity i) (s'.multiplicity i) : ℝ)) /
          (Nat.choose n l : ℝ) else 0 := by rfl

/-- Evaluation of `PaperLib.LinearOptics.dickePartialWeight`. -/
@[simp, grind =]
theorem dickePartialWeight_apply (m l n : ℕ) (s : Sym (Fin m) n) (s' : Sym (Fin m) l) :
    dickePartialWeight m l n s s' =
      if ∀ i : Fin m, s'.multiplicity i ≤ s.multiplicity i then
        (∏ i : Fin m, (Nat.choose (s.multiplicity i) (s'.multiplicity i) : ℝ)) /
          (Nat.choose n l : ℝ) else 0 := by rfl

/-- `dickePartialWeight` is nonnegative. -/
theorem dickePartialWeight_nonneg (m l n : ℕ) (s : Sym (Fin m) n) (s' : Sym (Fin m) l) :
    0 ≤ dickePartialWeight m l n s s' := by
  rw [dickePartialWeight_apply]; split_ifs <;> positivity

/-- **Hypergeometric partial-trace decomposition of a Dicke state**:
`Tr_{n - l}(|s⟩⟨s|) = ∑ s', dickePartialWeight m l n s s' • |s'⟩⟨s'|`. -/
theorem partialTraceLastParticles_dickeState (m l n : ℕ) (hl : l ≤ n) (s : Sym (Fin m) n) :
    partialTraceLastParticles m l n hl (dickeState m n s) =
      ∑ s' : Sym (Fin m) l, (dickePartialWeight m l n s s' : ℂ) • dickeState m l s' := by
  let e := tupleSplitEquiv m l n hl; ext xL yL
  rw [partialTraceLastParticles_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, dickeState_apply]
  by_cases hxy : Sym.ofFn xL = Sym.ofFn yL
  · let s₀ : Sym (Fin m) l := Sym.ofFn xL
    have hrhs : (∑ s' : Sym (Fin m) l, (dickePartialWeight m l n s s' : ℂ) *
        if Sym.ofFn xL = s' ∧ Sym.ofFn yL = s' then
          (((s'.multiplicityFactorial : ℝ) / (l.factorial : ℝ)) : ℂ) else 0) =
        (dickePartialWeight m l n s s₀ : ℂ) *
          (((s₀.multiplicityFactorial : ℝ) / (l.factorial : ℝ)) : ℂ) := by
      rw [Finset.sum_eq_single s₀]
      · simp [s₀, hxy]
      · intro s' _ hs'; simp [show ¬ (Sym.ofFn xL = s' ∧ Sym.ofFn yL = s') from
          fun ⟨h1, _⟩ ↦ hs' h1.symm]
      · simp
    rw [hrhs]
    by_cases hle : ∀ i : Fin m, s₀.multiplicity i ≤ s.multiplicity i
    · let d : Fin m → ℕ := fun i ↦ s.multiplicity i - s₀.multiplicity i
      have hd : ∑ i : Fin m, d i = Fintype.card (Fin (n - l)) := by
        have hsum_add : ∑ i : Fin m, (d i + s₀.multiplicity i) = ∑ i : Fin m, s.multiplicity i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
        rw [Finset.sum_add_distrib, Sym.sum_multiplicity s, Sym.sum_multiplicity s₀] at hsum_add
        rw [Fintype.card_fin]; omega
      obtain ⟨z₀, hz₀⟩ := TauCeti.exists_forall_card_filter_eq hd
      let k : Sym (Fin m) (n - l) := Sym.ofFn z₀
      have hk_mult : ∀ i, k.multiplicity i = d i := fun i ↦ by
        simpa [k, Sym.multiplicity_ofFn] using hz₀ i
      have hiff : ∀ zR, (Sym.ofFn (e.symm (xL, zR)) = s ∧ Sym.ofFn (e.symm (yL, zR)) = s) ↔
          Sym.ofFn zR = k := fun zR ↦ by
        have hsame : Sym.ofFn (e.symm (xL, zR)) = Sym.ofFn (e.symm (yL, zR)) :=
          Sym.ext_multiplicity fun i ↦ by
            simp only [e, multiplicity_ofFn_tupleSplitEquiv_symm, hxy]
        rw [hsame, and_self]
        refine ⟨fun h ↦ Sym.ext_multiplicity fun i ↦ ?_, fun h ↦ Sym.ext_multiplicity fun i ↦ ?_⟩
        · have hi := congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) h
          rw [multiplicity_ofFn_tupleSplitEquiv_symm, ← hxy] at hi
          change s₀.multiplicity i + (Sym.ofFn zR).multiplicity i = s.multiplicity i at hi
          rw [hk_mult i]; dsimp only [d]; omega
        · rw [multiplicity_ofFn_tupleSplitEquiv_symm, show Sym.ofFn yL = s₀ from hxy.symm,
            h, hk_mult i, Nat.add_sub_cancel' (hle i)]
      have hlhs : (∑ zR : Fin (n - l) → Fin m,
          if Sym.ofFn (e.symm (xL, zR)) = s ∧ Sym.ofFn (e.symm (yL, zR)) = s then
            (((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℂ) else 0) =
          ((((n - l).factorial / k.multiplicityFactorial : ℕ) : ℝ) *
            ((s.multiplicityFactorial : ℝ) / (n.factorial : ℝ)) : ℂ) := by
        simp_rw [hiff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Sym.card_filter_sym_ofFn_eq]; simp
      rw [hlhs, dickePartialWeight_apply, ite_eq_left hle]
      simp only [← Complex.ofReal_div, ← Complex.ofReal_mul]; congr 1
      have hk_div : (((n - l).factorial / k.multiplicityFactorial : ℕ) : ℝ) =
          ((n - l).factorial : ℝ) / (k.multiplicityFactorial : ℝ) := by
        exact_mod_cast Nat.cast_div k.multiplicityFactorial_dvd_factorial
          (Nat.cast_ne_zero.mpr k.multiplicityFactorial_ne_zero)
      have hnl_ch : (Nat.choose n l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
      have hprod_ch : (∏ i, (Nat.choose (s.multiplicity i) (s₀.multiplicity i) : ℝ)) *
          (s₀.multiplicityFactorial : ℝ) * (k.multiplicityFactorial : ℝ) =
          (s.multiplicityFactorial : ℝ) := by
        rw [Sym.multiplicityFactorial_eq_prod_factorial s₀,
          Sym.multiplicityFactorial_eq_prod_factorial k,
          Sym.multiplicityFactorial_eq_prod_factorial s]
        push_cast; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [hk_mult i]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (hle i)
      rw [hk_div, ← hnl_ch, ← hprod_ch]
      field_simp [(Nat.cast_ne_zero.mpr k.multiplicityFactorial_ne_zero),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)),
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hl)))]
    · rw [dickePartialWeight_apply, ite_eq_right hle, Complex.ofReal_zero, zero_mul]
      exact Finset.sum_eq_zero fun zR _ ↦ by
        split_ifs with h12
        · exfalso; apply hle; intro i
          have hi := congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) h12.1
          rw [multiplicity_ofFn_tupleSplitEquiv_symm] at hi
          change s₀.multiplicity i + (Sym.ofFn zR).multiplicity i = s.multiplicity i at hi; omega
        · rfl
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro s' _; split_ifs with h12 <;> [exact absurd (h12.1.trans h12.2.symm) hxy; simp]
    · intro zR _; split_ifs with h12
      · exfalso; apply hxy; apply Sym.ext_multiplicity; intro i
        have h1 := congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) h12.1
        have h2 := congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) h12.2
        rw [multiplicity_ofFn_tupleSplitEquiv_symm] at h1 h2; omega
      · rfl

/-- The multivariate hypergeometric partial-trace weights sum to `1` for `l ≤ n`. -/
theorem sum_dickePartialWeight_eq_one (m l n : ℕ) (hl : l ≤ n) (s : Sym (Fin m) n) :
    ∑ s' : Sym (Fin m) l, dickePartialWeight m l n s s' = 1 := by
  have htr := congrArg Matrix.trace (partialTraceLastParticles_dickeState m l n hl s)
  rw [trace_partialTraceLastParticles, trace_dickeState, Matrix.trace_sum] at htr
  simp only [Matrix.trace_smul, smul_eq_mul, trace_dickeState, mul_one,
    ← Complex.ofReal_sum] at htr
  exact_mod_cast htr.symm

/-- Leading-$l$-photon ordered marginal distribution of `orderedOutputPMF m n U hU s`. -/
theorem orderedOutputPMF_map_take_toReal (m l n : ℕ) (hl : l ≤ n)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (s : Sym (Fin m) n) (rL : Fin l → Fin m) :
    ((orderedOutputPMF m n U hU s).map (fun r i ↦ r (Fin.castLE hl i)) rL).toReal =
      ∑ s' : Sym (Fin m) l,
        dickePartialWeight m l n s s' * (orderedOutputPMF m l U hU s' rL).toReal := by
  let e := tupleSplitEquiv m l n hl
  let ρn := tensorPowMatrix m n U * dickeState m n s * (tensorPowMatrix m n U)ᴴ
  have hmap : ((orderedOutputPMF m n U hU s).map (fun r i ↦ r (Fin.castLE hl i)) rL).toReal =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n → Fin m ↦ (fun i ↦ r (Fin.castLE hl i)) = rL),
        (orderedOutputPMF m n U hU s r).toReal := by
    rw [PMF.map_apply, tsum_fintype, ← ENNReal.toReal_sum (fun r _ ↦ PMF.apply_ne_top _ r)]
    congr 1; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ ↦ by split_ifs with h1 h2 <;> simp_all [eq_comm]
  have hpt : (∑ r ∈ Finset.univ.filter
      (fun r : Fin n → Fin m ↦ (fun i ↦ r (Fin.castLE hl i)) = rL),
      (orderedOutputPMF m n U hU s r).toReal) =
      ((partialTraceLastParticles m l n hl ρn) rL rL).re := by
    rw [partialTraceLastParticles_apply]
    trans ∑ zR : Fin (n - l) → Fin m, (ρn (e.symm (rL, zR)) (e.symm (rL, zR))).re
    · refine Finset.sum_bij (fun r _ ↦ (e r).2) (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ e.injective (Prod.ext
          ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm) heq))
        (fun zR _ ↦ ⟨e.symm (rL, zR), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext i; simp [e]⟩, by simp [e]⟩)
        (fun r hr ↦ by
          rw [orderedOutputPMF, diagPMF_toReal]
          have heq : e.symm (rL, (e r).2) = r := by
            conv_rhs => rw [← e.left_inv r]
            exact congrArg e.symm (Prod.ext (Finset.mem_filter.mp hr).2.symm rfl)
          rw [heq])
    · exact (map_sum Complex.reAddGroupHom _ _).symm
  rw [hmap, hpt, partialTraceLastParticles_conj_tensorPowMatrix m l n hl hU,
    partialTraceLastParticles_dickeState m l n hl s, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (∑ x : Sym (Fin m) l, (dickePartialWeight m l n s x : ℂ) *
      (tensorPowMatrix m l U * dickeState m l x * (tensorPowMatrix m l U)ᴴ) rL rL).re =
      ∑ x : Sym (Fin m) l, ((dickePartialWeight m l n s x : ℂ) *
        (tensorPowMatrix m l U * dickeState m l x * (tensorPowMatrix m l U)ᴴ) rL rL).re from
      map_sum Complex.reAddGroupHom _ _]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      orderedOutputPMF, diagPMF_toReal]

/-- **Leading-$l$-photon unordered marginal distribution**: marginalizing `orderedOutputPMF`
and symmetrizing yields the convex mixture of $l$-photon transition probabilities with
hypergeometric weights `dickePartialWeight`. -/
theorem orderedOutputPMF_map_ofFn_take_toReal (m l n : ℕ) (hl : l ≤ n)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (s : Sym (Fin m) n) (tL : Sym (Fin m) l) :
    ((orderedOutputPMF m n U hU s).map
        (fun r ↦ Sym.ofFn (fun i : Fin l ↦ r (Fin.castLE hl i))) tL).toReal =
      ∑ s' : Sym (Fin m) l,
        dickePartialWeight m l n s s' * fockTransitionProb m l U s' tL := by
  have hcomp : (fun r : Fin n → Fin m ↦ Sym.ofFn (fun i : Fin l ↦ r (Fin.castLE hl i))) =
      Sym.ofFn ∘ (fun r i ↦ r (Fin.castLE hl i)) := rfl
  have hsum : ((PMF.map Sym.ofFn ((orderedOutputPMF m n U hU s).map
        (fun r i ↦ r (Fin.castLE hl i)))) tL).toReal =
      ∑ rL ∈ Finset.univ.filter (fun rL : Fin l → Fin m ↦ Sym.ofFn rL = tL),
        ((orderedOutputPMF m n U hU s).map (fun r i ↦ r (Fin.castLE hl i)) rL).toReal := by
    rw [PMF.map_apply, tsum_fintype, ← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    congr 1; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun rL _ ↦ by split_ifs with h1 h2 <;> simp_all [eq_comm]
  rw [hcomp, ← PMF.map_comp, hsum]
  simp_rw [orderedOutputPMF_map_take_toReal m l n hl hU s]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s' _ ↦ by
    rw [← Finset.mul_sum, fockTransitionProb_eq_sum_ordered m l hU s' tL]

end PartialTraceDicke

/-! ### 4. Non-Degenerate Two-Mode, Two-Photon Witness -/

section TwoModeWitness

private lemma permanent_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]

private lemma sym_ofFn_ne_of_mult {m n : ℕ} {f g : Fin n → Fin m} (i : Fin m)
    (h : (Finset.univ.filter fun a ↦ f a = i).card ≠
      (Finset.univ.filter fun a ↦ g a = i).card) :
    Sym.ofFn f ≠ Sym.ofFn g := fun heq ↦ h (by
  simpa [Sym.multiplicity_ofFn] using congrArg (fun u : Sym (Fin m) n ↦ u.multiplicity i) heq)

/-- Concrete $m = 2, n = 2$ bosonic Fock witness: `Sym (Fin 2) 2` has cardinality `3`, the
balanced $50{:}50$ beam splitter exhibits Hong--Ou--Mandel bunching (`0`, `1/2`, `1/2`), and
tracing out the second particle from the coincidence Dicke state `|[0, 1]⟩⟨[0, 1]|` yields the
rank-two maximally mixed single-photon state `(1/2)|[0]⟩⟨[0]| + (1/2)|[1]⟩⟨[1]|`. -/
theorem witnessFockSymmetric_twoPhoton :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)
    let s11 : Sym (Fin 2) 2 := Sym.ofFn ![0, 1]
    let s20 : Sym (Fin 2) 2 := Sym.ofFn ![0, 0]
    let s02 : Sym (Fin 2) 2 := Sym.ofFn ![1, 1]
    Fintype.card (Sym (Fin 2) 2) = 3 ∧
      B ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      fockTransitionProb 2 2 B s11 s11 = 0 ∧
      fockTransitionProb 2 2 B s11 s20 = 1 / 2 ∧
      fockTransitionProb 2 2 B s11 s02 = 1 / 2 ∧
      partialTraceLastParticles 2 1 2 (by omega) (dickeState 2 2 s11) =
        ((1 / 2 : ℝ) : ℂ) • dickeState 2 1 (Sym.ofFn ![0]) +
          ((1 / 2 : ℝ) : ℂ) • dickeState 2 1 (Sym.ofFn ![1]) := by
  intro B s11 s20 s02
  have hsq2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hB00 : B 0 0 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB01 : B 0 1 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB10 : B 1 0 = (1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB11 : B 1 1 = -(1 / Real.sqrt 2 : ℂ) := by simp [B]
  have hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hB00, hB01, hB10, hB11, star_neg,
        star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, ↓reduceIte]
    · rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
          2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2]; norm_num
    · rw [ite_eq_right (by decide)]; ring
    · rw [ite_eq_right (by decide)]; ring
    · rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
          -(1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) =
          2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2]; norm_num
  have hs11_m0 : s11.multiplicity 0 = 1 := by rw [Sym.multiplicity_ofFn]; decide
  have hs11_m1 : s11.multiplicity 1 = 1 := by rw [Sym.multiplicity_ofFn]; decide
  have hs11 : s11.multiplicityFactorial = 1 := by
    rw [s11.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hs11_m0, hs11_m1]; rfl
  have hs20 : s20.multiplicityFactorial = 2 := by
    have hm0 : s20.multiplicity 0 = 2 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s20.multiplicity 1 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s20.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hm0, hm1]; rfl
  have hs02 : s02.multiplicityFactorial = 2 := by
    have hm0 : s02.multiplicity 0 = 0 := by rw [Sym.multiplicity_ofFn]; decide
    have hm1 : s02.multiplicity 1 = 2 := by rw [Sym.multiplicity_ofFn]; decide
    rw [s02.multiplicityFactorial_eq_prod_factorial, Fin.prod_univ_two, hm0, hm1]; rfl
  have hperm : ∀ r c : Fin 2 → Fin 2, B.repeatedPermanent (Sym.ofFn r) (Sym.ofFn c) =
      B (r 0) (c 0) * B (r 1) (c 1) + B (r 1) (c 0) * B (r 0) (c 1) := fun r c ↦ by
    rw [Matrix.repeatedPermanent_ofFn, permanent_fin_two]; rfl
  refine ⟨by decide, hB, ?_, ?_, ?_, ?_⟩
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, hs11]
    simp only [s11, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hB00, hB01, hB10, hB11]
    norm_num
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, hs11, hs20]
    simp only [s11, s20, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hB00, hB01]
    rw [show (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
        (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
        2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) by ring, hsq2, div_self (by norm_num),
      norm_one]; norm_num
  · rw [fockTransitionProb_eq_normSq_repeatedPermanent, hs11, hs02]
    simp only [s11, s02, hperm, Matrix.cons_val_zero, Matrix.cons_val_one, hB10, hB11]
    rw [show (1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) +
        (1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) =
        -(2 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) by ring, hsq2, div_self (by norm_num),
      norm_neg, norm_one]; norm_num
  · rw [partialTraceLastParticles_dickeState]
    have huniv : (Finset.univ : Finset (Sym (Fin 2) 1)) = {Sym.ofFn ![0], Sym.ofFn ![1]} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      obtain ⟨f, rfl⟩ := Sym.ofFn_surjective x
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, f 0 = a := ⟨f 0, rfl⟩
      fin_cases a
      · left; congr 1; ext i; fin_cases i; simp [ha]
      · right; congr 1; ext i; fin_cases i; simp [ha]
    rw [huniv, Finset.sum_pair (sym_ofFn_ne_of_mult 0 (by decide))]
    have hm00 : (Sym.ofFn ![0] : Sym (Fin 2) 1).multiplicity 0 = 1 := by
      rw [Sym.multiplicity_ofFn]; decide
    have hm01 : (Sym.ofFn ![0] : Sym (Fin 2) 1).multiplicity 1 = 0 := by
      rw [Sym.multiplicity_ofFn]; decide
    have hm10 : (Sym.ofFn ![1] : Sym (Fin 2) 1).multiplicity 0 = 0 := by
      rw [Sym.multiplicity_ofFn]; decide
    have hm11 : (Sym.ofFn ![1] : Sym (Fin 2) 1).multiplicity 1 = 1 := by
      rw [Sym.multiplicity_ofFn]; decide
    have hw0 : dickePartialWeight 2 1 2 s11 (Sym.ofFn ![0]) = 1 / 2 := by
      have hle : ∀ i : Fin 2, (Sym.ofFn ![0] : Sym (Fin 2) 1).multiplicity i ≤
          s11.multiplicity i := fun i ↦ by fin_cases i <;> simp [hm00, hm01, hs11_m0, hs11_m1]
      rw [dickePartialWeight_apply, ite_eq_left hle]
      norm_num [Fin.prod_univ_two, hm00, hm01, hs11_m0, hs11_m1]
    have hw1 : dickePartialWeight 2 1 2 s11 (Sym.ofFn ![1]) = 1 / 2 := by
      have hle : ∀ i : Fin 2, (Sym.ofFn ![1] : Sym (Fin 2) 1).multiplicity i ≤
          s11.multiplicity i := fun i ↦ by fin_cases i <;> simp [hm10, hm11, hs11_m0, hs11_m1]
      rw [dickePartialWeight_apply, ite_eq_left hle]
      norm_num [Fin.prod_univ_two, hm10, hm11, hs11_m0, hs11_m1]
    rw [hw0, hw1]

end TwoModeWitness

end PaperLib.LinearOptics
