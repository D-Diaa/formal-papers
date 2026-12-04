module

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.Meta.Megatheorem
public import TauCeti.Topology.Algebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Tensor Powers, CPTP Kraus Channels, Diamond Distance, and Random Purifications

This module formalizes finite-dimensional `m`-copy tensor powers of vectors and density matrices,
CPTP quantum channels in Kraus form (`PaperLib.Quantum.KrausChannel`), Stinespring CPTP channels
implemented by `Cslib.Quantum.Circuit` (`PaperLib.Quantum.KrausChannel.ofCircuit`), diamond
distance (`PaperLib.Quantum.diamondDist`), rank-`r` purifications and Haar-random purification
states (`PaperLib.Quantum.haarPurificationState`), the random purification channel theorem
(`PaperLib.Quantum.randomPurificationChannel`, Pelecanos–Spilecki–Tang–Wright, FOCS 2025;
Tang–Wright–Zhandry 2025; Girardi–Mele–Lami 2025), unconditional proofs of the exact `r = 1`
(arbitrary `m`) and `m = 1` (arbitrary `r ≥ 1`) boundary regimes, and sharpness/non-vacuity
theorems under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.tensorPowerVec`, `PaperLib.Quantum.tensorPowerMat`: `m`-fold tensor powers
  `ψ^{⊗ m}` and `ρ^{⊗ m}` on finite bases.
* `PaperLib.Quantum.KrausChannel`: completely positive trace-preserving (CPTP) maps in Kraus form,
  with `apply`, `kroneckerId`, `comp`, `ofEmbedding`, `decodeEmbedding`, `ofCircuit`, and
  `ofCircuitEncoded`.
* `PaperLib.Quantum.binaryEmbedding`: canonical binary encoding
  `Fin r ↪ (Fin (Nat.clog 2 r) → Bool)`.
* `PaperLib.Quantum.diamondDist`: diamond norm distance `d_⋄(Φ, Ψ)` between CPTP channels.
* `PaperLib.Quantum.localUnitaryAct`, `PaperLib.Quantum.haarPurificationState`,
  `PaperLib.Quantum.HasRankRPurification`: local purifying unitary action `(I ⊗ U) ψ`, Haar-random
  purification state `𝔼_{U ~ Haar}[|(I ⊗ U) ψ₀⟩⟨(I ⊗ U) ψ₀|^{⊗ m}]`, and rank-`r` purifications.

## Main results

* `PaperLib.Quantum.isDensityMatrix_tensorPowerMat`: `ρ^{⊗ m}` is a density matrix whenever `ρ` is.
* `PaperLib.Quantum.KrausChannel.apply_isDensityMatrix`,
  `PaperLib.Quantum.KrausChannel.traceDistance_apply_le`, and
  `PaperLib.Quantum.KrausChannel.ofCircuit_nil_apply`: density-matrix preservation, data
  processing, and empty-circuit identity law for CPTP Kraus channels.
* `PaperLib.Quantum.traceDistance_apply_le_diamondDist`: operational bound
  `D_tr(Φ(σ), Ψ(σ)) ≤ d_⋄(Φ, Ψ)`.
* `PaperLib.Quantum.exists_hasRankRPurification`: every density matrix `ρ` with `ρ.rank ≤ r`
  admits a unit purification in `ℂ^{ι × Fin r}`.
* `PaperLib.Quantum.randomPurificationChannel`: existence and `poly(m, log d, log r, log(1 / ε))`
  2-local quantum-circuit realizability of the `m`-copy random purification channel in diamond
  distance (`megatheorem`; Pelecanos–Spilecki–Tang–Wright, FOCS 2025).
* `PaperLib.Quantum.randomPurificationChannel_rank_one_unconditional` and
  `PaperLib.Quantum.randomPurificationChannel_one_copy_unconditional`: unconditional proofs under
  standard Lean axioms of exact random purification channels for `r = 1` (all `m`) and `m = 1`
  (all `r ≥ 1`).
* `PaperLib.Quantum.not_exists_hasRankRPurification_maximallyMixed` and
  `PaperLib.Quantum.half_le_diamondDist_ofCircuitEncoded_nil`: sharpness of the rank bound and
  non-vacuity of the circuit-realization diamond-distance lower bound under standard Lean axioms.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, Chapter 8.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, Sections 2.2
  and 3.3.
* A. Pelecanos, J. Spilecki, E. Tang, and J. Wright, *Mixed state tomography reduces to pure state
  tomography*, in *Proceedings of the 66th Annual IEEE Symposium on Foundations of Computer Science
  (FOCS 2025)*, 2025 (`arXiv:2511.15806`).
* E. Tang, J. Wright, and M. Zhandry, *Conjugate queries can help*, `arXiv:2510.07622`, 2025.
* F. Girardi, F. A. Mele, and L. Lami, *Random purification channel made simple*,
  `arXiv:2511.23451`, 2025.
-/

public section

universe u

namespace PaperLib.Quantum

open Matrix Finset Cslib.Quantum MeasureTheory
open scoped BigOperators ComplexOrder ENNReal Kronecker MatrixOrder

/-! ### Tensor powers of vectors and matrices -/

/-- `m`-fold tensor power `ψ^{⊗ m} ∈ ℂ^{Fin m → ι}` of a vector `ψ ∈ ℂ^ι`. -/
noncomputable def tensorPowerVec {ι : Type*} (m : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin m → ι) :=
  WithLp.toLp 2 fun f ↦ ∏ t : Fin m, ψ.ofLp (f t)

/-- Coordinate formula for `tensorPowerVec`. -/
@[simp]
theorem tensorPowerVec_apply {ι : Type*} (m : ℕ) (ψ : EuclideanSpace ℂ ι) (f : Fin m → ι) :
    (tensorPowerVec m ψ).ofLp f = ∏ t : Fin m, ψ.ofLp (f t) := by
  rw [tensorPowerVec]

/-- Inner product of `m`-fold tensor powers factorizes as `⟨ψ, φ⟩^m`. -/
theorem inner_tensorPowerVec {ι : Type*} [Fintype ι] (m : ℕ)
    (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (tensorPowerVec m ψ) (tensorPowerVec m φ) = (inner ℂ ψ φ) ^ m := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, tensorPowerVec_apply,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _t x ↦ φ.ofLp x * star (ψ.ofLp x)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The `m`-fold tensor power of a unit vector has unit norm. -/
theorem norm_tensorPowerVec {ι : Type*} [Fintype ι] (m : ℕ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖tensorPowerVec m ψ‖ = 1 := by
  have h := congrArg Complex.re (inner_tensorPowerVec m ψ ψ)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hψ] at h
  norm_num [← Complex.ofReal_pow] at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (tensorPowerVec m ψ)]

/-- `m`-fold tensor power `ρ^{⊗ m} ∈ ℂ^{(Fin m → ι) × (Fin m → ι)}` of a matrix `ρ ∈ ℂ^{ι × ι}`. -/
@[expose] def tensorPowerMat {ι : Type*} (m : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  fun f g ↦ ∏ t : Fin m, ρ (f t) (g t)

/-- Entrywise product formula for `tensorPowerMat`. -/
theorem tensorPowerMat_apply {ι : Type*} (m : ℕ) (ρ : Matrix ι ι ℂ) (f g : Fin m → ι) :
    tensorPowerMat m ρ f g = ∏ t : Fin m, ρ (f t) (g t) :=
  rfl

/-- Tensor power of a pure state equals the pure state of the tensor-power vector. -/
theorem tensorPowerMat_pureState {ι : Type*} (m : ℕ) (ψ : EuclideanSpace ℂ ι) :
    tensorPowerMat m (pureState ψ) = pureState (tensorPowerVec m ψ) := by
  ext f g
  simp [tensorPowerMat_apply, pureState_apply, tensorPowerVec_apply, star_prod,
    Finset.prod_mul_distrib]

/-- Trace of `ρ^{⊗ m}` equals `(tr ρ)^m`. -/
theorem trace_tensorPowerMat {ι : Type*} [Fintype ι] (m : ℕ) (ρ : Matrix ι ι ℂ) :
    (tensorPowerMat m ρ).trace = ρ.trace ^ m := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowerMat_apply]
  rw [← Fintype.prod_sum (fun _t x ↦ ρ x x), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Tensor powers preserve positive semidefiniteness. -/
theorem posSemidef_tensorPowerMat {ι : Type*} [Finite ι] (m : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (tensorPowerMat m ρ).PosSemidef := by
  cases nonempty_fintype ι
  classical
  have hsqrt_sq : CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
    have hherm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    rw [hherm, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  let S : Matrix (Fin m → ι) (Fin m → ι) ℂ := tensorPowerMat m (CFC.sqrt ρ)
  have hSS : S * Sᴴ = tensorPowerMat m ρ := by
    ext f g
    simp only [Matrix.mul_apply, conjTranspose_apply, S, tensorPowerMat_apply, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t k ↦ CFC.sqrt ρ (f t) k * star (CFC.sqrt ρ (g t) k))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hmul := congrFun (congrFun hsqrt_sq (f t)) (g t)
    simpa [Matrix.mul_apply, conjTranspose_apply] using hmul
  rw [← hSS]
  exact posSemidef_self_mul_conjTranspose S

/-- Tensor powers preserve density matrices. -/
theorem isDensityMatrix_tensorPowerMat {ι : Type*} [Fintype ι] (m : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorPowerMat m ρ) :=
  ⟨posSemidef_tensorPowerMat m hρ.posSemidef,
    by rw [trace_tensorPowerMat, hρ.trace_eq_one, one_pow]⟩

/-! ### CPTP Kraus channels and diamond distance -/

/-- A **CPTP quantum channel** from `ℂ^ι` to `ℂ^κ` in Kraus representation
`Φ(ρ) = ∑_j K_j ρ K_jᴴ` with `∑_j K_jᴴ K_j = 1`. -/
structure KrausChannel (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  /-- Number of Kraus operators. -/
  arity : ℕ
  /-- Kraus operators `K_j : Matrix κ ι ℂ`. -/
  kraus : Fin arity → Matrix κ ι ℂ
  /-- Trace-preservation condition `∑_j K_jᴴ K_j = 1`. -/
  cptp : ∑ j : Fin arity, (kraus j)ᴴ * kraus j = 1

namespace KrausChannel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Apply a Kraus channel `Φ` to a matrix `ρ`. -/
@[expose] noncomputable def apply (Φ : KrausChannel ι κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ j : Fin Φ.arity, Φ.kraus j * ρ * (Φ.kraus j)ᴴ

/-- Explicit Kraus-sum formula for `KrausChannel.apply`. -/
theorem apply_eq_sum (Φ : KrausChannel ι κ) (ρ : Matrix ι ι ℂ) :
    Φ.apply ρ = ∑ j : Fin Φ.arity, Φ.kraus j * ρ * (Φ.kraus j)ᴴ :=
  rfl

/-- Tensor a channel `Φ` with the identity channel on `ℂ^ν` (`Φ ⊗ id_ν`). -/
noncomputable def kroneckerId (Φ : KrausChannel ι κ) (ν : Type*) [Fintype ν] [DecidableEq ν] :
    KrausChannel (ι × ν) (κ × ν) where
  arity := Φ.arity
  kraus j := Φ.kraus j ⊗ₖ (1 : Matrix ν ν ℂ)
  cptp := by
    have hterm (j : Fin Φ.arity) :
        (Φ.kraus j ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ * (Φ.kraus j ⊗ₖ (1 : Matrix ν ν ℂ)) =
          ((Φ.kraus j)ᴴ * Φ.kraus j) ⊗ₖ (1 : Matrix ν ν ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    simp_rw [hterm]
    have hsum : (∑ j : Fin Φ.arity, ((Φ.kraus j)ᴴ * Φ.kraus j) ⊗ₖ (1 : Matrix ν ν ℂ)) =
        (∑ j : Fin Φ.arity, (Φ.kraus j)ᴴ * Φ.kraus j) ⊗ₖ (1 : Matrix ν ν ℂ) := by
      ext ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul]
    rw [hsum, Φ.cptp, one_kronecker_one]

/-- Composition `Ψ ∘ Φ` of two `KrausChannel`s. -/
noncomputable def comp {ν : Type*} [DecidableEq κ] [Fintype ν]
    (Ψ : KrausChannel κ ν) (Φ : KrausChannel ι κ) : KrausChannel ι ν where
  arity := Ψ.arity * Φ.arity
  kraus p :=
    let ij := finProdFinEquiv.symm p
    Ψ.kraus ij.1 * Φ.kraus ij.2
  cptp := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hterm (a : Fin Ψ.arity) (b : Fin Φ.arity) :
        let ij := finProdFinEquiv.symm (finProdFinEquiv (a, b))
        (Ψ.kraus ij.1 * Φ.kraus ij.2)ᴴ * (Ψ.kraus ij.1 * Φ.kraus ij.2) =
          (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b := by
      simp [Equiv.symm_apply_apply, conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner (b : Fin Φ.arity) :
        (∑ a : Fin Ψ.arity, (Φ.kraus b)ᴴ * ((Ψ.kraus a)ᴴ * Ψ.kraus a) * Φ.kraus b) =
          (Φ.kraus b)ᴴ * Φ.kraus b := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, Ψ.cptp, Matrix.mul_one]
    simp_rw [hinner, Φ.cptp]

/-- Channel composition acts by functional composition on matrices. -/
theorem comp_apply {ν : Type*} [DecidableEq κ] [Fintype ν]
    (Ψ : KrausChannel κ ν) (Φ : KrausChannel ι κ) (ρ : Matrix ι ι ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  dsimp only [KrausChannel.apply, KrausChannel.comp]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, conjTranspose_mul]
  have hrhs (a : Fin Ψ.arity) :
      Ψ.kraus a * (∑ b : Fin Φ.arity, Φ.kraus b * ρ * (Φ.kraus b)ᴴ) * (Ψ.kraus a)ᴴ =
        ∑ b : Fin Φ.arity, (Ψ.kraus a * Φ.kraus b) * ρ * ((Φ.kraus b)ᴴ * (Ψ.kraus a)ᴴ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_assoc]
  simp_rw [hrhs]

/-- A CPTP Kraus channel maps density matrices to density matrices. -/
theorem apply_isDensityMatrix (Φ : KrausChannel ι κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) := by
  refine ⟨posSemidef_sum _ fun j _ ↦ hρ.posSemidef.mul_mul_conjTranspose_same (Φ.kraus j), ?_⟩
  rw [apply_eq_sum, trace_sum]
  have htr (j : Fin Φ.arity) :
      (Φ.kraus j * ρ * (Φ.kraus j)ᴴ).trace = (((Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [htr, ← trace_sum, ← Finset.sum_mul, Φ.cptp, Matrix.one_mul, hρ.trace_eq_one]

/-- Data-processing inequality for `KrausChannel.apply`. -/
theorem traceDistance_apply_le [DecidableEq κ] (Φ : KrausChannel ι κ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (Φ.apply ρ) (Φ.apply σ) ≤ traceDistance ρ σ :=
  Cslib.Quantum.traceDistance_kraus_le Finset.univ Φ.kraus Φ.cptp ρ σ

end KrausChannel

/-- **Diamond distance** `d_⋄(Φ, Ψ) = sup_{ρ ∈ D(ℂ^ι ⊗ ℂ^ι)} D_tr((Φ ⊗ id)(ρ), (Ψ ⊗ id)(ρ))`
between two CPTP quantum channels. -/
noncomputable def diamondDist {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ Ψ : KrausChannel ι κ) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ ∧
    r = traceDistance ((Φ.kroneckerId ι).apply ρ) ((Ψ.kroneckerId ι).apply ρ) }

/-- Self diamond distance vanishes identically. -/
@[simp]
theorem diamondDist_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : KrausChannel ι κ) :
    diamondDist Φ Φ = 0 := by
  dsimp only [diamondDist]
  set S : Set ℝ := { r : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ ∧
    r = traceDistance ((Φ.kroneckerId ι).apply ρ) ((Φ.kroneckerId ι).apply ρ) }
  by_cases hS : S.Nonempty
  · apply le_antisymm
    · refine csSup_le hS ?_
      rintro _ ⟨ρ, _, rfl⟩
      rw [Cslib.Quantum.traceDistance_self]
    · rcases hS with ⟨_, ρ, hρ, rfl⟩
      rw [← Cslib.Quantum.traceDistance_self ((Φ.kroneckerId ι).apply ρ)]
      refine le_csSup ⟨0, ?_⟩ ⟨ρ, hρ, rfl⟩
      rintro _ ⟨τ, _, rfl⟩
      rw [Cslib.Quantum.traceDistance_self]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]

/-- Operational distinguishability bound: for every input density matrix `σ` on a nonempty system,
`traceDistance (Φ.apply σ) (Ψ.apply σ) ≤ diamondDist Φ Ψ`. -/
theorem traceDistance_apply_le_diamondDist {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [DecidableEq κ] (Φ Ψ : KrausChannel ι κ)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    traceDistance (Φ.apply σ) (Ψ.apply σ) ≤ diamondDist Φ Ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let ρ : Matrix (ι × ι) (ι × ι) ℂ := σ ⊗ₖ pureState (ket i₀)
  have hρ : IsDensityMatrix ρ := by
    refine ⟨hσ.posSemidef.kronecker (posSemidef_pureState _), ?_⟩
    rw [Matrix.trace_kronecker, hσ.trace_eq_one, trace_pureState, norm_ket]
    norm_num
  have hkr (Θ : KrausChannel ι κ) :
      (Θ.kroneckerId ι).apply ρ = Θ.apply σ ⊗ₖ pureState (ket i₀) := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    simp only [KrausChannel.apply, KrausChannel.kroneckerId, ρ, Matrix.sum_apply,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, kroneckerMap_apply, ← Finset.sum_mul]
    rfl
  let V : Matrix (κ × ι) κ ℂ := Matrix.of fun kj k ↦ if kj.1 = k ∧ kj.2 = i₀ then 1 else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [Finset.sum_eq_single k₁ (fun k _ hne ↦ by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [V, hne]) (by simp)]
      rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ by simp [V, hne]) (by simp)]
      simp [V]
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : k = k₁
      · subst h1; simp [V, hk]
      · simp [V, h1]
  have hV_conj (A : Matrix κ κ ℂ) :
      V * A * Vᴴ = A ⊗ₖ pureState (ket i₀) := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    rw [Matrix.mul_apply, kroneckerMap_apply, pureState_apply, ket_apply]
    simp_rw [Matrix.mul_apply, conjTranspose_apply]
    by_cases hj₁ : j₁ = i₀ <;> by_cases hj₂ : j₂ = i₀
    · subst hj₁; subst hj₂
      rw [Finset.sum_eq_single k₂ (fun k _ hne ↦ by simp [V, hne.symm]) (by simp)]
      rw [Finset.sum_eq_single k₁ (fun k _ hne ↦ by simp [V, hne.symm]) (by simp)]
      simp [V]
    · simp [V, hj₁, hj₂]
    · simp [V, hj₁, hj₂]
    · simp [V, hj₁, hj₂]
  have htd_eq :
      traceDistance ((Φ.kroneckerId ι).apply ρ) ((Ψ.kroneckerId ι).apply ρ) =
        traceDistance (Φ.apply σ) (Ψ.apply σ) := by
    rw [hkr Φ, hkr Ψ, ← hV_conj (Φ.apply σ), ← hV_conj (Ψ.apply σ)]
    simpa only [densityConj_apply] using traceDistance_densityConj hV_iso (Φ.apply σ) (Ψ.apply σ)
  refine le_csSup ?_ ⟨ρ, hρ, htd_eq.symm⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact traceDistance_le_one ((Φ.kroneckerId ι).apply_isDensityMatrix hτ)
    ((Ψ.kroneckerId ι).apply_isDensityMatrix hτ)

/-! ### Local purifying unitaries, Haar-random purifications, and unconditional base cases -/

/-- Local unitary action `(I_ι ⊗ U) ψ` on the purifying register `ℂ^κ`. -/
@[expose] noncomputable def localUnitaryAct {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) : EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)

/-- Local purifying unitaries preserve Euclidean norm. -/
theorem norm_localUnitaryAct {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖localUnitaryAct U ψ‖ = ‖ψ‖ := by
  have hkr : (1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ) ∈ unitaryGroup (ι × κ) ℂ :=
    kronecker_mem_unitary (one_mem _) U.2
  change ‖toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) ψ‖ = ‖ψ‖
  exact (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hkr ψ

/-- Local purifying unitaries leave the reduced state on the first register invariant. -/
theorem partialTraceRight_localUnitaryAct {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : Matrix.unitaryGroup κ ℂ)
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    partialTraceRight (pureState (localUnitaryAct U ψ)) = partialTraceRight (pureState ψ) := by
  rw [partialTraceRight_pureState_eq_coefficients, partialTraceRight_pureState_eq_coefficients,
    localUnitaryAct, coefficients_one_kronecker, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix κ κ ℂ)ᵀ]
  have hUT : (U : Matrix κ κ ℂ)ᵀ * ((U : Matrix κ κ ℂ)ᵀ)ᴴ = 1 := by
    have hU' : (U : Matrix κ κ ℂ)ᵀ ∈ unitaryGroup κ ℂ :=
      Matrix.transpose_mem_unitaryGroup_iff.mpr U.2
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU'
  rw [hUT, Matrix.one_mul]

/-- Normalized Haar expectation `𝔼_{U ~ Haar(U(κ))}[ |(I ⊗ U) ψ₀⟩⟨(I ⊗ U) ψ₀|^{⊗ m} ]`
defining the `m`-copy uniform random purification state. -/
@[expose] noncomputable def haarPurificationState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : ℕ) (ψ₀ : EuclideanSpace ℂ (ι × κ)) :
    Matrix (Fin m → ι × κ) (Fin m → ι × κ) ℂ :=
  let : MeasurableSpace (Matrix.unitaryGroup κ ℂ) := borel (Matrix.unitaryGroup κ ℂ)
  have : BorelSpace (Matrix.unitaryGroup κ ℂ) := ⟨rfl⟩
  let μHaar : MeasureTheory.Measure (Matrix.unitaryGroup κ ℂ) :=
    MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)
  fun f g ↦ ∫ U : Matrix.unitaryGroup κ ℂ,
    tensorPowerMat m (pureState (localUnitaryAct U ψ₀)) f g ∂μHaar

/-- Existence of a unit purification `ψ₀ ∈ ℂ^{ι × Fin r}` for a density matrix `ρ` of rank at
most `r`. -/
@[expose] def HasRankRPurification {ι : Type*} [Fintype ι] (r : ℕ) (ρ : Matrix ι ι ℂ)
    (ψ₀ : EuclideanSpace ℂ (ι × Fin r)) : Prop :=
  ‖ψ₀‖ = 1 ∧ partialTraceRight (pureState ψ₀) = ρ

/-- Every density matrix `ρ` on `ℂ^ι` with `ρ.rank ≤ r` admits a unit purification
`ψ₀ ∈ EuclideanSpace ℂ (ι × Fin r)` satisfying `partialTraceRight (pureState ψ₀) = ρ`. -/
theorem exists_hasRankRPurification {ι : Type*} [Fintype ι]
    {r : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hrank : ρ.rank ≤ r) :
    ∃ ψ₀ : EuclideanSpace ℂ (ι × Fin r), HasRankRPurification r ρ ψ₀ := by
  classical
  let hH := hρ.posSemidef.isHermitian
  have hcard_le : Fintype.card {i : ι // hH.eigenvalues i ≠ 0} ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin, ← Matrix.rank_diagonal, ← hH.rank_eq_rank_diagonal]
    exact hrank
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let ψ₀ : EuclideanSpace ℂ (ι × Fin r) :=
    WithLp.toLp 2 fun xj ↦
      ∑ s : {i : ι // hH.eigenvalues i ≠ 0},
        if emb s = xj.2 then ((Real.sqrt (hH.eigenvalues s.1) : ℝ) : ℂ) * U xj.1 s.1 else 0
  have hpt : partialTraceRight (pureState ψ₀) = ρ := by
    ext x y
    rw [partialTraceRight_apply]
    have hterm_j (j : Fin r) :
        pureState ψ₀ (x, j) (y, j) =
          ∑ s : {i : ι // hH.eigenvalues i ≠ 0},
            if emb s = j then
              ((hH.eigenvalues s.1 : ℝ) : ℂ) * U x s.1 * star (U y s.1)
            else 0 := by
      rw [pureState_apply]
      by_cases hex : ∃ s : {i : ι // hH.eigenvalues i ≠ 0}, emb s = j
      · rcases hex with ⟨s₀, hs₀⟩
        have h1 : ψ₀.ofLp (x, j) = ((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) * U x s₀.1 := by
          change (∑ s : {i : ι // hH.eigenvalues i ≠ 0}, _) = _
          rw [Finset.sum_eq_single s₀
            (fun s _ hne ↦ by simp [hs₀ ▸ emb.injective.ne hne]) (by simp)]
          simp [hs₀]
        have h2 : ψ₀.ofLp (y, j) = ((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) * U y s₀.1 := by
          change (∑ s : {i : ι // hH.eigenvalues i ≠ 0}, _) = _
          rw [Finset.sum_eq_single s₀
            (fun s _ hne ↦ by simp [hs₀ ▸ emb.injective.ne hne]) (by simp)]
          simp [hs₀]
        rw [h1, h2, Finset.sum_eq_single s₀
          (fun s _ hne ↦ by simp [hs₀ ▸ emb.injective.ne hne]) (by simp)]
        simp only [hs₀, ↓reduceIte, star_mul']
        have hstar_sqrt : star (((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ)) =
            ((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hstar_sqrt]
        have heig_nn : 0 ≤ hH.eigenvalues s₀.1 := hρ.posSemidef.eigenvalues_nonneg s₀.1
        have hsq : (((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) *
            ((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ)) = ((hH.eigenvalues s₀.1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt heig_nn]
        calc
          (((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) * U x s₀.1) *
              (((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) * star (U y s₀.1))
              = (((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ) *
                  ((Real.sqrt (hH.eigenvalues s₀.1) : ℝ) : ℂ)) * U x s₀.1 * star (U y s₀.1) := by
                ring
          _ = ((hH.eigenvalues s₀.1 : ℝ) : ℂ) * U x s₀.1 * star (U y s₀.1) := by rw [hsq]
      · push Not at hex
        have h1 : ψ₀.ofLp (x, j) = 0 := by
          change (∑ s : {i : ι // hH.eigenvalues i ≠ 0}, _) = 0
          exact Finset.sum_eq_zero fun s _ ↦ by simp [hex s]
        rw [h1, zero_mul, eq_comm]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hex s]
    simp_rw [hterm_j]
    rw [Finset.sum_comm]
    have hsum_s :
        (∑ s : {i : ι // hH.eigenvalues i ≠ 0},
          ∑ j : Fin r,
            if emb s = j then ((hH.eigenvalues s.1 : ℝ) : ℂ) * U x s.1 * star (U y s.1) else 0) =
        ∑ i : ι, U x i * ((hH.eigenvalues i : ℝ) : ℂ) * star (U y i) := by
      have hinner (s : {i : ι // hH.eigenvalues i ≠ 0}) :
          (∑ j : Fin r,
            if emb s = j then ((hH.eigenvalues s.1 : ℝ) : ℂ) * U x s.1 * star (U y s.1) else 0) =
          U x s.1 * ((hH.eigenvalues s.1 : ℝ) : ℂ) * star (U y s.1) := by
        rw [Finset.sum_ite_eq Finset.univ (emb s)]
        simp [mul_comm]
      simp_rw [hinner]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i : ι ↦ hH.eigenvalues i ≠ 0)
        (fun _ ↦ by simp) (fun i ↦ U x i * ((hH.eigenvalues i : ℝ) : ℂ) * star (U y i))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
    rw [hsum_s]
    have hspec := congrFun (congrFun hH.spectral_theorem x) y
    conv_rhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply]
    change _ =
      ((U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) * star U :
        Matrix ι ι ℂ)) x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, Function.comp_apply]
    rfl
  have hnorm : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      have htr1 := congrArg Complex.re (trace_pureState ψ₀)
      have htr2 := congrArg Complex.re (trace_partialTraceRight (pureState ψ₀))
      rw [hpt, hρ.trace_eq_one, Complex.one_re] at htr2
      rw [← htr2, Complex.ofReal_re] at htr1
      exact htr1.symm
    nlinarith [norm_nonneg ψ₀]
  exact ⟨ψ₀, hnorm, hpt⟩

private lemma continuous_localUnitaryAct_entry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ψ₀ : EuclideanSpace ℂ (ι × κ)) (xj : ι × κ) :
    Continuous fun U : Matrix.unitaryGroup κ ℂ ↦ (localUnitaryAct U ψ₀).ofLp xj := by
  have heq : (fun U : Matrix.unitaryGroup κ ℂ ↦ (localUnitaryAct U ψ₀).ofLp xj) =
      fun U : Matrix.unitaryGroup κ ℂ ↦ ∑ b : κ, (U : Matrix κ κ ℂ) xj.2 b * ψ₀.ofLp (xj.1, b) := by
    funext U
    change (((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) *ᵥ ψ₀.ofLp) xj = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xj.1
      (fun x' _ hne ↦ Finset.sum_eq_zero fun b _ ↦ by simp [kroneckerMap_apply, Ne.symm hne])
      (by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [kroneckerMap_apply]
  rw [heq]
  have hsum (s : Finset κ) :
      Continuous fun U : Matrix.unitaryGroup κ ℂ ↦
        ∑ b ∈ s, (U : Matrix κ κ ℂ) xj.2 b * ψ₀.ofLp (xj.1, b) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      have hval : Continuous (fun U : Matrix.unitaryGroup κ ℂ ↦ (U.1 : κ → κ → ℂ)) :=
        continuous_subtype_val
      have hu : Continuous fun U : Matrix.unitaryGroup κ ℂ ↦ (U : Matrix κ κ ℂ) xj.2 b :=
        (continuous_apply b).comp ((continuous_apply xj.2).comp hval)
      have h1 : Continuous fun U : Matrix.unitaryGroup κ ℂ ↦
          (U : Matrix κ κ ℂ) xj.2 b * ψ₀.ofLp (xj.1, b) :=
        Continuous.mul hu continuous_const
      exact h1.add ih
  exact hsum Finset.univ

/-- Entrywise continuity of `U ↦ |(I ⊗ U) ψ₀⟩⟨(I ⊗ U) ψ₀|^{⊗ m}` on the unitary group. -/
theorem continuous_tensorPowerMat_pureState_localUnitaryAct {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (m : ℕ)
    (ψ₀ : EuclideanSpace ℂ (ι × κ)) (f g : Fin m → ι × κ) :
    Continuous fun U : Matrix.unitaryGroup κ ℂ ↦
      tensorPowerMat m (pureState (localUnitaryAct U ψ₀)) f g := by
  have hprod (s : Finset (Fin m)) :
      Continuous fun U : Matrix.unitaryGroup κ ℂ ↦
        ∏ t ∈ s, (localUnitaryAct U ψ₀).ofLp (f t) * star ((localUnitaryAct U ψ₀).ofLp (g t)) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((continuous_localUnitaryAct_entry ψ₀ (f a)).mul
        (continuous_localUnitaryAct_entry ψ₀ (g a)).star).mul ih
  simpa only [tensorPowerMat_apply, pureState_apply] using hprod Finset.univ

/-! ### Binary encodings, Stinespring circuit channels, and the random purification theorem -/

private lemma testBit_eq_of_lt_pow {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ j : Fin w, a.testBit j.1 = b.testBit j.1) : a = b := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < w
  · exact h ⟨i, hi⟩
  · have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (ha.trans_le hpow), Nat.div_eq_of_lt (hb.trans_le hpow)]

/-- Canonical binary encoding `Fin r ↪ (Fin (Nat.clog 2 r) → Bool)` sending `a < r` to its
`⌈log₂ r⌉`-bit binary representation. -/
def binaryEmbedding (r : ℕ) : Fin r ↪ (Fin (Nat.clog 2 r) → Bool) where
  toFun a j := a.1.testBit j.1
  inj' a b h := by
    apply Fin.ext
    have hpow : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by norm_num) r
    exact testBit_eq_of_lt_pow (a.2.trans_le hpow) (b.2.trans_le hpow) fun j ↦ congrFun h j

/-- Bitwise evaluation of `binaryEmbedding`. -/
theorem binaryEmbedding_apply (r : ℕ) (a : Fin r) (j : Fin (Nat.clog 2 r)) :
    binaryEmbedding r a j = a.1.testBit j.1 := by
  rw [binaryEmbedding]
  rfl

private def appendBitsEquiv (a b : ℕ) :
    (Fin a → Bool) × (Fin b → Bool) ≃ (Fin (a + b) → Bool) where
  toFun xy i := if h : i.1 < a then xy.1 ⟨i.1, h⟩ else xy.2 ⟨i.1 - a, by omega⟩
  invFun z := (fun i ↦ z ⟨i.1, by omega⟩, fun j ↦ z ⟨a + j.1, by omega⟩)
  left_inv xy := by
    apply Prod.ext
    · ext i
      simp [i.2]
    · ext j
      have hnot : ¬(a + j.1 < a) := by omega
      have hsub : a + j.1 - a = j.1 := by omega
      simp [hnot, hsub]
  right_inv z := by
    ext i
    by_cases hi : i.1 < a
    · simp [hi]
    · have hadd : a + (i.1 - a) = i.1 := by omega
      simp [hi, hadd]

private def copyQubitEmbedding {ι : Type*} {n_d : ℕ}
    (e_in : ι ↪ (Fin n_d → Bool)) (m : ℕ) :
    (Fin m → ι) ↪ (Fin (m * n_d) → Bool) where
  toFun f p :=
    let tj := finProdFinEquiv.symm p
    e_in (f tj.1) tj.2
  inj' f g h := by
    ext t
    apply e_in.injective
    ext j
    have hp := congrFun h (finProdFinEquiv (t, j))
    simpa [Equiv.symm_apply_apply] using hp

private def purifSingleEmbedding {ι : Type*} {n_d : ℕ}
    (e_in : ι ↪ (Fin n_d → Bool)) (r : ℕ) :
    (ι × Fin r) ↪ (Fin (n_d + Nat.clog 2 r) → Bool) where
  toFun xa := appendBitsEquiv n_d (Nat.clog 2 r) (e_in xa.1, binaryEmbedding r xa.2)
  inj' xa yb h := by
    have hprod := (appendBitsEquiv n_d (Nat.clog 2 r)).injective h
    exact Prod.ext (e_in.injective (congrArg Prod.fst hprod))
      ((binaryEmbedding r).injective (congrArg Prod.snd hprod))

namespace KrausChannel

/-- Isometric single-Kraus encoding channel `ρ ↦ V_e ρ V_eᴴ` induced by an injective basis
embedding `e : α ↪ β`. -/
noncomputable def ofEmbedding {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ↪ β) : KrausChannel α β where
  arity := 1
  kraus _ := Matrix.of fun b a ↦ if e a = b then 1 else 0
  cptp := by
    rw [Fin.sum_univ_one]
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [conjTranspose_apply, of_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single (e a₁) (fun b _ hne ↦ by simp [hne.symm]) (by simp)]
      simp
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : e a₁ = b
      · subst h1
        simp [e.injective.ne (Ne.symm ha)]
      · simp [h1]

/-- CPTP decoding channel `ℂ^α → ℂ^β` inverting an injective embedding `e : β ↪ α` on its image
and resetting the orthogonal complement `img(e)ᶜ` to the pure state `|b₀⟩⟨b₀|`. -/
noncomputable def decodeEmbedding {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : β ↪ α) (b₀ : β) : KrausChannel α β :=
  let eα : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let K_in : Matrix β α ℂ := Matrix.of fun b a ↦ if e b = a then 1 else 0
  let K_out (a₀ : α) : Matrix β α ℂ :=
    Matrix.of fun b a ↦ if (∀ b' : β, e b' ≠ a₀) ∧ b = b₀ ∧ a = a₀ then 1 else 0
  { arity := Fintype.card α + 1
    kraus := Fin.lastCases K_in (fun k ↦ K_out (eα k))
    cptp := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      ext a₁ a₂
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
      rw [Equiv.sum_comp eα (fun a₀ ↦ ((K_out a₀)ᴴ * K_out a₀) a₁ a₂)]
      have hK_in : (K_inᴴ * K_in) a₁ a₂ = if (∃ b : β, e b = a₁) ∧ a₁ = a₂ then 1 else 0 := by
        rw [Matrix.mul_apply]
        simp_rw [conjTranspose_apply, K_in, of_apply]
        by_cases hex : ∃ b : β, e b = a₁
        · rcases hex with ⟨b, hb⟩
          rw [Finset.sum_eq_single b
            (fun b' _ hne ↦ by simp [hb ▸ e.injective.ne hne]) (by simp)]
          by_cases ha : a₁ = a₂
          · subst ha
            have hex' : ∃ b : β, e b = a₁ := ⟨b, hb⟩
            simp [hb, hex']
          · simp [hb, ha]
        · simp only [hex, false_and, ↓reduceIte]
          push Not at hex
          exact Finset.sum_eq_zero fun b _ ↦ by simp [hex b]
      have hK_out (a₀ : α) :
          ((K_out a₀)ᴴ * K_out a₀) a₁ a₂ =
            if (∀ b' : β, e b' ≠ a₀) ∧ a₁ = a₀ ∧ a₂ = a₀ then 1 else 0 := by
        rw [Matrix.mul_apply]
        simp_rw [conjTranspose_apply, K_out, of_apply]
        by_cases hcond : (∀ b' : β, e b' ≠ a₀) ∧ a₁ = a₀ ∧ a₂ = a₀
        · rcases hcond with ⟨hmiss, h1, h2⟩
          rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ by simp [hne]) (by simp)]
          simp [hmiss, h1, h2]
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hb : b = b₀
          · subst hb
            by_cases hmiss : ∀ b' : β, e b' ≠ a₀
            · by_cases h1 : a₁ = a₀
              · have h2 : a₂ ≠ a₀ := fun h2 ↦ hcond ⟨hmiss, h1, h2⟩
                simp [hmiss, h1, h2]
              · simp [hmiss, h1]
            · simp [hmiss]
          · simp [hb]
      simp_rw [hK_out]
      rw [Finset.sum_eq_single a₁
        (fun a₀ _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      rw [hK_in]
      by_cases ha : a₁ = a₂
      · subst ha
        by_cases hex : ∃ b : β, e b = a₁
        · have hnot : ¬(∀ b' : β, e b' ≠ a₁) := by push Not; exact hex
          simp [hex, hnot]
        · have hall : ∀ b' : β, e b' ≠ a₁ := by push Not at hex; exact hex
          simp [hall]
      · simp [ha, Ne.symm ha] }

/-- Stinespring CPTP quantum channel implemented by a qubit circuit `C : Cslib.Quantum.Circuit N`
with `n_in` input qubits, `n_anc` zero-initialized ancilla qubits, `n_out` output qubits, and
`n_trash` traced-out environment qubits (`n_in + n_anc = n_out + n_trash`):
`Φ_C(ρ) = Tr_{n_trash}(U_C (ρ ⊗ |0^{n_anc}⟩⟨0^{n_anc}}|) U_Cᴴ)`. -/
noncomputable def ofCircuit {n_in n_anc n_out n_trash : ℕ}
    (hN : n_in + n_anc = n_out + n_trash)
    (C : Cslib.Quantum.Circuit (n_out + n_trash)) :
    KrausChannel (Fin n_in → Bool) (Fin n_out → Bool) :=
  let castIn : (Fin (n_in + n_anc) → Bool) ≃ (Fin (n_out + n_trash) → Bool) :=
    Equiv.arrowCongr (finCongr hN) (Equiv.refl Bool)
  let eTrash : Fin (2 ^ n_trash) ≃ (Fin n_trash → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin, Fintype.card_bool])).symm
  { arity := 2 ^ n_trash
    kraus j := Matrix.of fun y x ↦
      C.matrix.1 (appendBitsEquiv n_out n_trash (y, eTrash j))
        (castIn (appendBitsEquiv n_in n_anc (x, fun _ ↦ false)))
    cptp := by
      ext x₁ x₂
      rw [Matrix.sum_apply, Matrix.one_apply]
      let z₁ := castIn (appendBitsEquiv n_in n_anc (x₁, fun _ ↦ false))
      let z₂ := castIn (appendBitsEquiv n_in n_anc (x₂, fun _ ↦ false))
      have hterm (j : Fin (2 ^ n_trash)) :
          (((Matrix.of fun y x ↦
              C.matrix.1 (appendBitsEquiv n_out n_trash (y, eTrash j))
                (castIn (appendBitsEquiv n_in n_anc (x, fun _ ↦ false))))ᴴ *
            (Matrix.of fun y x ↦
              C.matrix.1 (appendBitsEquiv n_out n_trash (y, eTrash j))
                (castIn (appendBitsEquiv n_in n_anc (x, fun _ ↦ false))))) x₁ x₂) =
          ∑ y : Fin n_out → Bool,
            star (C.matrix.1 (appendBitsEquiv n_out n_trash (y, eTrash j)) z₁) *
              C.matrix.1 (appendBitsEquiv n_out n_trash (y, eTrash j)) z₂ := by
        rw [Matrix.mul_apply]
        rfl
      simp_rw [hterm]
      rw [Equiv.sum_comp eTrash fun e ↦ ∑ y : Fin n_out → Bool,
        star (C.matrix.1 (appendBitsEquiv n_out n_trash (y, e)) z₁) *
          C.matrix.1 (appendBitsEquiv n_out n_trash (y, e)) z₂]
      rw [Finset.sum_comm]
      have hprod_sum :
          (∑ y : Fin n_out → Bool, ∑ e : Fin n_trash → Bool,
            star (C.matrix.1 (appendBitsEquiv n_out n_trash (y, e)) z₁) *
              C.matrix.1 (appendBitsEquiv n_out n_trash (y, e)) z₂) =
          ∑ ye : (Fin n_out → Bool) × (Fin n_trash → Bool),
            star (C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₁) *
              C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₂ :=
        (Fintype.sum_prod_type fun ye : (Fin n_out → Bool) × (Fin n_trash → Bool) ↦
          star (C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₁) *
            C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₂).symm
      rw [hprod_sum]
      have hsum :
          (∑ ye : (Fin n_out → Bool) × (Fin n_trash → Bool),
            star (C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₁) *
              C.matrix.1 (appendBitsEquiv n_out n_trash ye) z₂) =
          ∑ z : Fin (n_out + n_trash) → Bool, star (C.matrix.1 z z₁) * C.matrix.1 z z₂ :=
        Equiv.sum_comp (appendBitsEquiv n_out n_trash) fun z ↦
          star (C.matrix.1 z z₁) * C.matrix.1 z z₂
      rw [hsum]
      have hunit : (C.matrix.1ᴴ * C.matrix.1) z₁ z₂ = (1 : Matrix _ _ ℂ) z₁ z₂ := by
        have hU := Matrix.mem_unitaryGroup_iff'.mp C.matrix.2
        simpa only [star_eq_conjTranspose] using congrFun (congrFun hU z₁) z₂
      have hmul : (∑ z : Fin (n_out + n_trash) → Bool,
          star (C.matrix.1 z z₁) * C.matrix.1 z z₂) = (C.matrix.1ᴴ * C.matrix.1) z₁ z₂ := by
        rw [Matrix.mul_apply]
        rfl
      rw [hmul, hunit, Matrix.one_apply]
      have hiff : z₁ = z₂ ↔ x₁ = x₂ := by
        constructor
        · intro hz
          have hp := (appendBitsEquiv n_in n_anc).injective (castIn.injective hz)
          exact congrArg Prod.fst hp
        · rintro rfl; rfl
      by_cases hx : x₁ = x₂
      · simp [hx, hiff.mpr hx]
      · simp [hx, mt hiff.mp hx] }

private lemma ofCircuit_apply_zero_trash {n_in n_anc n_out : ℕ}
    (hN : n_in + n_anc = n_out + 0) (C : Cslib.Quantum.Circuit (n_out + 0))
    (ρ : Matrix (Fin n_in → Bool) (Fin n_in → Bool) ℂ) :
    let K : Matrix (Fin n_out → Bool) (Fin n_in → Bool) ℂ :=
      Matrix.of fun y x ↦
        C.matrix.1
          (appendBitsEquiv n_out 0 (y, fun i ↦ Fin.elim0 i))
          (Equiv.arrowCongr (finCongr hN) (Equiv.refl Bool)
            (appendBitsEquiv n_in n_anc (x, fun _ ↦ false)))
    (ofCircuit hN C).apply ρ = K * ρ * Kᴴ := by
  intro K
  unfold KrausChannel.apply ofCircuit
  refine (Fin.sum_univ_one (f := fun j : Fin (2 ^ 0) ↦
    (Matrix.of fun y x ↦
      C.matrix.1
        (appendBitsEquiv n_out 0 (y, (Fintype.equivFinOfCardEq (α := Fin 0 → Bool)
          (by simp)).symm j))
        (Equiv.arrowCongr (finCongr hN) (Equiv.refl Bool)
          (appendBitsEquiv n_in n_anc (x, fun _ ↦ false)))) * ρ *
    (Matrix.of fun y x ↦
      C.matrix.1
        (appendBitsEquiv n_out 0 (y, (Fintype.equivFinOfCardEq (α := Fin 0 → Bool)
          (by simp)).symm j))
        (Equiv.arrowCongr (finCongr hN) (Equiv.refl Bool)
          (appendBitsEquiv n_in n_anc (x, fun _ ↦ false))))ᴴ)).trans ?_
  have he :
      ((Fintype.equivFinOfCardEq (α := Fin 0 → Bool) (by simp)).symm (0 : Fin (2 ^ 0))) =
      fun i ↦ Fin.elim0 i :=
    funext fun i ↦ Fin.elim0 i
  simp_rw [he]
  rfl

/-- The empty circuit (`[]`) with zero ancilla and zero trash qubits implements the identity
channel on `n` qubits. -/
theorem ofCircuit_nil_apply (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (ofCircuit (n_in := n) (n_anc := 0) (n_out := n) (n_trash := 0) rfl []).apply ρ = ρ := by
  rw [ofCircuit_apply_zero_trash]
  ext y₁ y₂
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Cslib.Quantum.Circuit.matrix_nil]
  have heq_in (x : Fin n → Bool) :
      Equiv.arrowCongr (finCongr (rfl : n + 0 = n + 0)) (Equiv.refl Bool)
        (appendBitsEquiv n 0 (x, fun _ ↦ false)) =
      appendBitsEquiv n 0 (x, fun i : Fin 0 ↦ Fin.elim0 i) := by
    ext i
    simp [appendBitsEquiv]
  have h1 (y x : Fin n → Bool) :
      ((1 : Matrix.unitaryGroup (Fin (n + 0) → Bool) ℂ) : Matrix _ _ ℂ)
        (appendBitsEquiv n 0 (y, fun i : Fin 0 ↦ Fin.elim0 i))
        (Equiv.arrowCongr (finCongr (rfl : n + 0 = n + 0)) (Equiv.refl Bool)
          (appendBitsEquiv n 0 (x, fun _ ↦ false))) =
      if y = x then 1 else 0 := by
    rw [heq_in x]
    change (1 : Matrix _ _ ℂ) _ _ = _
    rw [Matrix.one_apply]
    have hiff : appendBitsEquiv n 0 (y, fun i : Fin 0 ↦ Fin.elim0 i) =
        appendBitsEquiv n 0 (x, fun i : Fin 0 ↦ Fin.elim0 i) ↔ y = x := by
      constructor
      · intro h
        exact congrArg Prod.fst ((appendBitsEquiv n 0).injective h)
      · rintro rfl; rfl
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx, mt hiff.mp hyx]
  simp_rw [h1]
  rw [Finset.sum_eq_single y₂ (fun x _ hne ↦ by simp [hne.symm]) (by simp)]
  rw [Finset.sum_eq_single y₁ (fun x _ hne ↦ by simp [hne.symm]) (by simp)]
  simp

/-- CPTP channel `Fin m → ι` → `Fin m → ι × Fin r` implemented by a qubit quantum circuit `C`
acting on `m`-copy basis encodings `e_in : ι ↪ (Fin n_d → Bool)` and `binaryEmbedding r`. -/
noncomputable def ofCircuitEncoded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n_d r m n_anc n_trash : ℕ} (e_in : ι ↪ (Fin n_d → Bool)) (hr : 1 ≤ r) (i₀ : ι)
    (hN : m * n_d + n_anc = m * (n_d + Nat.clog 2 r) + n_trash)
    (C : Cslib.Quantum.Circuit (m * (n_d + Nat.clog 2 r) + n_trash)) :
    KrausChannel (Fin m → ι) (Fin m → ι × Fin r) :=
  let embIn := copyQubitEmbedding e_in m
  let embOut := copyQubitEmbedding (purifSingleEmbedding e_in r) m
  let b₀ : Fin m → ι × Fin r := fun _ ↦ (i₀, ⟨0, hr⟩)
  (decodeEmbedding embOut b₀).comp ((ofCircuit hN C).comp (ofEmbedding embIn))

end KrausChannel

/-- **Random Purification Channel Theorem** (A. Pelecanos, J. Spilecki, E. Tang, and J. Wright,
*Mixed state tomography reduces to pure state tomography*, in *Proceedings of the 66th Annual IEEE
Symposium on Foundations of Computer Science (FOCS 2025)*, 2025, `arXiv:2511.15806`; E. Tang,
J. Wright, and M. Zhandry, *Conjugate queries can help*, `arXiv:2510.07622`, 2025; F. Girardi,
F. A. Mele, and L. Lami, *Random purification channel made simple*, `arXiv:2511.23451`, 2025):

There exist universal constants `C_gate > 0` and `deg ≥ 1` such that for every finite nonempty
basis `ι` with single-copy qubit encoding `e_in : ι ↪ (Fin (Nat.clog 2 (Fintype.card ι)) → Bool)`,
rank bound `r ≥ 1`, and copy count `m ≥ 1`, there exists an ideal CPTP channel
`Φ_ideal : KrausChannel (Fin m → ι) (Fin m → ι × Fin r)` mapping `ρ^{⊗ m}` to
`haarPurificationState m ψ₀` for every density matrix `ρ` and every rank-`r` purification `ψ₀` of
`ρ`. Moreover, for every `ε ∈ (0, 1]`, `Φ_ideal` is approximated within diamond distance `ε` by a
2-local qubit quantum circuit `C : Cslib.Quantum.Circuit _` (`∀ g ∈ C, g.arity ≤ 2`) realized via
`KrausChannel.ofCircuitEncoded` whose ancilla qubit count plus gate count satisfies
`n_anc + C.length ≤ C_gate * (m + log(|ι| + 2) + log(r + 2) + log(1 / ε + 2)) ^ deg`. -/
megatheorem randomPurificationChannel :
    ∃ (C_gate : ℝ) (deg : ℕ), 0 < C_gate ∧ 1 ≤ deg ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (i₀ : ι)
        (e_in : ι ↪ (Fin (Nat.clog 2 (Fintype.card ι)) → Bool)),
      ∀ (r m : ℕ) (hr : 1 ≤ r), 1 ≤ m →
        ∃ Φ_ideal : KrausChannel (Fin m → ι) (Fin m → ι × Fin r),
          (∀ (ρ : Matrix ι ι ℂ), IsDensityMatrix ρ →
            ∀ (ψ₀ : EuclideanSpace ℂ (ι × Fin r)), HasRankRPurification r ρ ψ₀ →
              Φ_ideal.apply (tensorPowerMat m ρ) = haarPurificationState m ψ₀) ∧
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
            ∃ (n_anc n_trash : ℕ)
              (hN : m * Nat.clog 2 (Fintype.card ι) + n_anc =
                m * (Nat.clog 2 (Fintype.card ι) + Nat.clog 2 r) + n_trash)
              (C : Cslib.Quantum.Circuit
                (m * (Nat.clog 2 (Fintype.card ι) + Nat.clog 2 r) + n_trash)),
              (∀ g ∈ C, g.arity ≤ 2) ∧
              diamondDist (KrausChannel.ofCircuitEncoded e_in hr i₀ hN C) Φ_ideal ≤ ε ∧
              ((n_anc : ℝ) + (C.length : ℝ)) ≤
                C_gate * ((m : ℝ) + Real.log ((Fintype.card ι : ℝ) + 2) +
                  Real.log ((r : ℝ) + 2) + Real.log (1 / ε + 2)) ^ deg

/-- **Unconditional rank-`1` random purification channel**: when `r = 1`, `U(Fin 1)` acts by global
phase on `ℂ^{ι × Fin 1}`, so `haarPurificationState m ψ₀ = tensorPowerMat m (pureState ψ₀)`
identically and is realized with zero diamond-distance error by a single isometric Kraus map. -/
theorem randomPurificationChannel_rank_one_unconditional {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) :
    ∃ Φ_r1 : KrausChannel (Fin m → ι) (Fin m → ι × Fin 1),
      (∀ (ρ : Matrix ι ι ℂ), IsDensityMatrix ρ →
        ∀ (ψ₀ : EuclideanSpace ℂ (ι × Fin 1)), HasRankRPurification 1 ρ ψ₀ →
          Φ_r1.apply (tensorPowerMat m ρ) = haarPurificationState m ψ₀) ∧
      diamondDist Φ_r1 Φ_r1 = 0 := by
  let e1 : (Fin m → ι × Fin 1) ≃ (Fin m → ι) :=
    { toFun := fun f t ↦ (f t).1
      invFun := fun g t ↦ (g t, 0)
      left_inv := fun f ↦ funext fun t ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  let V : Matrix (Fin m → ι × Fin 1) (Fin m → ι) ℂ :=
    Matrix.of fun f g ↦ if e1 f = g then 1 else 0
  have hV_cptp : ∑ _j : Fin 1, Vᴴ * V = 1 := by
    rw [Fin.sum_univ_one]
    ext g₁ g₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [conjTranspose_apply, V, of_apply]
    rw [Equiv.sum_comp e1 (fun x ↦ star (if x = g₁ then (1 : ℂ) else 0) *
      (if x = g₂ then 1 else 0))]
    by_cases hg : g₁ = g₂
    · subst hg
      rw [Finset.sum_eq_single g₁ (fun x _ hne ↦ by simp [hne]) (by simp)]
      simp
    · simp only [hg, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : x = g₁
      · subst h1; simp [hg]
      · simp [h1]
  let Φ_r1 : KrausChannel (Fin m → ι) (Fin m → ι × Fin 1) :=
    { arity := 1, kraus := fun _ ↦ V, cptp := hV_cptp }
  refine ⟨Φ_r1, ?_, diamondDist_self Φ_r1⟩
  intro ρ _ ψ₀ ⟨_, hpt⟩
  have hpure_inv (U : Matrix.unitaryGroup (Fin 1) ℂ) :
      pureState (localUnitaryAct U ψ₀) = pureState ψ₀ := by
    have hu_norm : (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
        star ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) 0) 0
      simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Fin.sum_univ_one]
        using h1
    have hact (x : ι) (a : Fin 1) :
        (localUnitaryAct U ψ₀).ofLp (x, a) =
          (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * ψ₀.ofLp (x, 0) := by
      fin_cases a
      change (((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ ψ₀.ofLp) (x, 0) = _
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x
        (fun x' _ hne ↦ Finset.sum_eq_zero fun b _ ↦ by simp [kroneckerMap_apply, Ne.symm hne])
        (by simp)]
      simp [kroneckerMap_apply]
    ext ⟨x, a⟩ ⟨y, b⟩
    fin_cases a; fin_cases b
    rw [pureState_apply, pureState_apply, hact, hact, star_mul']
    calc
      ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * ψ₀.ofLp (x, 0)) *
          (star ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * star (ψ₀.ofLp (y, 0)))
          = ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
              star ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) *
              (ψ₀.ofLp (x, 0) * star (ψ₀.ofLp (y, 0))) := by ring
      _ = ψ₀.ofLp (x, 0) * star (ψ₀.ofLp (y, 0)) := by rw [hu_norm, one_mul]
  have hhaar : haarPurificationState m ψ₀ = tensorPowerMat m (pureState ψ₀) := by
    let : MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ) :=
      borel (Matrix.unitaryGroup (Fin 1) ℂ)
    have : BorelSpace (Matrix.unitaryGroup (Fin 1) ℂ) := ⟨rfl⟩
    let μHaar : Measure (Matrix.unitaryGroup (Fin 1) ℂ) :=
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)
    have : IsProbabilityMeasure μHaar := ⟨Measure.haarMeasure_self⟩
    ext f g
    change ∫ U : Matrix.unitaryGroup (Fin 1) ℂ,
      tensorPowerMat m (pureState (localUnitaryAct U ψ₀)) f g ∂μHaar = _
    simp_rw [hpure_inv]
    rw [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hhaar]
  have hρ_entry (x y : ι) : ρ x y = pureState ψ₀ (x, 0) (y, 0) := by
    rw [← hpt, partialTraceRight_apply, Fin.sum_univ_one]
  ext f g
  simp only [Φ_r1, KrausChannel.apply_eq_sum, Fin.sum_univ_one, Matrix.mul_apply,
    conjTranspose_apply]
  rw [Finset.sum_eq_single (e1 g)
    (fun g' _ hne ↦ by simp [V, hne.symm]) (by simp)]
  rw [Finset.sum_eq_single (e1 f)
    (fun f' _ hne ↦ by simp [V, hne.symm]) (by simp)]
  simp only [V, of_apply, ↓reduceIte, one_mul, star_one, mul_one, tensorPowerMat_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hf0 : f t = ((e1 f) t, 0) := Prod.ext rfl (Subsingleton.elim _ _)
  have hg0 : g t = ((e1 g) t, 0) := Prod.ext rfl (Subsingleton.elim _ _)
  rw [hf0, hg0, hρ_entry]

private lemma localUnitaryAct_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V U : Matrix.unitaryGroup κ ℂ)
    (ψ₀ : EuclideanSpace ℂ (ι × κ)) (x : ι) (a : κ) :
    (localUnitaryAct (V * U) ψ₀).ofLp (x, a) =
      ∑ b : κ, (V : Matrix κ κ ℂ) a b * (localUnitaryAct U ψ₀).ofLp (x, b) := by
  have hmul : ((1 : Matrix ι ι ℂ) ⊗ₖ ((V * U : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ)) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *
        ((1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ)) := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ ((V : Matrix κ κ ℂ) * (U : Matrix κ κ ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  change (((1 : Matrix ι ι ℂ) ⊗ₖ ((V * U : Matrix.unitaryGroup κ ℂ) : Matrix κ κ ℂ)) *ᵥ
    ψ₀.ofLp) (x, a) = _
  rw [hmul, ← Matrix.mulVec_mulVec]
  change (((1 : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *ᵥ (localUnitaryAct U ψ₀).ofLp) (x, a) = _
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x
    (fun x' _ hne ↦ Finset.sum_eq_zero fun b _ ↦ by simp [kroneckerMap_apply, Ne.symm hne])
    (by simp)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [kroneckerMap_apply]

private lemma haarPurificationState_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) {ρ : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ (ι × Fin r)}
    (hpt : partialTraceRight (pureState ψ₀) = ρ) (f g : Fin 1 → ι × Fin r) :
    haarPurificationState 1 ψ₀ f g =
      if (f 0).2 = (g 0).2 then (r : ℂ)⁻¹ * ρ (f 0).1 (g 0).1 else 0 := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin r) ℂ) :=
    borel (Matrix.unitaryGroup (Fin r) ℂ)
  have : BorelSpace (Matrix.unitaryGroup (Fin r) ℂ) := ⟨rfl⟩
  let μHaar : Measure (Matrix.unitaryGroup (Fin r) ℂ) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)
  have : IsProbabilityMeasure μHaar := ⟨Measure.haarMeasure_self⟩
  have : μHaar.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure _
  let diagSign (a : Fin r) : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨Matrix.diagonal fun b ↦ if b = a then (-1 : ℂ) else 1, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i
        (fun k _ hne ↦ by simp [Matrix.diagonal_apply, hne.symm]) (by simp)]
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a <;> simp [hia]
      · simp [hij, Ne.symm hij]⟩
  let swapUnit (a c : Fin r) : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨Matrix.of fun i j ↦ if Equiv.swap a c i = j then 1 else 0, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single (Equiv.swap a c i)
          (fun k _ hne ↦ by simp [hne.symm]) (by simp)]
        simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : Equiv.swap a c i = k
        · subst hk
          have hne2 : Equiv.swap a c j ≠ Equiv.swap a c i :=
            (Equiv.swap a c).injective.ne (Ne.symm hij)
          simp [hne2]
        · simp [hk]⟩
  have hhaar_entry (x y : ι) (a c : Fin r) :
      (∫ U : Matrix.unitaryGroup (Fin r) ℂ,
        pureState (localUnitaryAct U ψ₀) (x, a) (y, c) ∂μHaar) =
        if a = c then (r : ℂ)⁻¹ * ρ x y else 0 := by
    let F (b d : Fin r) (U : Matrix.unitaryGroup (Fin r) ℂ) : ℂ :=
      pureState (localUnitaryAct U ψ₀) (x, b) (y, d)
    have hcont (b d : Fin r) : Continuous (F b d) := by
      dsimp only [F]
      simp only [pureState_apply]
      exact (continuous_localUnitaryAct_entry ψ₀ (x, b)).mul
        (continuous_localUnitaryAct_entry ψ₀ (y, d)).star
    have hint (b d : Fin r) : Integrable (F b d) μHaar :=
      (hcont b d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    by_cases hac : a = c
    · subst hac
      have hswap_eq (b : Fin r) : (∫ U, F b b U ∂μHaar) = ∫ U, F a a U ∂μHaar := by
        have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μHaar) (F b b) (swapUnit b a)
        have hfun : (fun U ↦ F b b (swapUnit b a * U)) = F a a := by
          funext U
          dsimp only [F]
          rw [pureState_apply, pureState_apply, localUnitaryAct_mul_apply,
            localUnitaryAct_mul_apply]
          have h1 : (∑ d : Fin r, (swapUnit b a : Matrix (Fin r) (Fin r) ℂ) b d *
              (localUnitaryAct U ψ₀).ofLp (x, d)) = (localUnitaryAct U ψ₀).ofLp (x, a) := by
            rw [Finset.sum_eq_single a
              (fun d _ hne ↦ by simp [swapUnit, hne.symm]) (by simp)]
            simp [swapUnit]
          have h2 : (∑ d : Fin r, (swapUnit b a : Matrix (Fin r) (Fin r) ℂ) b d *
              (localUnitaryAct U ψ₀).ofLp (y, d)) = (localUnitaryAct U ψ₀).ofLp (y, a) := by
            rw [Finset.sum_eq_single a
              (fun d _ hne ↦ by simp [swapUnit, hne.symm]) (by simp)]
            simp [swapUnit]
          rw [h1, h2]
        rw [hfun] at hshift
        exact hshift.symm
      have hsum_int : (∑ b : Fin r, ∫ U, F b b U ∂μHaar) = ρ x y := by
        rw [← MeasureTheory.integral_finsetSum Finset.univ (fun b _ ↦ hint b b)]
        have hpt_U (U : Matrix.unitaryGroup (Fin r) ℂ) :
            (∑ b : Fin r, F b b U) = ρ x y := by
          dsimp only [F]
          rw [← partialTraceRight_apply, partialTraceRight_localUnitaryAct, hpt]
        simp_rw [hpt_U]
        rw [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      simp_rw [hswap_eq] at hsum_int
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_int
      simp only [↓reduceIte]
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        (∫ U, F a a U ∂μHaar) = (r : ℂ)⁻¹ * ((r : ℂ) * ∫ U, F a a U ∂μHaar) := by
          rw [inv_mul_cancel_left₀ hr_ne]
        _ = (r : ℂ)⁻¹ * ρ x y := by rw [hsum_int]
    · simp only [hac, ↓reduceIte]
      have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μHaar) (F a c) (diagSign a)
      have hfun : (fun U ↦ F a c (diagSign a * U)) = fun U ↦ -F a c U := by
        funext U
        dsimp only [F]
        rw [pureState_apply, pureState_apply, localUnitaryAct_mul_apply, localUnitaryAct_mul_apply]
        have h1 : (∑ d : Fin r, (diagSign a : Matrix (Fin r) (Fin r) ℂ) a d *
            (localUnitaryAct U ψ₀).ofLp (x, d)) = -(localUnitaryAct U ψ₀).ofLp (x, a) := by
          rw [Finset.sum_eq_single a
            (fun d _ hne ↦ by simp [diagSign, hne.symm]) (by simp)]
          simp [diagSign]
        have h2 : (∑ d : Fin r, (diagSign a : Matrix (Fin r) (Fin r) ℂ) c d *
            (localUnitaryAct U ψ₀).ofLp (y, d)) = (localUnitaryAct U ψ₀).ofLp (y, c) := by
          rw [Finset.sum_eq_single c
            (fun d _ hne ↦ by simp [diagSign, hne.symm]) (by simp)]
          simp [diagSign, Ne.symm hac]
        rw [h1, h2, neg_mul]
      rw [hfun, MeasureTheory.integral_neg] at hshift
      have htwo : (2 : ℂ) * ∫ U, F a c U ∂μHaar = 0 := by
        have hadd := congrArg (· + ∫ U, F a c U ∂μHaar) hshift
        simp only [neg_add_cancel, ← two_mul] at hadd
        exact hadd.symm
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  change ∫ U : Matrix.unitaryGroup (Fin r) ℂ,
    tensorPowerMat 1 (pureState (localUnitaryAct U ψ₀)) f g ∂μHaar = _
  have hprod (U : Matrix.unitaryGroup (Fin r) ℂ) :
      tensorPowerMat 1 (pureState (localUnitaryAct U ψ₀)) f g =
        pureState (localUnitaryAct U ψ₀) (f 0) (g 0) := by
    simp [tensorPowerMat_apply]
  simp_rw [hprod]
  exact hhaar_entry (f 0).1 (g 0).1 (f 0).2 (g 0).2

/-- **Unconditional single-copy (`m = 1`) random purification channel**: for `m = 1` and any rank
bound `r ≥ 1`, left-invariance of Haar measure on `U(Fin r)` implies
`haarPurificationState 1 ψ₀ = ρ ⊗ (I_r / r)` (reindexed by `Fin 1 → ι × Fin r`), realized with
zero diamond-distance error by the `r`-Kraus replacement channel tensoring `ρ` with `I_r / r`. -/
theorem randomPurificationChannel_one_copy_unconditional {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ Φ_m1 : KrausChannel (Fin 1 → ι) (Fin 1 → ι × Fin r),
      (∀ (ρ : Matrix ι ι ℂ), IsDensityMatrix ρ →
        ∀ (ψ₀ : EuclideanSpace ℂ (ι × Fin r)), HasRankRPurification r ρ ψ₀ →
          Φ_m1.apply (tensorPowerMat 1 ρ) = haarPurificationState 1 ψ₀) ∧
      diamondDist Φ_m1 Φ_m1 = 0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let s : ℂ := (((Real.sqrt (r : ℝ))⁻¹ : ℝ) : ℂ)
  have hs_sq : star s * s = ((r : ℂ)⁻¹) := by
    dsimp only [s]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt hr_pos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hs_sq' : s * star s = ((r : ℂ)⁻¹) := by rw [mul_comm, hs_sq]
  let K (j : Fin r) : Matrix (Fin 1 → ι × Fin r) (Fin 1 → ι) ℂ :=
    Matrix.of fun f g ↦ if (f 0).2 = j ∧ (f 0).1 = g 0 then s else 0
  have hK_cptp : ∑ j : Fin r, (K j)ᴴ * K j = 1 := by
    ext g₁ g₂
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp_rw [Matrix.mul_apply, conjTranspose_apply]
    by_cases hg : g₁ = g₂
    · subst hg
      have hper_j (j : Fin r) :
          (∑ f : Fin 1 → ι × Fin r, star (K j f g₁) * K j f g₁) = (r : ℂ)⁻¹ := by
        rw [Finset.sum_eq_single (fun _ ↦ (g₁ 0, j))
          (fun f _ hne ↦ ?_) (by simp)]
        · simp only [K, of_apply, and_self, ↓reduceIte]
          exact hs_sq
        · have hf0 : f 0 ≠ (g₁ 0, j) := fun h0 ↦ hne (funext fun t ↦ by fin_cases t; exact h0)
          by_cases h2 : (f 0).2 = j
          · have h1 : (f 0).1 ≠ g₁ 0 := fun h1 ↦ hf0 (Prod.ext h1 h2)
            simp [K, h2, h1]
          · simp [K, h2]
      simp_rw [hper_j]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (r : ℂ) ≠ 0)
    · have hg0 : g₁ 0 ≠ g₂ 0 := fun h0 ↦ hg (funext fun t ↦ by fin_cases t; exact h0)
      simp only [hg, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun f _ ↦ ?_
      by_cases h1 : (f 0).1 = g₁ 0
      · have h2 : (f 0).1 ≠ g₂ 0 := h1 ▸ hg0
        simp [K, h2]
      · simp [K, h1]
  let Φ_m1 : KrausChannel (Fin 1 → ι) (Fin 1 → ι × Fin r) :=
    { arity := r, kraus := K, cptp := hK_cptp }
  refine ⟨Φ_m1, ?_, diamondDist_self Φ_m1⟩
  intro ρ _ ψ₀ ⟨_, hpt⟩
  ext f g
  rw [haarPurificationState_one_apply hr hpt f g]
  simp only [Φ_m1, KrausChannel.apply_eq_sum, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply]
  by_cases hfg2 : (f 0).2 = (g 0).2
  · rw [ite_eq_left hfg2]
    rw [Finset.sum_eq_single (f 0).2 (fun j _ hne ↦ ?_) (by simp)]
    · rw [Finset.sum_eq_single (fun _ ↦ (g 0).1) (fun g₂ _ hne ↦ ?_) (by simp)]
      · rw [Finset.sum_eq_single (fun _ ↦ (f 0).1) (fun g₁ _ hne ↦ ?_) (by simp)]
        · have ht1 :
              tensorPowerMat 1 ρ (fun _ ↦ (f 0).1) (fun _ ↦ (g 0).1) = ρ (f 0).1 (g 0).1 := by
            simp [tensorPowerMat_apply]
          simp only [K, of_apply, hfg2.symm, true_and, ↓reduceIte, ht1]
          calc
            s * ρ (f 0).1 (g 0).1 * star s = (s * star s) * ρ (f 0).1 (g 0).1 := by ring
            _ = (r : ℂ)⁻¹ * ρ (f 0).1 (g 0).1 := by rw [hs_sq']
        · have hg1 : (f 0).1 ≠ g₁ 0 := fun h ↦ hne (funext fun t ↦ by fin_cases t; exact h.symm)
          simp [K, hg1]
      · have hg2 : (g 0).1 ≠ g₂ 0 := fun h ↦ hne (funext fun t ↦ by fin_cases t; exact h.symm)
        simp [K, hg2]
    · refine Finset.sum_eq_zero fun g₂ _ ↦ ?_
      have h0 : (∑ g₁ : Fin 1 → ι, K j f g₁ * tensorPowerMat 1 ρ g₁ g₂) = 0 :=
        Finset.sum_eq_zero fun g₁ _ ↦ by simp [K, hne.symm]
      rw [h0, zero_mul]
  · rw [ite_eq_right hfg2]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun g₂ _ ↦ ?_
    by_cases hj : (f 0).2 = j
    · subst hj
      have hgj : (g 0).2 ≠ (f 0).2 := Ne.symm hfg2
      simp [K, hgj]
    · have h0 : (∑ g₁ : Fin 1 → ι, K j f g₁ * tensorPowerMat 1 ρ g₁ g₂) = 0 :=
        Finset.sum_eq_zero fun g₁ _ ↦ by simp [K, hj]
      rw [h0, zero_mul]

/-! ### Sharpness and circuit non-vacuity under standard Lean axioms -/

/-- **Sharpness of the rank bound in `exists_hasRankRPurification`**: the maximally mixed qubit
state `ρ = (1 / 2) • 1` on `ℂ^Bool` is a density matrix of rank `2`, and therefore admits no
rank-`1` purification in `ℂ^{Bool × Fin 1}`. -/
theorem not_exists_hasRankRPurification_maximallyMixed :
    let ρ : Matrix Bool Bool ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)
    IsDensityMatrix ρ ∧ ¬ ∃ ψ₀ : EuclideanSpace ℂ (Bool × Fin 1), HasRankRPurification 1 ρ ψ₀ := by
  intro ρ
  have hdm : IsDensityMatrix ρ := by
    refine ⟨(Matrix.PosSemidef.one).smul (by rw [Complex.nonneg_iff]; norm_num), ?_⟩
    simp [ρ, Matrix.trace_smul]
  refine ⟨hdm, ?_⟩
  rintro ⟨ψ₀, _, hpt⟩
  have h00 := congrFun (congrFun hpt false) false
  have h11 := congrFun (congrFun hpt true) true
  have h01 := congrFun (congrFun hpt false) true
  simp only [partialTraceRight_apply, Fin.sum_univ_one, pureState_apply, ρ, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Bool.false_eq_true, mul_zero] at h00 h11 h01
  rcases mul_eq_zero.mp h01 with h0 | h1
  · rw [h0, zero_mul] at h00
    norm_num at h00
  · rw [star_eq_zero.mp h1, zero_mul] at h11
    norm_num at h11

/-- **Non-vacuity of the circuit-realization diamond-distance bound**: for `ι = PUnit`, `r = 2`,
and `m = 1`, the empty `0`-gate circuit with `n_anc = 1` and `n_trash = 0` has diamond distance at
least `1 / 2` from any exact `m = 1, r = 2` random purification channel `Φ_ideal`. -/
theorem half_le_diamondDist_ofCircuitEncoded_nil
    (e_in : PUnit.{u + 1} ↪ (Fin (Nat.clog 2 (Fintype.card PUnit.{u + 1})) → Bool))
    (Φ_ideal : KrausChannel (Fin 1 → PUnit.{u + 1}) (Fin 1 → PUnit.{u + 1} × Fin 2))
    (hideal : ∀ (ρ : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ), IsDensityMatrix ρ →
      ∀ (ψ₀ : EuclideanSpace ℂ (PUnit.{u + 1} × Fin 2)), HasRankRPurification 2 ρ ψ₀ →
        Φ_ideal.apply (tensorPowerMat 1 ρ) = haarPurificationState 1 ψ₀) :
    let hN : 1 * Nat.clog 2 (Fintype.card PUnit.{u + 1}) + 1 =
        1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2) + 0 := by
      have hc : Fintype.card PUnit.{u + 1} = 1 := Fintype.card_punit
      rw [hc]
      decide
    (1 / 2 : ℝ) ≤
      diamondDist
        (KrausChannel.ofCircuitEncoded e_in (by norm_num : 1 ≤ 2) PUnit.unit hN [])
        Φ_ideal := by
  intro hN
  let ρ : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := 1
  have hρ_dm : IsDensityMatrix ρ := by
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [ρ]
  have hρ1_dm : IsDensityMatrix (tensorPowerMat 1 ρ) := isDensityMatrix_tensorPowerMat 1 hρ_dm
  have hrank : ρ.rank ≤ 2 := by
    have h1 : ρ.rank ≤ Fintype.card PUnit.{u + 1} :=
      (LinearMap.finrank_range_le ρ.mulVecLin).trans_eq (Module.finrank_fintype_fun_eq_card ℂ)
    simp only [Fintype.card_punit] at h1
    omega
  obtain ⟨ψ₀, hpur⟩ := exists_hasRankRPurification hρ_dm hrank
  let Φ_nil := KrausChannel.ofCircuitEncoded e_in (by norm_num : 1 ≤ 2) PUnit.unit hN []
  let f₀ : Fin 1 → PUnit.{u + 1} × Fin 2 := fun _ ↦ (PUnit.unit, 0)
  let f₁ : Fin 1 → PUnit.{u + 1} × Fin 2 := fun _ ↦ (PUnit.unit, 1)
  have hideal_diag (a : Fin 2) :
      (Φ_ideal.apply (tensorPowerMat 1 ρ) (fun _ ↦ (PUnit.unit, a))
        (fun _ ↦ (PUnit.unit, a))).re = 1 / 2 := by
    rw [hideal ρ hρ_dm ψ₀ hpur, haarPurificationState_one_apply (by norm_num : 1 ≤ 2) hpur.2]
    simp [ρ]
  have hcard_in : Nat.clog 2 (Fintype.card PUnit.{u + 1}) = 0 := by
    rw [Fintype.card_punit]; decide
  have _ : Nat.clog 2 2 = 1 := by decide
  let embIn := copyQubitEmbedding e_in 1
  let embOut := copyQubitEmbedding (purifSingleEmbedding e_in 2) 1
  have hemb_f0 : embOut f₀ = fun _ ↦ false := by
    ext p
    have hnot : ¬((finProdFinEquiv.symm p).2.1 < Nat.clog 2 (Fintype.card PUnit.{u + 1})) := by
      omega
    simp only [embOut, copyQubitEmbedding, purifSingleEmbedding, appendBitsEquiv, binaryEmbedding,
      f₀, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
    exact Nat.zero_testBit _
  have hemb_f1 : embOut f₁ = fun _ ↦ true := by
    ext p
    have hnot : ¬((finProdFinEquiv.symm p).2.1 < Nat.clog 2 (Fintype.card PUnit.{u + 1})) := by
      omega
    have hsub : (finProdFinEquiv.symm p).2.1 - Nat.clog 2 (Fintype.card PUnit.{u + 1}) = 0 := by
      have _ := (finProdFinEquiv.symm p).2.2
      omega
    simp only [embOut, copyQubitEmbedding, purifSingleEmbedding, appendBitsEquiv,
      f₁, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk, hnot, ↓reduceDIte, hsub]
    rw [binaryEmbedding_apply]
    simp
  have hemb_surj (z : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool) :
      ∃ b : Fin 1 → PUnit.{u + 1} × Fin 2, embOut b = z := by
    let idx : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) :=
      ⟨0, by omega⟩
    by_cases hz : z idx = false
    · refine ⟨f₀, ?_⟩
      rw [hemb_f0]
      ext p
      have hp : p = idx := Fin.ext (by have := p.2; omega)
      rw [hp, hz]
    · refine ⟨f₁, ?_⟩
      rw [hemb_f1]
      ext p
      have hp : p = idx := Fin.ext (by have := p.2; omega)
      rw [hp]
      cases hzv : z idx
      · exact (hz hzv).elim
      · rfl
  let M1 : Matrix (Fin (1 * Nat.clog 2 (Fintype.card PUnit.{u + 1})) → Bool)
      (Fin (1 * Nat.clog 2 (Fintype.card PUnit.{u + 1})) → Bool) ℂ :=
    Matrix.of fun _ _ ↦ 1
  have hstep1 :
      (KrausChannel.ofEmbedding embIn).apply (tensorPowerMat 1 ρ) = M1 := by
    ext x y
    simp only [KrausChannel.ofEmbedding, KrausChannel.apply_eq_sum, Fin.sum_univ_one,
      Matrix.mul_apply, conjTranspose_apply, of_apply, M1]
    have hx : embIn (fun _ ↦ PUnit.unit) = x := by
      ext p; have hp := p.2; omega
    have hy : embIn (fun _ ↦ PUnit.unit) = y := by
      ext p; have hp := p.2; omega
    rw [Finset.sum_eq_single (fun _ ↦ PUnit.unit) (fun g _ hne ↦ by
      exact (hne (funext fun t ↦ by cases g t; rfl)).elim) (by simp)]
    rw [Finset.sum_eq_single (fun _ ↦ PUnit.unit) (fun g _ hne ↦ by
      exact (hne (funext fun t ↦ by cases g t; rfl)).elim) (by simp)]
    rw [ite_eq_left hx, ite_eq_left hy]
    simp [tensorPowerMat_apply, ρ]
  have hstep2 (y₁ y₂ : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool) :
      (KrausChannel.ofCircuit hN []).apply M1 y₁ y₂ =
        if y₁ = (fun _ ↦ false) ∧ y₂ = (fun _ ↦ false) then 1 else 0 := by
    rw [KrausChannel.ofCircuit_apply_zero_trash]
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Cslib.Quantum.Circuit.matrix_nil,
      M1]
    have huniq_in (x : Fin (1 * Nat.clog 2 (Fintype.card PUnit.{u + 1})) → Bool) :
        x = fun _ ↦ false := by
      ext p; have := p.2; omega
    have hcast_eq (x : Fin (1 * Nat.clog 2 (Fintype.card PUnit.{u + 1})) → Bool) :
        Equiv.arrowCongr (finCongr hN) (Equiv.refl Bool)
          (appendBitsEquiv (1 * Nat.clog 2 (Fintype.card PUnit.{u + 1})) 1 (x, fun _ ↦ false)) =
        fun _ ↦ false := by
      ext i
      simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, finCongr_symm,
        appendBitsEquiv, Equiv.coe_fn_mk]
      split_ifs with hlt
      · omega
      · rfl
    have happ_eq
        (y : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool) :
        appendBitsEquiv (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) 0
          (y, fun i ↦ Fin.elim0 i) =
          fun i ↦ y ⟨i.1, by have := i.2; omega⟩ := by
      ext i
      have hi : i.1 < 1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2) := by
        have := i.2; omega
      simp only [appendBitsEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hne ↦ (hne (huniq_in x)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hne ↦ (hne (huniq_in x)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hcast_eq, happ_eq, happ_eq]
    change (1 : Matrix _ _ ℂ) _ _ * 1 * star ((1 : Matrix _ _ ℂ) _ _) = _
    rw [Matrix.one_apply, Matrix.one_apply]
    have hiff (y : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool) :
        (fun i : Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2) + 0) ↦
          y ⟨i.1, by have := i.2; omega⟩) = (fun _ ↦ false) ↔ y = fun _ ↦ false := by
      constructor
      · intro h; ext j; exact congrFun h ⟨j.1, by omega⟩
      · rintro rfl; rfl
    by_cases h1 : y₁ = fun _ ↦ false <;> by_cases h2 : y₂ = fun _ ↦ false
    · rw [ite_eq_left ((hiff y₁).mpr h1), ite_eq_left ((hiff y₂).mpr h2), ite_eq_left ⟨h1, h2⟩]
      simp
    · rw [ite_eq_left ((hiff y₁).mpr h1), ite_eq_right (mt (hiff y₂).mp h2),
        ite_eq_right (fun h : _ ∧ _ ↦ h2 h.2)]
      simp
    · rw [ite_eq_right (mt (hiff y₁).mp h1), ite_eq_left ((hiff y₂).mpr h2),
        ite_eq_right (fun h : _ ∧ _ ↦ h1 h.1)]
      simp
    · rw [ite_eq_right (mt (hiff y₁).mp h1), ite_eq_right (mt (hiff y₂).mp h2),
        ite_eq_right (fun h : _ ∧ _ ↦ h1 h.1)]
      simp
  have hdec_surj
      (A : Matrix (Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool)
        (Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool) ℂ)
      (b₀ b : Fin 1 → PUnit.{u + 1} × Fin 2) :
      (KrausChannel.decodeEmbedding embOut b₀).apply A b b = A (embOut b) (embOut b) := by
    unfold KrausChannel.apply KrausChannel.decodeEmbedding
    dsimp only
    rw [Matrix.sum_apply, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    have hzero :
        (∑ k : Fin (Fintype.card
          (Fin (1 * (Nat.clog 2 (Fintype.card PUnit.{u + 1}) + Nat.clog 2 2)) → Bool)),
          ((Matrix.of fun b' a ↦
            if (∀ b'' : Fin 1 → PUnit.{u + 1} × Fin 2, embOut b'' ≠
              (Fintype.equivFin _).symm k) ∧ b' = b₀ ∧ a = (Fintype.equivFin _).symm k
            then (1 : ℂ) else 0) * A *
            (Matrix.of fun b' a ↦
              if (∀ b'' : Fin 1 → PUnit.{u + 1} × Fin 2, embOut b'' ≠
                (Fintype.equivFin _).symm k) ∧ b' = b₀ ∧ a = (Fintype.equivFin _).symm k
              then (1 : ℂ) else 0)ᴴ) b b) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hemb_surj ((Fintype.equivFin _).symm k) with ⟨b', hb'⟩
      have hK0 : (Matrix.of fun b'' a ↦
          if (∀ b''' : Fin 1 → PUnit.{u + 1} × Fin 2, embOut b''' ≠
            (Fintype.equivFin _).symm k) ∧ b'' = b₀ ∧ a = (Fintype.equivFin _).symm k
          then (1 : ℂ) else 0) = 0 := by
        ext b'' a
        have hnot : ¬(∀ b''' : Fin 1 → PUnit.{u + 1} × Fin 2,
            embOut b''' ≠ (Fintype.equivFin _).symm k) := fun hall ↦ hall b' hb'
        simp only [of_apply, hnot, false_and, ↓reduceIte, Matrix.zero_apply]
      rw [hK0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply]
    rw [hzero, zero_add]
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
    rw [Finset.sum_eq_single (embOut b)
      (fun y _ hne ↦ by rw [ite_eq_right hne.symm]; simp) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (embOut b)
      (fun y _ hne ↦ by rw [ite_eq_right hne.symm]; simp) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hnil_diag (b : Fin 1 → PUnit.{u + 1} × Fin 2) :
      (Φ_nil.apply (tensorPowerMat 1 ρ) b b).re = if b = f₀ then 1 else 0 := by
    dsimp only [Φ_nil, KrausChannel.ofCircuitEncoded]
    rw [KrausChannel.comp_apply, KrausChannel.comp_apply, hstep1, hdec_surj, hstep2]
    have hiff : embOut b = (fun _ ↦ false) ↔ b = f₀ := by
      rw [← hemb_f0]; exact embOut.injective.eq_iff
    by_cases hb : b = f₀
    · subst hb
      rw [ite_eq_left rfl, ite_eq_left ⟨hemb_f0, hemb_f0⟩]
      simp
    · have hne : embOut b ≠ fun _ ↦ false := mt hiff.mp hb
      rw [ite_eq_right hb, ite_eq_right (fun h : embOut b = (fun _ ↦ false) ∧ _ ↦ hne h.1)]
      simp
  have htd_le_diam :
      traceDistance (Φ_nil.apply (tensorPowerMat 1 ρ)) (Φ_ideal.apply (tensorPowerMat 1 ρ)) ≤
        diamondDist Φ_nil Φ_ideal :=
    traceDistance_apply_le_diamondDist Φ_nil Φ_ideal hρ1_dm
  have hpovm :=
    (POVM.basis (ι := Fin 1 → PUnit.{u + 1} × Fin 2)).half_sum_abs_densityProb_sub_le_traceDistance
      (Φ_nil.apply (tensorPowerMat 1 ρ)) (Φ_ideal.apply (tensorPowerMat 1 ρ))
  have hsum_eval :
      (∑ b : Fin 1 → PUnit.{u + 1} × Fin 2,
        |(POVM.basis (ι := Fin 1 → PUnit.{u + 1} × Fin 2)).densityProb
            (Φ_nil.apply (tensorPowerMat 1 ρ)) b -
          (POVM.basis (ι := Fin 1 → PUnit.{u + 1} × Fin 2)).densityProb
            (Φ_ideal.apply (tensorPowerMat 1 ρ)) b|) = 1 := by
    have hpair : (Finset.univ : Finset (Fin 1 → PUnit.{u + 1} × Fin 2)) = {f₀, f₁} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Fin.eq_zero_or_eq_succ (b 0).2 with h0 | ⟨j, hj⟩
      · left
        funext t
        fin_cases t
        exact Prod.ext (Subsingleton.elim _ _) h0
      · right
        fin_cases j
        funext t
        fin_cases t
        exact Prod.ext (Subsingleton.elim _ _) hj
    have hne01 : f₀ ≠ f₁ := fun h ↦ by
      have := congrArg (fun g : Fin 1 → PUnit.{u + 1} × Fin 2 ↦ (g 0).2) h
      simp [f₀, f₁] at this
    rw [hpair, Finset.sum_pair hne01]
    rw [POVM.densityProb_basis, POVM.densityProb_basis, POVM.densityProb_basis,
      POVM.densityProb_basis, hnil_diag f₀, hnil_diag f₁, hideal_diag 0, hideal_diag 1]
    simp only [↓reduceIte, hne01.symm]
    norm_num
  rw [hsum_eval] at hpovm
  linarith

end PaperLib.Quantum
