/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Truncated Bosonic Fock Spaces, Kraus Channels, and Born Total-Variation Bounds

This module develops finite-dimensional truncated multi-mode bosonic Fock occupation configurations
(`PaperLib.LinearOptics.FockConfigLe`), trace-norm contractivity under canonical completely positive
trace-preserving Kraus channels (`Matrix.krausChannel`), partial traces, and Stinespring unitary
dilations (`PaperLib.LinearOptics.traceNorm_krausChannel_le`,
`PaperLib.LinearOptics.traceNorm_partialTraceLeft_le`,
`PaperLib.LinearOptics.traceNorm_partialTraceRight_le`,
`PaperLib.LinearOptics.traceNorm_marginal_le`, `PaperLib.LinearOptics.traceNorm_stinespring_le`),
and Born measurement distributions with trace-distance total-variation bounds
(`PaperLib.LinearOptics.diagPMF`,
`PaperLib.LinearOptics.statisticalDistance_diagPMF_le_half_traceNorm`,
`PaperLib.LinearOptics.statisticalDistance_diagPMF_krausChannel_le`).

## Main declarations

* `PaperLib.LinearOptics.FockConfigLe`, `PaperLib.LinearOptics.FockConfigLe.mk'`,
  `PaperLib.LinearOptics.FockConfigLe.zero`, `PaperLib.LinearOptics.FockConfigLe.single`,
  `PaperLib.LinearOptics.FockConfigLe.pair`, `PaperLib.LinearOptics.FockConfigLe.castLE`,
  `PaperLib.LinearOptics.FockConfigLe.sub`, `PaperLib.LinearOptics.FockConfigLe.oneEquiv`,
  `PaperLib.LinearOptics.FockConfigLe.card_one`: truncated $m$-mode bosonic Fock configurations with
  total photon number at most $N$.
* `PaperLib.LinearOptics.traceNorm_krausChannel_le`,
  `PaperLib.LinearOptics.traceNorm_conj_of_conjTranspose_mul_self`,
  `PaperLib.LinearOptics.traceNorm_partialTraceLeft_le`,
  `PaperLib.LinearOptics.traceNorm_partialTraceRight_le`,
  `PaperLib.LinearOptics.traceNorm_marginal_le`, `PaperLib.LinearOptics.traceNorm_stinespring_le`:
  trace-norm contractivity of trace-preserving `Matrix.krausChannel`, partial traces, and
  Stinespring dilations.
* `PaperLib.LinearOptics.diagPMF`, `PaperLib.LinearOptics.single_isDensityMatrix`,
  `PaperLib.LinearOptics.statisticalDistance_diagPMF_le_half_traceNorm`,
  `PaperLib.LinearOptics.statisticalDistance_diagPMF_krausChannel_le`: Born measurement PMF and
  total-variation contractivity bounded by one half of the trace norm.
-/

public section

open scoped ComplexOrder Kronecker Matrix

namespace PaperLib.LinearOptics

/-! ### 1. Truncated Multi-Mode Bosonic Fock Configurations -/

section FockConfig

/-- A truncated $m$-mode bosonic Fock occupation configuration with total photon number at most
`N`: an $m$-tuple `val : Fin m → ℕ` satisfying `∑ i, val i ≤ N`. -/
structure FockConfigLe (m N : ℕ) : Type where
  /-- Photon occupation number in each of the `m` modes. -/
  val : Fin m → ℕ
  /-- Total photon number across all `m` modes is at most `N`. -/
  sum_le : ∑ i, val i ≤ N

instance instCoeFunFockConfigLe (m N : ℕ) : CoeFun (FockConfigLe m N) (fun _ ↦ Fin m → ℕ) :=
  ⟨FockConfigLe.val⟩

namespace FockConfigLe

@[ext]
theorem ext {m N : ℕ} {s t : FockConfigLe m N} (h : ∀ i, s i = t i) : s = t := by
  cases s; cases t; congr; exact funext h

/-- Construct a truncated Fock configuration from an occupation function and photon bound. -/
@[expose] def mk' {m N : ℕ} (v : Fin m → ℕ) (hv : ∑ i, v i ≤ N) : FockConfigLe m N := ⟨v, hv⟩

@[simp, grind =]
theorem mk'_apply {m N : ℕ} (v : Fin m → ℕ) (hv : ∑ i, v i ≤ N) (i : Fin m) :
    (mk' v hv : Fin m → ℕ) i = v i := by rfl

@[simp]
theorem sum_coe_le {m N : ℕ} (s : FockConfigLe m N) : ∑ i, s i ≤ N := s.sum_le

/-- Each individual mode occupation of `s : FockConfigLe m N` is bounded above by `N`. -/
theorem apply_le {m N : ℕ} (s : FockConfigLe m N) (i : Fin m) : s i ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans s.sum_le

/-- Embed a truncated Fock configuration from cutoff `N₁` into a larger cutoff `N₂`. -/
def castLE {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (s : FockConfigLe m N₁) : FockConfigLe m N₂ :=
  mk' s (s.sum_le.trans h)

@[simp, grind =]
theorem castLE_apply {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (s : FockConfigLe m N₁) (i : Fin m) :
    (castLE h s : Fin m → ℕ) i = s i := by rfl

/-- Coordinatewise subtraction of truncated Fock configurations. -/
def sub {m N : ℕ} (s r : FockConfigLe m N) : FockConfigLe m N :=
  mk' (fun i ↦ s i - r i) ((Finset.sum_le_sum fun i _ ↦ Nat.sub_le (s i) (r i)).trans s.sum_le)

@[simp, grind =]
theorem sub_apply {m N : ℕ} (s r : FockConfigLe m N) (i : Fin m) :
    (sub s r : Fin m → ℕ) i = s i - r i := by rfl

/-- Equivalence between `FockConfigLe m N` and `{f : Fin m → Fin (N + 1) // ∑ i, (f i : ℕ) ≤ N}`.
-/
@[expose] def equivFinSubtype (m N : ℕ) :
    FockConfigLe m N ≃ {f : Fin m → Fin (N + 1) // ∑ i, (f i : ℕ) ≤ N} where
  toFun s := ⟨fun i ↦ ⟨s i, Nat.lt_succ_of_le (s.apply_le i)⟩, s.sum_le⟩
  invFun f := ⟨fun i ↦ (f.1 i : ℕ), f.2⟩
  left_inv s := by ext i; rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)

instance instDecidableEq (m N : ℕ) : DecidableEq (FockConfigLe m N) :=
  Equiv.decidableEq (equivFinSubtype m N)

instance instFintype (m N : ℕ) : Fintype (FockConfigLe m N) :=
  Fintype.ofEquiv _ (equivFinSubtype m N).symm

/-- The $m$-mode Fock vacuum configuration `|0, ..., 0⟩`. -/
@[expose] def zero (m N : ℕ) : FockConfigLe m N := mk' 0 (by simp)

theorem zero_def (m N : ℕ) : zero m N = mk' 0 (by simp) := by rfl

@[simp, grind =]
theorem zero_apply (m N : ℕ) (i : Fin m) : (zero m N : Fin m → ℕ) i = 0 := by rfl

instance instInhabited (m N : ℕ) : Inhabited (FockConfigLe m N) := ⟨zero m N⟩

/-- Single-mode Fock excitation placing `n ≤ N` photons in mode `i` and `0` in all other modes.
-/
def single (m N : ℕ) (i : Fin m) (n : ℕ) (hn : n ≤ N) : FockConfigLe m N :=
  mk' (Pi.single i n : Fin m → ℕ) (by simp [hn])

theorem single_def (m N : ℕ) (i : Fin m) (n : ℕ) (hn : n ≤ N) :
    single m N i n hn = mk' (Pi.single i n : Fin m → ℕ) (by simp [hn]) := by rfl

@[simp, grind =]
theorem single_apply (m N : ℕ) (i j : Fin m) (n : ℕ) (hn : n ≤ N) :
    (single m N i n hn : Fin m → ℕ) j = (Pi.single i n : Fin m → ℕ) j := by rfl

@[simp]
theorem single_zero (m N : ℕ) (i : Fin m) :
    single m N i 0 (Nat.zero_le N) = zero m N := by
  ext j; simp [single_apply, zero_apply]

theorem single_injective (m N : ℕ) (i : Fin m) {n₁ n₂ : ℕ} (h₁ : n₁ ≤ N) (h₂ : n₂ ≤ N)
    (heq : single m N i n₁ h₁ = single m N i n₂ h₂) : n₁ = n₂ := by
  have hi : (single m N i n₁ h₁ : Fin m → ℕ) i = (single m N i n₂ h₂ : Fin m → ℕ) i :=
    congrArg (fun s : FockConfigLe m N ↦ (s : Fin m → ℕ) i) heq
  simpa [single_apply] using hi

/-- Two-mode Fock configuration `|k, r⟩` with `k + r ≤ N`. -/
@[expose] def pair (N : ℕ) (k r : ℕ) (hkr : k + r ≤ N) : FockConfigLe 2 N :=
  mk' ![k, r] (by simpa [Fin.sum_univ_two] using hkr)

@[simp, grind =]
theorem pair_zero (N k r : ℕ) (hkr : k + r ≤ N) : (pair N k r hkr : Fin 2 → ℕ) 0 = k := by rfl

@[simp, grind =]
theorem pair_one (N k r : ℕ) (hkr : k + r ≤ N) : (pair N k r hkr : Fin 2 → ℕ) 1 = r := by rfl

/-- Canonical equivalence `FockConfigLe 1 N ≃ Fin (N + 1)` for a single bosonic mode. -/
def oneEquiv (N : ℕ) : FockConfigLe 1 N ≃ Fin (N + 1) where
  toFun s := ⟨s 0, Nat.lt_succ_of_le (by simpa using s.sum_le)⟩
  invFun k := mk' (fun _ ↦ (k : ℕ)) (by simp [Nat.le_of_lt_succ k.2])
  left_inv s := by ext i; fin_cases i; rfl
  right_inv _ := Fin.ext rfl

@[simp, grind =]
theorem oneEquiv_apply (N : ℕ) (s : FockConfigLe 1 N) : (oneEquiv N s : ℕ) = s 0 := by rfl

@[simp, grind =]
theorem oneEquiv_symm_apply (N : ℕ) (k : Fin (N + 1)) (i : Fin 1) :
    ((oneEquiv N).symm k : Fin 1 → ℕ) i = (k : ℕ) := by rfl

/-- The cardinality of `FockConfigLe 1 N` is `N + 1`. -/
theorem card_one (N : ℕ) : Fintype.card (FockConfigLe 1 N) = N + 1 :=
  (Fintype.card_congr (oneEquiv N)).trans (Fintype.card_fin (N + 1))

end FockConfigLe

end FockConfig

/-! ### 2. Kraus Channels, Trace-Norm Contractivity, and Born Total-Variation Bounds -/

section KrausAndTraceNorm

private lemma norm_sq_col_eq_re {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin m) 𝕜) (W : Matrix (Fin m) (Fin m) 𝕜) (i : Fin m) :
    ‖WithLp.toLp 2 (fun a : Fin n ↦ (A * W) a i)‖ ^ 2 =
      RCLike.re (((Wᴴ * (Aᴴ * A)) * W) i i) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hre : RCLike.re (((Wᴴ * (Aᴴ * A)) * W) i i) =
      ∑ a : Fin n, RCLike.re (star ((A * W) a i) * (A * W) a i) := by
    have hmat : (Wᴴ * (Aᴴ * A)) * W = (A * W)ᴴ * (A * W) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat, Matrix.mul_apply, map_sum]
    simp only [Matrix.conjTranspose_apply]
  rw [hre]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.star_def, mul_comm ((starRingEnd 𝕜) _), RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

private theorem traceNorm_krausChannel_le_fin {m n : ℕ} {κ 𝕜 : Type*} [Fintype κ] [RCLike 𝕜]
    (K : κ → Matrix (Fin n) (Fin m) 𝕜) (hK : ∑ r : κ, (K r)ᴴ * K r = 1)
    (X : Matrix (Fin m) (Fin m) 𝕜) :
    (Matrix.krausChannel K X).traceNorm ≤ X.traceNorm := by
  obtain ⟨P, hP, hPKX⟩ := Matrix.exists_unitary_mul_posSemidef (Matrix.krausChannel K X)
  obtain ⟨U, V, hX⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary X
  let Pu : Matrix.unitaryGroup (Fin n) 𝕜 := ⟨P, hP⟩
  let σ : Fin m → ℝ := fun i ↦ (Matrix.toEuclideanLin X).singularValues i
  let D : Matrix (Fin m) (Fin m) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
  have hnorm_P : ∀ v : EuclideanSpace 𝕜 (Fin n),
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P v‖ = ‖v‖ := fun v ↦
    ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)) hP) v
  have hcol_norm : ∀ (W : Matrix (Fin m) (Fin m) 𝕜) (hW : Wᴴ * W = 1) (i : Fin m),
      ∑ r : κ, ‖WithLp.toLp 2 (fun a : Fin n ↦ (K r * W) a i)‖ ^ 2 = 1 := by
    intro W hW i; simp_rw [norm_sq_col_eq_re]
    have hsum : (∑ r : κ, RCLike.re (((Wᴴ * ((K r)ᴴ * K r)) * W) i i)) =
        RCLike.re (((Wᴴ * (∑ r : κ, (K r)ᴴ * K r)) * W) i i) := by
      simp only [← map_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    rw [hsum, hK, Matrix.mul_one, hW, Matrix.one_apply_eq, RCLike.one_re]
  have hU_orth : (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ * (U : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  have hVh_orth : ((V : Matrix (Fin m) (Fin m) 𝕜)ᴴ)ᴴ * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem V.2]
  have htr : RCLike.re (P * Matrix.krausChannel K X).trace =
      ∑ i : Fin m, RCLike.re (∑ r : κ,
        ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
          (U : Matrix (Fin m) (Fin m) 𝕜)) i i) * σ i := by
    rw [Matrix.krausChannel_apply, Finset.mul_sum, Matrix.trace_sum]
    have hterm : ∀ r : κ, (P * (K r * X * (K r)ᴴ)).trace =
        (((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
          (U : Matrix (Fin m) (Fin m) 𝕜)) * D).trace := by
      intro r; conv_lhs => rw [hX]
      rw [show P * (K r * ((U : Matrix (Fin m) (Fin m) 𝕜) * D *
          (V : Matrix (Fin m) (Fin m) 𝕜)) * (K r)ᴴ) =
          (P * K r * (U : Matrix (Fin m) (Fin m) 𝕜) * D) *
            ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hsum_mat : (∑ r : κ, (V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
        (U : Matrix (Fin m) (Fin m) 𝕜)) * D =
        ∑ r : κ, ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
          (U : Matrix (Fin m) (Fin m) 𝕜)) * D := Finset.sum_mul _ _ _
    simp_rw [hterm, ← Matrix.trace_sum, ← hsum_mat]
    rw [Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, D, Matrix.mul_diagonal, Matrix.sum_apply, RCLike.mul_re,
      RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero]
  have hle_one : ∀ i : Fin m,
      RCLike.re (∑ r : κ, ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
        (U : Matrix (Fin m) (Fin m) 𝕜)) i i) ≤ 1 := by
    intro i
    let x : κ → EuclideanSpace 𝕜 (Fin n) := fun r ↦
      WithLp.toLp 2 (fun a : Fin n ↦ (K r * (U : Matrix (Fin m) (Fin m) 𝕜)) a i)
    let y : κ → EuclideanSpace 𝕜 (Fin n) := fun r ↦
      WithLp.toLp 2 (fun a : Fin n ↦ (K r * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ) a i)
    have hinner : ∀ r : κ,
        ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
          (U : Matrix (Fin m) (Fin m) 𝕜)) i i =
          inner 𝕜 (y r) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P (x r)) := by
      intro r
      have hmat : (V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
          (U : Matrix (Fin m) (Fin m) 𝕜) =
          (K r * (V : Matrix (Fin m) (Fin m) 𝕜)ᴴ)ᴴ *
            (P * (K r * (U : Matrix (Fin m) (Fin m) 𝕜))) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hmat, Matrix.mul_apply, PiLp.inner_apply]
      simp_rw [RCLike.inner_apply', Matrix.toEuclideanCLM_apply_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def]
      rfl
    have hnorm_sum :
        ‖∑ r : κ, inner 𝕜 (y r) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P (x r))‖ ≤
          ∑ r : κ, ‖y r‖ * ‖x r‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      have hle := norm_inner_le_norm (𝕜 := 𝕜) (y r)
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P (x r))
      rwa [hnorm_P (x r)] at hle
    have hcs : (∑ r : κ, ‖y r‖ * ‖x r‖) ^ 2 ≤
        (∑ r : κ, ‖y r‖ ^ 2) * (∑ r : κ, ‖x r‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ ‖y r‖) (fun r ↦ ‖x r‖)
    rw [hcol_norm _ hVh_orth i, hcol_norm _ hU_orth i, mul_one] at hcs
    have hsum_le : ∑ r : κ, ‖y r‖ * ‖x r‖ ≤ 1 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun r : κ ↦ ‖y r‖ * ‖x r‖)
        fun r _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    simp_rw [hinner]; exact (RCLike.re_le_norm _).trans (hnorm_sum.trans hsum_le)
  calc (Matrix.krausChannel K X).traceNorm
      = (P * Matrix.krausChannel K X).traceNorm := (Matrix.traceNorm_unitary_mul Pu _).symm
    _ = RCLike.re (P * Matrix.krausChannel K X).trace := hPKX.traceNorm_eq_re_trace
    _ = ∑ i : Fin m, RCLike.re (∑ r : κ,
          ((V : Matrix (Fin m) (Fin m) 𝕜) * (K r)ᴴ * P * K r *
            (U : Matrix (Fin m) (Fin m) 𝕜)) i i) * σ i := htr
    _ ≤ ∑ i : Fin m, 1 * σ i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hle_one i) ((Matrix.toEuclideanLin X).singularValues_nonneg i)
    _ = X.traceNorm := by simp [σ, Matrix.traceNorm_eq_sum_singularValues_fin]

/-- **Trace-norm contractivity of trace-preserving Kraus channels**: if `K : κ → Matrix n m 𝕜`
satisfies `∑ r, (K r)ᴴ * K r = 1`, then `(Matrix.krausChannel K X).traceNorm ≤ X.traceNorm` for
every square matrix `X : Matrix m m 𝕜`. -/
theorem traceNorm_krausChannel_le {m n κ 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype κ] [RCLike 𝕜]
    (K : κ → Matrix n m 𝕜) (hK : ∑ r : κ, (K r)ᴴ * K r = 1) (X : Matrix m m 𝕜) :
    (Matrix.krausChannel K X).traceNorm ≤ X.traceNorm := by
  classical
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let K' : κ → Matrix (Fin (Fintype.card n)) (Fin (Fintype.card m)) 𝕜 :=
    fun r ↦ (K r).submatrix en.symm em.symm
  have hK' : ∑ r : κ, (K' r)ᴴ * K' r = 1 := by
    ext i j
    have hswap : (∑ r : κ, ((K' r)ᴴ * K' r) i j) =
        (∑ r : κ, (K r)ᴴ * K r) (em.symm i) (em.symm j) := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, K']
      exact Finset.sum_congr rfl fun r _ ↦
        Equiv.sum_comp en.symm fun a ↦ star (K r a (em.symm i)) * K r a (em.symm j)
    rw [Matrix.sum_apply, hswap, hK]; simp [Matrix.one_apply, em.symm.injective.eq_iff]
  have hchan : Matrix.krausChannel K' (X.submatrix em.symm em.symm) =
      (Matrix.krausChannel K X).submatrix en.symm en.symm := by
    ext i j
    simp only [Matrix.krausChannel_apply, Matrix.sum_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K']
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : ∀ a : Fin (Fintype.card m),
        (∑ b : Fin (Fintype.card m), K r (en.symm i) (em.symm b) * X (em.symm b) (em.symm a)) =
          ∑ b : m, K r (en.symm i) b * X b (em.symm a) := fun a ↦
      Equiv.sum_comp em.symm fun b ↦ K r (en.symm i) b * X b (em.symm a)
    simp_rw [h1]
    exact Equiv.sum_comp em.symm fun a ↦
      (∑ b : m, K r (en.symm i) b * X b a) * star (K r (en.symm j) a)
  rw [← Matrix.traceNorm_submatrix_equiv en.symm en.symm (Matrix.krausChannel K X), ← hchan,
    ← Matrix.traceNorm_submatrix_equiv em.symm em.symm X]
  exact traceNorm_krausChannel_le_fin K' hK' (X.submatrix em.symm em.symm)

/-- Conjugating any square matrix `X` by an isometry `W` (`Wᴴ * W = 1`) preserves the trace norm:
`(W * X * Wᴴ).traceNorm = X.traceNorm`. -/
theorem traceNorm_conj_of_conjTranspose_mul_self {m n 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [RCLike 𝕜] {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) (X : Matrix m m 𝕜) :
    (W * X * Wᴴ).traceNorm = X.traceNorm := by
  classical
  refine le_antisymm ?_ ?_
  · have hK : ∑ _ : Unit, Wᴴ * W = 1 := by simp [hW]
    simpa [Matrix.krausChannel_apply] using traceNorm_krausChannel_le (fun _ : Unit ↦ W) hK X
  · obtain ⟨P, hP, hPX⟩ := Matrix.exists_unitary_mul_posSemidef X
    let Q : Matrix n n 𝕜 := W * P * Wᴴ + (1 - W * Wᴴ)
    have hP_mul : P * Pᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hP]
    have h1 : (W * P * Wᴴ) * (W * Pᴴ * Wᴴ) = W * Wᴴ := by
      calc (W * P * Wᴴ) * (W * Pᴴ * Wᴴ)
          = W * P * (Wᴴ * W) * Pᴴ * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (P * Pᴴ) * Wᴴ := by rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = W * Wᴴ := by rw [hP_mul, Matrix.mul_one]
    have h2 : (W * P * Wᴴ) * (1 - W * Wᴴ) = 0 := by
      calc (W * P * Wᴴ) * (1 - W * Wᴴ)
          = W * P * Wᴴ - W * P * (Wᴴ * W) * Wᴴ := by
              simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = 0 := by rw [hW]; simp only [Matrix.mul_one, sub_self]
    have h3 : (1 - W * Wᴴ) * (W * Pᴴ * Wᴴ) = 0 := by
      calc (1 - W * Wᴴ) * (W * Pᴴ * Wᴴ)
          = W * Pᴴ * Wᴴ - W * (Wᴴ * W) * Pᴴ * Wᴴ := by
              simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hW]; simp only [Matrix.mul_one, sub_self]
    have h4 : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
      calc (1 - W * Wᴴ) * (1 - W * Wᴴ)
          = 1 - W * Wᴴ - W * Wᴴ + W * (Wᴴ * W) * Wᴴ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_assoc, sub_sub]
              abel
        _ = 1 - W * Wᴴ := by rw [hW]; simp only [Matrix.mul_one, sub_add_cancel]
    have hQ_mem : Q ∈ Matrix.unitaryGroup n 𝕜 := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; dsimp only [Q]
      have hconj : (W * P * Wᴴ + (1 - W * Wᴴ))ᴴ = W * Pᴴ * Wᴴ + (1 - W * Wᴴ) := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hconj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4,
        add_zero, zero_add, add_sub_cancel]
    have hQ_mul : Q * (W * X * Wᴴ) = W * (P * X) * Wᴴ := by
      dsimp only [Q]
      calc (W * P * Wᴴ + (1 - W * Wᴴ)) * (W * X * Wᴴ)
          = W * P * (Wᴴ * W) * X * Wᴴ + (W * X * Wᴴ - W * (Wᴴ * W) * X * Wᴴ) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = W * (P * X) * Wᴴ := by
              rw [hW]; simp only [Matrix.mul_one, sub_self, add_zero, Matrix.mul_assoc]
    calc X.traceNorm
        = (P * X).traceNorm := (Matrix.traceNorm_unitary_mul ⟨P, hP⟩ X).symm
      _ = RCLike.re (P * X).trace := hPX.traceNorm_eq_re_trace
      _ = RCLike.re (W * (P * X) * Wᴴ).trace := by
          rw [Matrix.trace_conj_of_conjTranspose_mul_self hW]
      _ = RCLike.re (Q * (W * X * Wᴴ)).trace := by rw [hQ_mul]
      _ ≤ (W * X * Wᴴ).traceNorm := Matrix.re_trace_unitary_mul_le_traceNorm _ hQ_mem

/-- **Trace-norm contractivity of partial trace over the left subsystem**:
`(Matrix.partialTraceLeft Y).traceNorm ≤ Y.traceNorm`. -/
theorem traceNorm_partialTraceLeft_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (Y : Matrix (m × n) (m × n) 𝕜) :
    (Matrix.partialTraceLeft Y).traceNorm ≤ Y.traceNorm := by
  classical
  let K : m → Matrix n (m × n) 𝕜 := fun k ↦ Matrix.of fun i p ↦ if p = (k, i) then 1 else 0
  have hK : ∑ k : m, (K k)ᴴ * K k = 1 := by
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Matrix.one_apply]
    by_cases h : (k₁, i₁) = (k₂, i₂)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp only [↓reduceIte]
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi
          simp [show (k₁, i₁) ≠ (k₁, i) from fun heq ↦ hi (Prod.ext_iff.mp heq).2.symm]
        · simp
      · intro k _ hk
        exact Finset.sum_eq_zero fun i _ ↦
          by simp [show (k₁, i₁) ≠ (k, i) from fun heq ↦ hk (Prod.ext_iff.mp heq).1.symm]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) h
      · simp
      · simp
      · simp
  have hpt : Matrix.partialTraceLeft Y = Matrix.krausChannel K Y := by
    ext i j
    simp only [Matrix.partialTraceLeft_apply, Matrix.krausChannel_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (k, j)]
    · rw [Finset.sum_eq_single (k, i)]
      · simp
      · rintro ⟨a, b⟩ _ hab
        by_cases ha : a = k <;> by_cases hb : b = i
        · exact absurd (Prod.ext ha hb) hab
        · simp [ha, hb]
        · simp [ha]
        · simp [ha]
      · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [hpt]; exact traceNorm_krausChannel_le K hK Y

/-- **Trace-norm contractivity of partial trace over the right subsystem**:
`(Matrix.partialTraceRight Y).traceNorm ≤ Y.traceNorm`. -/
theorem traceNorm_partialTraceRight_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (Y : Matrix (m × n) (m × n) 𝕜) :
    (Matrix.partialTraceRight Y).traceNorm ≤ Y.traceNorm := by
  have hpt : Matrix.partialTraceRight Y =
      Matrix.partialTraceLeft (Y.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)) := by
    ext i j; simp [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  rw [hpt]
  exact (traceNorm_partialTraceLeft_le _).trans_eq
    (Matrix.traceNorm_submatrix_equiv (Equiv.prodComm n m) (Equiv.prodComm n m) Y)

/-- **Trace-norm contractivity of multipartite single-site marginals**:
`(Matrix.marginal i Γ).traceNorm ≤ Γ.traceNorm`. -/
theorem traceNorm_marginal_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [RCLike 𝕜]
    (i : ι) (Γ : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    (Matrix.marginal i Γ).traceNorm ≤ Γ.traceNorm := by
  rw [Matrix.marginal_def, Matrix.sitePerm_def]
  exact (traceNorm_partialTraceLeft_le _).trans_eq
    (Matrix.traceNorm_submatrix_equiv (Matrix.piSplitRight i α).symm
      (Matrix.piSplitRight i α).symm Γ)

/-- **Trace-norm contractivity under Stinespring unitary dilation**: for any isometric ancilla
embedding `V : Matrix (m × n) m 𝕜` (`Vᴴ * V = 1`) and joint unitary `U ∈ unitaryGroup (m × n) 𝕜`,
tracing out the ancilla after evolving `X` by `U` contracts the trace norm. -/
theorem traceNorm_stinespring_le {m n 𝕜 : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (V : Matrix (m × n) m 𝕜) (hV : Vᴴ * V = 1)
    (U : Matrix.unitaryGroup (m × n) 𝕜) (X : Matrix m m 𝕜) :
    (Matrix.partialTraceRight
      ((U : Matrix (m × n) (m × n) 𝕜) * (V * X * Vᴴ) *
        (U : Matrix (m × n) (m × n) 𝕜)ᴴ)).traceNorm ≤ X.traceNorm := by
  calc (Matrix.partialTraceRight
        ((U : Matrix (m × n) (m × n) 𝕜) * (V * X * Vᴴ) *
          (U : Matrix (m × n) (m × n) 𝕜)ᴴ)).traceNorm
      ≤ ((U : Matrix (m × n) (m × n) 𝕜) * (V * X * Vᴴ) *
          (U : Matrix (m × n) (m × n) 𝕜)ᴴ).traceNorm := traceNorm_partialTraceRight_le _
    _ = (V * X * Vᴴ).traceNorm := by
        rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
          Matrix.traceNorm_mul_unitary _ (star U), Matrix.traceNorm_unitary_mul U]
    _ = X.traceNorm := traceNorm_conj_of_conjTranspose_mul_self hV X

/-- Any computational-basis projector `Matrix.single s₀ s₀ (1 : ℂ)` on a finite type is a
density matrix. -/
theorem single_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (s₀ : ι) :
    (Matrix.single s₀ s₀ (1 : ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext a b; by_cases ha : a = s₀ <;> by_cases hb : b = s₀ <;>
        simp [Matrix.single_apply, ha, hb, and_comm]
    · simp only [dotProduct, Matrix.mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single s₀]
      · rw [Finset.sum_eq_single s₀]
        · simp only [Pi.star_apply, RCLike.star_def, and_self, ↓reduceIte, one_mul]
          rw [mul_comm ((starRingEnd ℂ) (x s₀)) (x s₀), Complex.mul_conj]
          exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
        · intro c _ hc; simp [hc.symm]
        · simp
      · intro b _ hb; simp [hb.symm]
      · simp
  · simp [Matrix.trace]

private lemma diag_re_nonneg_and_eq {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (i : ι) :
    0 ≤ (ρ i i).re ∧ ρ i i = ((ρ i i).re : ℂ) := by
  classical
  have hdiag : 0 ≤ ρ i i := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
  exact ⟨(Complex.nonneg_iff.mp hdiag).1, Complex.ext rfl (Complex.nonneg_iff.mp hdiag).2.symm⟩

/-- Computational-basis Born measurement probability mass function `i ↦ (ρ i i).re` of a
finite-dimensional quantum density matrix `ρ : Matrix ι ι ℂ`. -/
noncomputable def diagPMF {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.IsDensityMatrix) : PMF ι :=
  ⟨fun i ↦ ENNReal.ofReal (ρ i i).re, by
    have hsum_eq : (∑ i : ι, ENNReal.ofReal (ρ i i).re) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · have htr : ∑ i : ι, (ρ i i).re = 1 := by
          simpa [Matrix.trace] using congrArg Complex.re hρ.trace
        rw [htr, ENNReal.ofReal_one]
      · intro i _; exact (diag_re_nonneg_and_eq hρ i).1
    rw [← hsum_eq]; exact hasSum_fintype _⟩

theorem diagPMF_def {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) :
    (diagPMF ρ hρ : ι → ENNReal) = fun i ↦ ENNReal.ofReal (ρ i i).re := by rfl

theorem diagPMF_apply {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.IsDensityMatrix) (i : ι) :
    diagPMF ρ hρ i = ENNReal.ofReal (ρ i i).re := by rfl

@[simp, grind =]
theorem diagPMF_toReal {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.IsDensityMatrix) (i : ι) :
    (diagPMF ρ hρ i).toReal = (ρ i i).re :=
  ENNReal.toReal_ofReal (diag_re_nonneg_and_eq hρ i).1

/-- **Born measurement total-variation bound**: the statistical (total-variation) distance between
the computational-basis Born distributions of two density matrices `ρ` and `σ` is bounded above by
one half of their trace distance `1 / 2 * (ρ - σ).traceNorm`. -/
theorem statisticalDistance_diagPMF_le_half_traceNorm {ι : Type*} [Fintype ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Computability.statisticalDistance (diagPMF ρ hρ) (diagPMF σ hσ) ≤
      (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  classical
  rw [Computability.statisticalDistance_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let P : ι → Matrix ι ι ℂ := fun i ↦ Matrix.single i i (1 : ℂ)
  have hP : ∑ i : ι, (P i)ᴴ * P i = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P,
      Matrix.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i = a
      · subst hi; simp [hab]
      · simp [hi]
  have hdeph : Matrix.krausChannel P (ρ - σ) = Matrix.diagonal fun i : ι ↦ (ρ - σ) i i := by
    ext a b
    simp only [Matrix.krausChannel_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, P, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i = a
      · subst hi; simp [hab]
      · simp [hi]
  have hdiag_norm :
      ∀ i : ι, ‖(ρ - σ) i i‖ = |(diagPMF ρ hρ i).toReal - (diagPMF σ hσ i).toReal| := by
    intro i; rw [diagPMF_toReal, diagPMF_toReal]
    conv_lhs =>
      rw [Matrix.sub_apply, (diag_re_nonneg_and_eq hρ i).2, (diag_re_nonneg_and_eq hσ i).2,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc ∑ i : ι, |(diagPMF ρ hρ i).toReal - (diagPMF σ hσ i).toReal|
      = ∑ i : ι, ‖(ρ - σ) i i‖ := Finset.sum_congr rfl fun i _ ↦ (hdiag_norm i).symm
    _ = (Matrix.diagonal fun i : ι ↦ (ρ - σ) i i).traceNorm := (Matrix.traceNorm_diagonal _).symm
    _ = (Matrix.krausChannel P (ρ - σ)).traceNorm := by rw [hdeph]
    _ ≤ (ρ - σ).traceNorm := traceNorm_krausChannel_le P hP (ρ - σ)

/-- Data-processing Born total-variation bound after applying any trace-preserving Kraus channel
`K : κ → Matrix ι' ι ℂ`. -/
theorem statisticalDistance_diagPMF_krausChannel_le {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [Fintype κ] (K : κ → Matrix ι' ι ℂ) (hK : ∑ r : κ, (K r)ᴴ * K r = 1)
    (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Computability.statisticalDistance
      (diagPMF (Matrix.krausChannel K ρ)
        ((Matrix.isQuantumChannel_krausChannel hK).isDensityMatrix hρ))
      (diagPMF (Matrix.krausChannel K σ)
        ((Matrix.isQuantumChannel_krausChannel hK).isDensityMatrix hσ)) ≤
      (1 / 2 : ℝ) * (ρ - σ).traceNorm := by
  refine (statisticalDistance_diagPMF_le_half_traceNorm _ _ _ _).trans ?_
  rw [← map_sub (Matrix.krausChannel K) ρ σ]
  exact mul_le_mul_of_nonneg_left (traceNorm_krausChannel_le K hK (ρ - σ)) (by norm_num)

end KrausAndTraceNorm

end PaperLib.LinearOptics
