/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness
public import TauCeti.Analysis.Fredholm.CompactPerturbation

import TauCeti.Analysis.Fredholm.Pow
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Riesz–Schauder Spectral Corollaries and Unilateral Shift Index Realizations

Building directly on `ContinuousLinearMap.IsFredholm`
(`Mathlib.Analysis.Normed.Operator.Fredholm.Basic`), `ContinuousLinearMap.index`
(`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index`), `TauCeti.Analysis.Fredholm.*`,
`TauCeti.Analysis.Normed.Operator.Compact.*`, and
`PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness`, this module establishes
non-duplicate Riesz–Schauder spectral and Fredholm-index corollaries under standard Lean axioms:

1. **Rescaled compact perturbations of the identity**: for any compact endomorphism `K` and
   nonzero scalar `c ≠ 0` on a Banach space over an `IsRCLikeNormedField`, `c • 1 - K` is
   Fredholm of index `0` (`PaperLib.Analysis.Fredholm.isFredholm_smul_one_sub_compact_index_zero`).
2. **Riesz–Schauder eigenvalue limits and Fredholm alternative**: every injective sequence of
   eigenvalues of a compact operator converges to `0`
   (`PaperLib.Analysis.Fredholm.riesz_schauder_eigenvalue_tendsto_zero`), `0` is the sole possible
   accumulation point of the eigenvalue set even on incomplete normed spaces
   (`PaperLib.Analysis.Fredholm.riesz_schauder_accPt_eigenvalues_eq_zero`), and on Banach spaces
   over an `IsRCLikeNormedField` every `μ ≠ 0` satisfies the combined Fredholm alternative for
   `μ • 1 - K` (`PaperLib.Analysis.Fredholm.riesz_schauder_fredholm_alternative`).
3. **Unilateral shift index realizations and compact-perturbation obstruction**: powers of the
   unilateral right and left shifts on `ℓ²(ℕ, ℂ)` realize every integer `k : ℤ` as a Fredholm
   index (`PaperLib.Analysis.Fredholm.exists_fredholm_index_eq`), and `lp.unilateralShift`
   cannot be written as `1 + K` for any compact operator `K`
   (`PaperLib.Analysis.Fredholm.unilateralShift_ne_one_add_compact`).

## Main results

* `PaperLib.Analysis.Fredholm.isFredholm_smul_one_sub_compact_index_zero`: `c • 1 - K` is
  Fredholm with index `0` for `K` compact and `c ≠ 0`.
* `PaperLib.Analysis.Fredholm.riesz_schauder_eigenvalue_tendsto_zero`: every injective sequence
  of eigenvalues of a compact operator tends to `0`.
* `PaperLib.Analysis.Fredholm.riesz_schauder_accPt_eigenvalues_eq_zero`: `0` is the only
  possible accumulation point of the eigenvalue set of a compact operator.
* `PaperLib.Analysis.Fredholm.riesz_schauder_fredholm_alternative`: combined index-`0` Fredholm
  and spectral-eigenvalue alternative at `μ ≠ 0`.
* `PaperLib.Analysis.Fredholm.exists_fredholm_index_eq`: surjectivity of the Fredholm index onto
  `ℤ` via shift powers on `ℓ²(ℕ, ℂ)`.
* `PaperLib.Analysis.Fredholm.unilateralShift_ne_one_add_compact`: `lp.unilateralShift ≠ 1 + K`
  for every compact operator `K` on `ℓ²(ℕ, ℂ)`.

## References

* [J. B. Conway, *A course in functional analysis*][conway1990] (1990), Grad. Texts Math 96,
  Chapters VI and XI, ISBN 0-387-97245-5, Zbl 0706.46003.
* [W. Rudin, *Functional analysis*][rudin1991] (1991), New York, NY: McGraw-Hill, Chapter 4, ISBN
  0-07-054236-8, Zbl 0867.46001.
* [N. Bourbaki, *Théories Spectrales. Chapitres 3 à 5*][bourbaki2023] (2023), Springer Cham,
  Chapitre III, §3, doi:10.1007/978-3-031-19505-1, ISBN 978-3-031-19504-4.

## Tags

Fredholm operator, Fredholm index, compact perturbation, Riesz–Schauder theory,
Fredholm alternative, unilateral shift
-/

public section

noncomputable section

open Filter Module Topology

namespace PaperLib.Analysis.Fredholm

/-! ### 1. Rescaled Compact Perturbations of the Identity -/

section RescaledCompact

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- For any compact endomorphism `K : E →L[𝕜] E` and any nonzero scalar `c ≠ 0`, `c • 1 - K` is
Fredholm of index `0`. -/
theorem isFredholm_smul_one_sub_compact_index_zero {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    {c : 𝕜} (hc : c ≠ 0) :
    (c • (1 : E →L[𝕜] E) - K).IsFredholm ∧ (c • (1 : E →L[𝕜] E) - K).index = 0 := by
  have hKc : IsCompactOperator (c⁻¹ • K) := by simpa using hK.smul c⁻¹
  have heq : c • (1 : E →L[𝕜] E) - K = c • (1 - c⁻¹ • K) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [heq]
  exact ⟨(TauCeti.isFredholm_one_sub hKc).smul hc,
    by rw [ContinuousLinearMap.index_smul _ hc, ContinuousLinearMap.index_one_sub_eq_zero hKc]⟩

end RescaledCompact

/-! ### 2. Riesz–Schauder Spectral Theory for Compact Operators -/

section RieszSchauder

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Riesz–Schauder Convergence of Distinct Eigenvalues to Zero.** Every injective sequence
`μ : ℕ → 𝕜` of eigenvalues of a compact operator `K : E →L[𝕜] E` converges to `0`. -/
theorem riesz_schauder_eigenvalue_tendsto_zero {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    {μ : ℕ → 𝕜} (hinj : Function.Injective μ)
    (heig : ∀ n : ℕ, Module.End.HasEigenvalue (K : Module.End 𝕜 E) (μ n)) :
    Tendsto μ atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : Set 𝕜 := {ν : 𝕜 | Module.End.HasEigenvalue (K : Module.End 𝕜 E) ν ∧ ε ≤ ‖ν‖}
  have hS_fin : S.Finite := hK.finite_eigenvalues_norm_ge hε
  have hpre_fin : (μ ⁻¹' S).Finite := hS_fin.preimage hinj.injOn
  obtain ⟨N, hN⟩ := hpre_fin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  by_contra hge
  push Not at hge
  have hmem : n ∈ μ ⁻¹' S := ⟨heig n, hge⟩
  have hle : n ≤ N := hN hmem
  omega

/-- Zero is the only possible accumulation point of the set of eigenvalues of a compact operator. -/
theorem riesz_schauder_accPt_eigenvalues_eq_zero {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    {μ : 𝕜} (hμ : AccPt μ (𝓟 {ν : 𝕜 | Module.End.HasEigenvalue (K : Module.End 𝕜 E) ν})) :
    μ = 0 := by
  by_contra hzero
  have hpos : 0 < ‖μ‖ / 2 := by positivity
  let S : Set 𝕜 := {ν : 𝕜 | Module.End.HasEigenvalue (K : Module.End 𝕜 E) ν ∧ ‖μ‖ / 2 ≤ ‖ν‖}
  have hS : S.Finite := hK.finite_eigenvalues_norm_ge hpos
  have hnear : ∀ᶠ ν in 𝓝 μ, ‖μ‖ / 2 < ‖ν‖ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds
      (half_lt_self (norm_pos_iff.mpr hzero))
  have havoid : ∀ᶠ ν in 𝓝 μ, ν ∉ S \ {μ} :=
    (hS.sdiff).isClosed.compl_mem_nhds (by simp)
  obtain ⟨ν, ⟨hne, hν⟩, hnorm, hnot⟩ :=
    ((accPt_iff_frequently.mp hμ).and_eventually (hnear.and havoid)).exists
  exact hnot ⟨⟨hν, hnorm.le⟩, hne⟩

end RieszSchauder

section RieszSchauderBanach

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Riesz–Schauder Fredholm Alternative for Compact Operators.** On a Banach space `E` over an
`IsRCLikeNormedField`, for every compact operator `K : E →L[𝕜] E` and every nonzero scalar
`μ ≠ 0`:
1. `μ • 1 - K` is Fredholm of index `0`.
2. `μ` belongs to the spectrum `spectrum 𝕜 K` if and only if `μ` is an eigenvalue of `K`. -/
theorem riesz_schauder_fredholm_alternative {K : E →L[𝕜] E} (hK : IsCompactOperator K)
    {μ : 𝕜} (hμ : μ ≠ 0) :
    (μ • (1 : E →L[𝕜] E) - K).IsFredholm ∧
      (μ • (1 : E →L[𝕜] E) - K).index = 0 ∧
      (Module.End.HasEigenvalue (K : Module.End 𝕜 E) μ ↔ μ ∈ spectrum 𝕜 K) :=
  let h := isFredholm_smul_one_sub_compact_index_zero hK hμ
  ⟨h.1, h.2, hK.hasEigenvalue_iff_mem_spectrum hμ⟩

end RieszSchauderBanach

/-! ### 3. Unilateral Shift Index Realizations and Compact Obstruction -/

section ShiftWitnesses

/-- Every integer `k : ℤ` is realized as the Fredholm index of an explicit power of the
unilateral right or left shift on `ℓ²(ℕ, ℂ)`. -/
theorem exists_fredholm_index_eq (k : ℤ) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      T.IsFredholm ∧ T.index = k := by
  cases k with
  | ofNat n =>
    refine ⟨lp.unilateralLeftShift ^ n, lp.isFredholm_unilateralLeftShift.pow n, ?_⟩
    rw [ContinuousLinearMap.index_pow _ lp.isFredholm_unilateralLeftShift n,
      lp.index_unilateralLeftShift, mul_one]
    rfl
  | negSucc n =>
    refine ⟨lp.unilateralShift ^ (n + 1), lp.isFredholm_unilateralShift.pow (n + 1), ?_⟩
    rw [ContinuousLinearMap.index_pow _ lp.isFredholm_unilateralShift (n + 1),
      lp.index_unilateralShift]
    omega

/-- Separation witness via compact-perturbation invariance: the unilateral right shift cannot be
written as `1 + K` for any compact operator `K` on `ℓ²(ℕ, ℂ)`, because its Fredholm index is
`-1 ≠ 0`. -/
theorem unilateralShift_ne_one_add_compact
    (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (hK : IsCompactOperator K) :
    lp.unilateralShift ≠ (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) + K := by
  intro heq
  have hidx : lp.unilateralShift.index = 0 := by
    rw [heq, ContinuousLinearMap.index_one_add_eq_zero hK]
  rw [lp.index_unilateralShift] at hidx
  norm_num at hidx

end ShiftWitnesses

end PaperLib.Analysis.Fredholm
