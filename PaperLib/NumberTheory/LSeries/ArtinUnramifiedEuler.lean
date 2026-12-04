module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinGlobal
public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# Unramified Local and Partial Euler Products for Artin `L`-Series

This module establishes the finite-order complex matrix determinant identity
`exp (∑' m, tr(A^(m+1)) / (m+1) * t^(m+1)) = det (1 - t • A)⁻¹` for `‖t‖ < 1`, bridges it to the
unramified local Artin Euler factors `TauCeti.LFunctions.artinLocalFactor`, and develops the
classical unramified Artin logarithmic series `NumberField.unramifiedArtinLog` and partial Artin
`L`-series `NumberField.unramifiedArtinL` relative to an arbitrary finite excluded set of primes.

All results are proved under standard Lean axioms.

## Main definitions

* `NumberField.unramifiedArtinLog`: the logarithmic partial Artin series
  `∑' 𝔭 ∉ S, artinLocalLog k K χ 𝔭 s` for a finite set `S` of primes of `k`.
* `NumberField.unramifiedArtinL`: the partial Artin `L`-series
  `exp (unramifiedArtinLog k K S χ s)`.

## Main results

* `NumberField.det_one_sub_smul_ne_zero_of_pow_eq_one`,
  `NumberField.summable_trace_pow_div_mul_pow_of_pow_eq_one`,
  `NumberField.exp_tsum_trace_pow_div_eq_inv_det_one_sub_smul`: determinant nonvanishing,
  summability, and exponential trace-series identity for finite-order complex matrices.
* `NumberField.det_one_sub_smul_hom_conj`: conjugacy invariance of `det (1 - t • A σ)` for a
  matrix representation `A`.
* `NumberField.artinLocalLog_eq_tsum_of_notMem_ramifiedPrimes`,
  `NumberField.artinLocalFactor_eq_inv_det_one_sub_smul`,
  `NumberField.artinLocalFactor_one_eq_inv_one_sub`: unramified local Euler factor identities.
* `NumberField.summable_artinLocalLog_of_one_lt_re`,
  `NumberField.summable_artinLocalLog_compl_of_one_lt_re`: absolute convergence on `{1 < s.re}`.
* `NumberField.unramifiedArtinL_add`, `NumberField.unramifiedArtinL_nsmul`,
  `NumberField.unramifiedArtinL_sum_nsmul`, `NumberField.unramifiedArtinL_subset_mul_prod`:
  multiplicativity in the character and compatibility with enlarging the excluded prime set.
* `NumberField.artinLFunction_eq_unramifiedArtinL_mul_prod` and
  `NumberField.dedekindZetaC_eq_unramifiedArtinL_one_mul_prod`: comparison with the global Artin
  `L`-function and Dedekind zeta function.
* `NumberField.hasProd_artinLocalFactor_unramifiedArtinL`: infinite Euler product representation.
* `NumberField.analyticOnNhd_unramifiedArtinLog` and
  `NumberField.analyticOnNhd_unramifiedArtinL`: analyticity on `{s : ℂ | 1 < s.re}`.
-/

public section

open Complex Filter IsDedekindDomain TauCeti.LFunctions
open scoped BigOperators NumberField Topology nonZeroDivisors

namespace NumberField

/-! ### Finite-order complex matrix determinant and trace series -/

section FiniteOrderMatrix

private theorem norm_eq_one_of_pow_eq_one {μ : ℂ} {n : ℕ} (hn : n ≠ 0) (hμ : μ ^ n = 1) :
    ‖μ‖ = 1 := by
  have hpow : ‖μ‖ ^ n = 1 := by rw [← norm_pow, hμ, norm_one]
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg μ) hlt hn).ne hpow
  · exact (one_lt_pow₀ hgt hn).ne' hpow

private theorem tsum_pow_succ_div_succ_eq_neg_log {w : ℂ} (hw : ‖w‖ < 1) :
    (∑' m : ℕ, w ^ (m + 1) / ((m : ℂ) + 1)) = -Complex.log (1 - w) := by
  have h := Complex.hasSum_taylorSeries_neg_log hw
  have h0 := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at h0
  simpa using h0.symm

private theorem summable_pow_succ_div_succ {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun m : ℕ ↦ w ^ (m + 1) / ((m : ℂ) + 1) := by
  have h := (Complex.hasSum_taylorSeries_neg_log hw).summable.comp_injective Nat.succ_injective
  simpa [Function.comp_def, Nat.cast_succ] using h

private theorem exists_eigenvalues_det_and_trace {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} {n : ℕ} (hn : n ≠ 0) (hA : A ^ n = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℂ),
      (∀ i, (v i) ^ n = 1) ∧
      (∀ t : ℂ, (1 - t • A).det = ∏ i, (1 - t * v i)) ∧
      (∀ m : ℕ, (A ^ m).trace = ∑ i, (v i) ^ m) := by
  classical
  let f : Module.End ℂ (d → ℂ) := Matrix.toLin' A
  have hf : f ^ n = 1 := by
    rw [← Matrix.toLin'_pow, hA, Matrix.toLin'_one]
    rfl
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let S : Finset ℂ := (Module.End.finite_hasEigenvalue f).toFinset
  have hsem : f.IsSemisimple := Module.End.isSemisimple_of_pow_eq_one hnC hf
  have hindep : iSupIndep (fun μ : S ↦ f.eigenspace μ.1) :=
    f.eigenspaces_iSupIndep.comp Subtype.val_injective
  have htop : (⨆ μ : S, f.eigenspace μ.1) = ⊤ := by
    rw [eq_top_iff, ← hsem.iSup_eigenspace_eq_top, iSup_le_iff]
    intro μ
    by_cases hμ : f.HasEigenvalue μ
    · exact le_iSup (fun ν : S ↦ f.eigenspace ν.1)
        ⟨μ, (Module.End.finite_hasEigenvalue f).mem_toFinset.mpr hμ⟩
    · have hbot : f.eigenspace μ = ⊥ := by
        by_contra hne
        exact hμ hne
      rw [hbot]
      exact bot_le
  have hint : DirectSum.IsInternal (fun μ : S ↦ f.eigenspace μ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop
  let b : ∀ μ : S, Module.Basis (Fin (Module.finrank ℂ (f.eigenspace μ.1))) ℂ (f.eigenspace μ.1) :=
    fun μ ↦ Module.finBasis ℂ (f.eigenspace μ.1)
  let B := hint.collectedBasis b
  let ι : Type := Σ μ : S, Fin (Module.finrank ℂ (f.eigenspace μ.1))
  let v : ι → ℂ := fun i ↦ i.1.1
  have hfeig : ∀ i : ι, f (B i) = v i • B i := fun i ↦
    Module.End.mem_eigenspace_iff.mp (hint.collectedBasis_mem b i)
  have hmat : LinearMap.toMatrix B B f = Matrix.diagonal v := by
    ext j i
    rw [LinearMap.toMatrix_apply, hfeig i, map_smul, Finsupp.smul_apply, B.repr_self,
      Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  refine ⟨ι, inferInstance, v, ?_, ?_, ?_⟩
  · intro i
    exact Module.End.pow_eq_one_of_hasEigenvalue hf
      ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp i.1.2)
  · intro t
    have hlin : Matrix.toLin' (1 - t • A) = (1 : Module.End ℂ (d → ℂ)) - t • f := by
      rw [map_sub, Matrix.toLin'_one, map_smul]
      rfl
    have hdet :
        (1 - t • A).det = (LinearMap.toMatrix B B ((1 : Module.End ℂ (d → ℂ)) - t • f)).det := by
      rw [← LinearMap.det_toLin', hlin, LinearMap.det_toMatrix]
    rw [hdet, map_sub, LinearMap.toMatrix_one, map_smul, hmat]
    have hdiag : (1 : Matrix ι ι ℂ) - t • Matrix.diagonal v =
        Matrix.diagonal (fun i ↦ 1 - t * v i) := by
      ext j i
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hdiag, Matrix.det_diagonal]
  · intro m
    have htr : (A ^ m).trace = (LinearMap.toMatrix B B (f ^ m)).trace := by
      rw [← LinearMap.trace_eq_matrix_trace ℂ B (f ^ m),
        LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ d) (f ^ m),
        LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_pow, LinearMap.toMatrix'_toLin']
    rw [htr, ← LinearMap.toMatrix_pow, hmat, Matrix.diagonal_pow, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ Pi.pow_apply _ _ _

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- If `A` is a complex square matrix of finite order `n ≠ 0` and `‖t‖ < 1`, then `1 - t • A` has
nonzero determinant. -/
theorem det_one_sub_smul_ne_zero_of_pow_eq_one {A : Matrix d d ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : A ^ n = 1) {t : ℂ} (ht : ‖t‖ < 1) : (1 - t • A).det ≠ 0 := by
  obtain ⟨ι, _, v, hv, hdet, -⟩ := exists_eigenvalues_det_and_trace hn hA
  rw [hdet t, Finset.prod_ne_zero_iff]
  intro i _
  have hlt : ‖t * v i‖ < 1 := by
    rw [norm_mul, norm_eq_one_of_pow_eq_one hn (hv i), mul_one]
    exact ht
  intro h0
  have heq : t * v i = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- If `A` is a complex square matrix of finite order `n ≠ 0` and `‖t‖ < 1`, then the logarithmic
trace series `∑' m, tr(A^(m+1)) / (m+1) * t^(m+1)` is summable. -/
theorem summable_trace_pow_div_mul_pow_of_pow_eq_one {A : Matrix d d ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : A ^ n = 1) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun m : ℕ ↦ (A ^ (m + 1)).trace / ((m : ℂ) + 1) * t ^ (m + 1) := by
  obtain ⟨ι, _, v, hv, -, htr⟩ := exists_eigenvalues_det_and_trace hn hA
  have hterm : (fun m : ℕ ↦ (A ^ (m + 1)).trace / ((m : ℂ) + 1) * t ^ (m + 1)) =
      fun m : ℕ ↦ ∑ i : ι, (t * v i) ^ (m + 1) / ((m : ℂ) + 1) := by
    ext m
    rw [htr (m + 1), Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hterm]
  refine summable_sum fun i _ ↦ summable_pow_succ_div_succ ?_
  rw [norm_mul, norm_eq_one_of_pow_eq_one hn (hv i), mul_one]
  exact ht

/-- For a complex square matrix `A` of finite order `n ≠ 0` and `‖t‖ < 1`, the exponential of the
logarithmic trace series equals `det (1 - t • A)⁻¹`. -/
theorem exp_tsum_trace_pow_div_eq_inv_det_one_sub_smul {A : Matrix d d ℂ} {n : ℕ} (hn : n ≠ 0)
    (hA : A ^ n = 1) {t : ℂ} (ht : ‖t‖ < 1) :
    Complex.exp (∑' m : ℕ, (A ^ (m + 1)).trace / ((m : ℂ) + 1) * t ^ (m + 1)) =
      (1 - t • A).det⁻¹ := by
  obtain ⟨ι, _, v, hv, hdet, htr⟩ := exists_eigenvalues_det_and_trace hn hA
  have hlt : ∀ i : ι, ‖t * v i‖ < 1 := fun i ↦ by
    rw [norm_mul, norm_eq_one_of_pow_eq_one hn (hv i), mul_one]
    exact ht
  have hne : ∀ i : ι, 1 - t * v i ≠ 0 := fun i h0 ↦ by
    have h1 := hlt i
    rw [(sub_eq_zero.mp h0).symm, norm_one] at h1
    exact lt_irrefl 1 h1
  have hterm : (fun m : ℕ ↦ (A ^ (m + 1)).trace / ((m : ℂ) + 1) * t ^ (m + 1)) =
      fun m : ℕ ↦ ∑ i : ι, (t * v i) ^ (m + 1) / ((m : ℂ) + 1) := by
    ext m
    rw [htr (m + 1), Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hterm, Summable.tsum_finsetSum (fun i _ ↦ summable_pow_succ_div_succ (hlt i)),
    Complex.exp_sum, hdet t, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [tsum_pow_succ_div_succ_eq_neg_log (hlt i), Complex.exp_neg, Complex.exp_log (hne i)]

/-- Conjugacy invariance of `det (1 - t • A σ)` for any matrix representation `A : G →* M_d(ℂ)`. -/
theorem det_one_sub_smul_hom_conj {G : Type*} [Group G] (A : G →* Matrix d d ℂ) (σ τ : G)
    (t : ℂ) : (1 - t • A (τ * σ * τ⁻¹)).det = (1 - t • A σ).det := by
  have hmul : A τ * A τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hconj : 1 - t • A (τ * σ * τ⁻¹) = A τ * (1 - t • A σ) * A τ⁻¹ := by
    rw [map_mul, map_mul, mul_sub, mul_one, sub_mul, hmul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hmul,
    Matrix.det_one, one_mul]

end FiniteOrderMatrix

/-! ### Unramified local Artin Euler factor bridge -/

section LocalBridge

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [IsGalois k K]

private theorem norm_absNorm_cpow_neg_eq (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) :
    ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s.re) := by
  have hpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭))
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

private theorem norm_absNorm_cpow_neg_lt_one (𝔭 : HeightOneSpectrum (𝓞 k)) {s : ℂ}
    (hs : 0 < s.re) : ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_absNorm_cpow_neg_eq]
  have h1 : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_lt_zero.mpr hs)

omit [NumberField k] [NumberField K] [IsGalois k K] in
private theorem trace_hom_mem_classFunction {d : Type*} [Fintype d] [DecidableEq d]
    (A : (K ≃ₐ[k] K) →* Matrix d d ℂ) :
    (fun g ↦ (A g).trace) ∈ TauCeti.ClassFunction ℂ (K ≃ₐ[k] K) := by
  rw [TauCeti.ClassFunction.mem_iff]
  intro g τ
  rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, one_mul]

/-- At an unramified prime `𝔭`, the inertia-averaged `m`-th Frobenius trace equals `χ (σ ^ m)`
for any arithmetic Frobenius element `σ` at any prime `Q` above `𝔭`. -/
theorem artinFrobAvgPow_eq_apply_pow_of_notMem_ramifiedPrimes {χ : (K ≃ₐ[k] K) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (K ≃ₐ[k] K)) {𝔭 : HeightOneSpectrum (𝓞 k)}
    (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes k K) (Q : HeightOneSpectrum (𝓞 K))
    [Q.asIdeal.LiesOver 𝔭.asIdeal] {σ : K ≃ₐ[k] K} (hσ : IsArithFrobAt (𝓞 k) σ Q.asIdeal)
    (m : ℕ) :
    artinFrobAvgPow k K χ 𝔭 m = χ (σ ^ m) := by
  have hbot : Q.asIdeal.inertia (K ≃ₐ[k] K) = ⊥ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q.asIdeal).mp (by
      rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at h𝔭
      exact h𝔭 Q.asIdeal)
  have heq := artinFrobAvgPow_eq_of_isArithFrobAt k K hχ (𝔭 := 𝔭) Q hσ m
  let _ : Unique (Q.asIdeal.inertia (K ≃ₐ[k] K)) :=
    ⟨⟨1⟩, fun j ↦ Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ j.2))⟩
  dsimp only at heq
  rw [heq]
  simp only [Nat.card_unique, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique]
  change χ (σ ^ m * 1) = χ (σ ^ m)
  rw [mul_one]

/-- At an unramified prime `𝔭`, the local Artin logarithmic factor is the power series in
`N(𝔭)^(-s)` with coefficients `χ (σ^(m+1)) / (m + 1)`. -/
theorem artinLocalLog_eq_tsum_of_notMem_ramifiedPrimes {χ : (K ≃ₐ[k] K) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (K ≃ₐ[k] K)) {𝔭 : HeightOneSpectrum (𝓞 k)}
    (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes k K) (Q : HeightOneSpectrum (𝓞 K))
    [Q.asIdeal.LiesOver 𝔭.asIdeal] {σ : K ≃ₐ[k] K} (hσ : IsArithFrobAt (𝓞 k) σ Q.asIdeal)
    (s : ℂ) :
    artinLocalLog k K χ 𝔭 s =
      ∑' m : ℕ, χ (σ ^ (m + 1)) / ((m : ℂ) + 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
  rw [artinLocalLog_def]
  refine tsum_congr fun m ↦ ?_
  rw [artinFrobAvgPow_eq_apply_pow_of_notMem_ramifiedPrimes k K hχ h𝔭 Q hσ (m + 1)]

/-- At an unramified prime `𝔭` and `0 < s.re`, the local Artin Euler factor attached to a matrix
representation `A : Gal(K / k) →* M_d(ℂ)` equals `det (1 - N(𝔭)^(-s) • A σ)⁻¹`. -/
theorem artinLocalFactor_eq_inv_det_one_sub_smul {d : Type*} [Fintype d] [DecidableEq d]
    (A : (K ≃ₐ[k] K) →* Matrix d d ℂ) {𝔭 : HeightOneSpectrum (𝓞 k)}
    (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes k K) (Q : HeightOneSpectrum (𝓞 K))
    [Q.asIdeal.LiesOver 𝔭.asIdeal] {σ : K ≃ₐ[k] K} (hσ : IsArithFrobAt (𝓞 k) σ Q.asIdeal)
    {s : ℂ} (hs : 0 < s.re) :
    artinLocalFactor k K (fun g ↦ (A g).trace) 𝔭 s =
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) • A σ).det⁻¹ := by
  rw [artinLocalFactor_def, artinLocalLog_eq_tsum_of_notMem_ramifiedPrimes k K
    (trace_hom_mem_classFunction k K A) h𝔭 Q hσ s]
  let _ : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  have hord : (A σ) ^ Fintype.card (K ≃ₐ[k] K) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hterm : (fun m : ℕ ↦ (A (σ ^ (m + 1))).trace / ((m : ℂ) + 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)) =
      fun m : ℕ ↦ ((A σ) ^ (m + 1)).trace / ((m : ℂ) + 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
    ext m
    rw [map_pow]
  rw [hterm]
  exact exp_tsum_trace_pow_div_eq_inv_det_one_sub_smul Fintype.card_ne_zero hord
    (norm_absNorm_cpow_neg_lt_one k 𝔭 hs)

/-- For every prime `𝔭` and `0 < s.re`, the local Artin Euler factor of the trivial character
equals `(1 - N(𝔭)^(-s))⁻¹`. -/
theorem artinLocalFactor_one_eq_inv_one_sub (𝔭 : HeightOneSpectrum (𝓞 k)) {s : ℂ}
    (hs : 0 < s.re) :
    artinLocalFactor k K (fun _ ↦ 1) 𝔭 s =
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹ := by
  have hlt := norm_absNorm_cpow_neg_lt_one k 𝔭 hs
  have hne : 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [artinLocalFactor_def, artinLocalLog_def]
  have hsum : (∑' m : ℕ, artinFrobAvgPow k K (fun _ ↦ 1) 𝔭 (m + 1) / ((m : ℂ) + 1) *
      ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)) =
      -Complex.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) := by
    rw [← tsum_pow_succ_div_succ_eq_neg_log hlt]
    refine tsum_congr fun m ↦ ?_
    rw [artinFrobAvgPow_one, one_div, mul_comm, div_eq_mul_inv]
  rw [hsum, Complex.exp_neg, Complex.exp_log hne]

end LocalBridge

/-! ### Unramified Artin logarithmic series and partial `L`-series -/

section PartialArtinSeries

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [IsGalois k K]

/-- The unramified logarithmic Artin series relative to a finite excluded prime set `S`,
defined as `∑' 𝔭 ∉ S, artinLocalLog k K χ 𝔭 s`. -/
noncomputable def unramifiedArtinLog (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) : ℂ :=
  ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S}, artinLocalLog k K χ 𝔭.1 s

/-- Unfolding equation for `unramifiedArtinLog`. -/
theorem unramifiedArtinLog_def (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) :
    unramifiedArtinLog k K S χ s =
      ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S}, artinLocalLog k K χ 𝔭.1 s := by
  rfl

/-- The unramified partial Artin `L`-series relative to a finite excluded prime set `S`,
defined as `exp (unramifiedArtinLog k K S χ s)`. -/
noncomputable def unramifiedArtinL (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (unramifiedArtinLog k K S χ s)

/-- Unfolding equation for `unramifiedArtinL`. -/
theorem unramifiedArtinL_def (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) :
    unramifiedArtinL k K S χ s = Complex.exp (unramifiedArtinLog k K S χ s) := by
  rfl

private theorem one_le_norm_natCast_add_one (m : ℕ) : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
  rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos m

omit [IsGalois k K] in
private theorem exists_norm_bound (χ : (K ≃ₐ[k] K) → ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g, ‖χ g‖ ≤ M := by
  let _ : Fintype (K ≃ₐ[k] K) := Fintype.ofFinite _
  let M : ℝ := (Finset.univ : Finset (K ≃ₐ[k] K)).sup' Finset.univ_nonempty fun g ↦ ‖χ g‖
  have hM : ∀ g, ‖χ g‖ ≤ M := fun g ↦ Finset.le_sup' (fun g ↦ ‖χ g‖) (Finset.mem_univ g)
  exact ⟨M, (norm_nonneg _).trans (hM 1), hM⟩

private theorem norm_artinLocalLog_le_of_re_ge {χ : (K ≃ₐ[k] K) → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ g, ‖χ g‖ ≤ M) (𝔭 : HeightOneSpectrum (𝓞 k)) {σ : ℝ} (hσ : 1 ≤ σ) {s : ℂ}
    (hs : σ ≤ s.re) :
    ‖artinLocalLog k K χ 𝔭 s‖ ≤ 2 * M * (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le zero_lt_one (hσ.trans hs)
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hNpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by linarith
  set r : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hNpos (-σ)
  have hr_le : r ≤ 1 / 2 := by
    have h1 : r ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hσ)
    have h2 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ (by norm_num) hN2
    have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    exact h1.trans (h2.trans_eq h3)
  have hr_lt : r < 1 := by linarith
  have hbase : ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ≤ r := by
    rw [norm_absNorm_cpow_neg_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
  have hterm (m : ℕ) : ‖artinFrobAvgPow k K χ 𝔭 (m + 1) / ((m : ℂ) + 1) *
      ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)‖ ≤ (M * r) * r ^ m := by
    rw [norm_mul, norm_div, norm_pow]
    have h1 : ‖artinFrobAvgPow k K χ 𝔭 (m + 1)‖ / ‖(m : ℂ) + 1‖ ≤ M :=
      (div_le_self (norm_nonneg _) (one_le_norm_natCast_add_one m)).trans
        (norm_artinFrobAvgPow_le k K hM 𝔭 (m + 1))
    have h2 : ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ^ (m + 1) ≤ r ^ (m + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hbase (m + 1)
    calc ‖artinFrobAvgPow k K χ 𝔭 (m + 1)‖ / ‖(m : ℂ) + 1‖ *
          ‖(Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)‖ ^ (m + 1)
        ≤ M * r ^ (m + 1) :=
          mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) hM0
      _ = (M * r) * r ^ m := by rw [pow_succ']; ring
  have hsum := summable_artinLocalLog_term k K χ 𝔭 hs0
  have hgeom : Summable fun m : ℕ ↦ (M * r) * r ^ m :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (M * r)
  rw [artinLocalLog_def]
  calc ‖∑' m : ℕ, artinFrobAvgPow k K χ 𝔭 (m + 1) / ((m : ℂ) + 1) *
        ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)‖
      ≤ ∑' m : ℕ, (M * r) * r ^ m :=
        (norm_tsum_le_tsum_norm hsum.norm).trans (Summable.tsum_le_tsum hterm hsum.norm hgeom)
    _ = (M * r) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
    _ ≤ (M * r) * 2 := by
        gcongr
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
          (by linarith : 1 / 2 ≤ 1 - r)
    _ = 2 * M * r := by ring

private theorem summable_absNorm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 k) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-σ) := by
  have h1 : Summable (TauCeti.idealTerm k (1 : TauCeti.IdealArithmeticFunction k) (σ : ℂ)) :=
    TauCeti.summable_idealTerm_one_iff.mpr (by simpa using hσ)
  have hinj : Function.Injective fun 𝔭 : HeightOneSpectrum (𝓞 k) ↦
      (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 k))⁰) :=
    fun 𝔭 𝔮 h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  refine (h1.comp_injective hinj).norm.congr fun 𝔭 ↦ ?_
  rw [Function.comp_apply, TauCeti.norm_idealTerm, Real.rpow_neg (Nat.cast_nonneg _),
    Complex.ofReal_re, inv_eq_one_div]
  simp

/-- For every function `χ : Gal(K / k) → ℂ` and every `s : ℂ` with `1 < s.re`, the local
logarithmic Artin factors are summable over all primes `𝔭` of `k`. -/
theorem summable_artinLocalLog_of_one_lt_re (χ : (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun 𝔭 : HeightOneSpectrum (𝓞 k) ↦ artinLocalLog k K χ 𝔭 s := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound k K χ
  exact ((summable_absNorm_rpow_neg k hs).mul_left (2 * M)).of_norm_bounded fun 𝔭 ↦
    norm_artinLocalLog_le_of_re_ge k K hM0 hM 𝔭 hs.le le_rfl

/-- Subtype restriction of `summable_artinLocalLog_of_one_lt_re` to primes outside `S`. -/
theorem summable_artinLocalLog_compl_of_one_lt_re (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S} ↦
      artinLocalLog k K χ 𝔭.1 s :=
  (summable_artinLocalLog_of_one_lt_re k K χ hs).comp_injective Subtype.val_injective

/-- The unramified partial Artin `L`-series never vanishes. -/
theorem unramifiedArtinL_ne_zero (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) : unramifiedArtinL k K S χ s ≠ 0 := by
  rw [unramifiedArtinL_def]
  exact Complex.exp_ne_zero _

/-- The unramified logarithmic Artin series of the zero function vanishes identically. -/
@[simp] theorem unramifiedArtinLog_zero (S : Finset (HeightOneSpectrum (𝓞 k))) (s : ℂ) :
    unramifiedArtinLog k K S 0 s = 0 := by
  rw [unramifiedArtinLog_def]
  simp

/-- The unramified partial Artin `L`-series of the zero function is identically `1`. -/
@[simp] theorem unramifiedArtinL_zero (S : Finset (HeightOneSpectrum (𝓞 k))) (s : ℂ) :
    unramifiedArtinL k K S 0 s = 1 := by
  rw [unramifiedArtinL_def]
  simp

/-- Additivity of `unramifiedArtinLog` in `χ` on the half-plane `1 < s.re`. -/
theorem unramifiedArtinLog_add (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ₁ χ₂ : (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    unramifiedArtinLog k K S (χ₁ + χ₂) s =
      unramifiedArtinLog k K S χ₁ s + unramifiedArtinLog k K S χ₂ s := by
  rw [unramifiedArtinLog_def, unramifiedArtinLog_def, unramifiedArtinLog_def,
    ← (summable_artinLocalLog_compl_of_one_lt_re k K S χ₁ hs).tsum_add
      (summable_artinLocalLog_compl_of_one_lt_re k K S χ₂ hs)]
  exact tsum_congr fun 𝔭 ↦ artinLocalLog_add k K χ₁ χ₂ 𝔭.1 (zero_lt_one.trans hs)

/-- Scalar linearity of `unramifiedArtinLog` in `χ`. -/
theorem unramifiedArtinLog_smul (S : Finset (HeightOneSpectrum (𝓞 k))) (a : ℂ)
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) :
    unramifiedArtinLog k K S (a • χ) s = a * unramifiedArtinLog k K S χ s := by
  simp only [unramifiedArtinLog_def, artinLocalLog_smul, tsum_mul_left]

/-- Multiplicativity of `unramifiedArtinL` in `χ` on the half-plane `1 < s.re`. -/
theorem unramifiedArtinL_add (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ₁ χ₂ : (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    unramifiedArtinL k K S (χ₁ + χ₂) s =
      unramifiedArtinL k K S χ₁ s * unramifiedArtinL k K S χ₂ s := by
  rw [unramifiedArtinL_def, unramifiedArtinL_def, unramifiedArtinL_def,
    unramifiedArtinLog_add k K S χ₁ χ₂ hs, Complex.exp_add]

/-- Natural-number scalar multiples of `χ` correspond to powers of `unramifiedArtinL`. -/
theorem unramifiedArtinL_nsmul (S : Finset (HeightOneSpectrum (𝓞 k))) (r : ℕ)
    (χ : (K ≃ₐ[k] K) → ℂ) (s : ℂ) :
    unramifiedArtinL k K S ((r : ℂ) • χ) s = (unramifiedArtinL k K S χ s) ^ r := by
  rw [unramifiedArtinL_def, unramifiedArtinL_def, unramifiedArtinLog_smul, Complex.exp_nat_mul]

/-- Finite linear combinations of characters with natural-number multiplicities factor as finite
products of powers of `unramifiedArtinL` on `1 < s.re`. -/
theorem unramifiedArtinL_sum_nsmul {ι : Type*} (S : Finset (HeightOneSpectrum (𝓞 k)))
    (t : Finset ι) (r : ι → ℕ) (χ : ι → (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    unramifiedArtinL k K S (∑ i ∈ t, (r i : ℂ) • χ i) s =
      ∏ i ∈ t, (unramifiedArtinL k K S (χ i) s) ^ (r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, unramifiedArtinL_add k K S _ _ hs,
      unramifiedArtinL_nsmul, ih]

/-- Enlarging the excluded prime set from `S` to `T ⊇ S` splits off the finite product of local
Artin Euler factors over `T \ S` on `1 < s.re`. -/
theorem unramifiedArtinL_subset_mul_prod [DecidableEq (HeightOneSpectrum (𝓞 k))]
    {S T : Finset (HeightOneSpectrum (𝓞 k))} (hST : S ⊆ T) (χ : (K ≃ₐ[k] K) → ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    unramifiedArtinL k K S χ s =
      unramifiedArtinL k K T χ s * ∏ 𝔭 ∈ T \ S, artinLocalFactor k K χ 𝔭 s := by
  have hsum := summable_artinLocalLog_of_one_lt_re k K χ hs
  have hS := hsum.sum_add_tsum_subtype_compl S
  have hT := hsum.sum_add_tsum_subtype_compl T
  have hsdiff : ∑ 𝔭 ∈ T, artinLocalLog k K χ 𝔭 s =
      (∑ 𝔭 ∈ T \ S, artinLocalLog k K χ 𝔭 s) + ∑ 𝔭 ∈ S, artinLocalLog k K χ 𝔭 s :=
    (Finset.sum_sdiff hST).symm
  have hlog : unramifiedArtinLog k K S χ s =
      unramifiedArtinLog k K T χ s + ∑ 𝔭 ∈ T \ S, artinLocalLog k K χ 𝔭 s := by
    have heq : (∑ 𝔭 ∈ S, artinLocalLog k K χ 𝔭 s) + unramifiedArtinLog k K S χ s =
        (∑ 𝔭 ∈ S, artinLocalLog k K χ 𝔭 s) +
          (unramifiedArtinLog k K T χ s + ∑ 𝔭 ∈ T \ S, artinLocalLog k K χ 𝔭 s) := by
      calc (∑ 𝔭 ∈ S, artinLocalLog k K χ 𝔭 s) + unramifiedArtinLog k K S χ s
          = ∑' 𝔭 : HeightOneSpectrum (𝓞 k), artinLocalLog k K χ 𝔭 s := by
              rw [unramifiedArtinLog_def]; exact hS
        _ = (∑ 𝔭 ∈ T, artinLocalLog k K χ 𝔭 s) + unramifiedArtinLog k K T χ s := by
              rw [unramifiedArtinLog_def]; exact hT.symm
        _ = (∑ 𝔭 ∈ S, artinLocalLog k K χ 𝔭 s) +
              (unramifiedArtinLog k K T χ s + ∑ 𝔭 ∈ T \ S, artinLocalLog k K χ 𝔭 s) := by
            rw [hsdiff]; ring
    exact add_left_cancel heq
  rw [unramifiedArtinL_def, hlog, Complex.exp_add, Complex.exp_sum, ← unramifiedArtinL_def]
  simp only [← artinLocalFactor_def]

/-- For every virtual character `χ` and `1 < s.re`, the global Artin `L`-function factors as the
unramified partial Artin `L`-series outside `S` times the finite product of local Euler factors
over `S`. -/
theorem artinLFunction_eq_unramifiedArtinL_mul_prod (S : Finset (HeightOneSpectrum (𝓞 k)))
    {χ : (K ≃ₐ[k] K) → ℂ} (hχ : χ ∈ TauCeti.virtualCharacters ℂ (K ≃ₐ[k] K)) {s : ℂ}
    (hs : 1 < s.re) :
    artinLFunction k K χ s =
      unramifiedArtinL k K S χ s * ∏ 𝔭 ∈ S, artinLocalFactor k K χ 𝔭 s := by
  obtain ⟨hsum, hexp⟩ := artinLFunction_eq_exp_tsum_artinLocalLog k K hχ hs
  rw [hexp, ← hsum.sum_add_tsum_subtype_compl S, add_comm, Complex.exp_add, Complex.exp_sum]
  simp only [← unramifiedArtinLog_def, ← unramifiedArtinL_def, ← artinLocalFactor_def]

/-- For `1 < s.re`, the Dedekind zeta function of `k` factors as the unramified partial Artin
`L`-series of the trivial character times the finite product of Euler factors `(1 - N(𝔭)^(-s))⁻¹`
over `S`. -/
theorem dedekindZetaC_eq_unramifiedArtinL_one_mul_prod (S : Finset (HeightOneSpectrum (𝓞 k)))
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC k s =
      unramifiedArtinL k K S (fun _ ↦ 1) s *
        ∏ 𝔭 ∈ S, (1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s))⁻¹ := by
  rw [← artinLFunction_one k K s,
    artinLFunction_eq_unramifiedArtinL_mul_prod k K S (χ := fun _ ↦ 1)
      TauCeti.one_mem_virtualCharacters hs]
  congr 1
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  exact artinLocalFactor_one_eq_inv_one_sub k K 𝔭 (zero_lt_one.trans hs)

/-- Infinite Euler product representation of `unramifiedArtinL` on the half-plane `1 < s.re`. -/
theorem hasProd_artinLocalFactor_unramifiedArtinL (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S} ↦
      artinLocalFactor k K χ 𝔭.1 s) (unramifiedArtinL k K S χ s) := by
  have hsum := summable_artinLocalLog_compl_of_one_lt_re k K S χ hs
  simpa only [Function.comp_def, ← artinLocalFactor_def, ← unramifiedArtinLog_def,
    ← unramifiedArtinL_def] using hsum.hasSum.cexp

private theorem differentiableOn_artinLocalLog (χ : (K ≃ₐ[k] K) → ℂ)
    (𝔭 : HeightOneSpectrum (𝓞 k)) :
    DifferentiableOn ℂ (artinLocalLog k K χ 𝔭) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound k K χ
  set ε : ℝ := s.re / 2
  have hε_pos : 0 < ε := half_pos hs'
  set U : Set ℂ := {z : ℂ | ε < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := half_lt_self hs'
  have hN1 : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  have hNpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := zero_lt_one.trans hN1
  set r : ℝ := (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-ε)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hNpos (-ε)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (neg_lt_zero.mpr hε_pos)
  have hdiff_U : DifferentiableOn ℂ (artinLocalLog k K χ 𝔭) U := by
    have hfun : artinLocalLog k K χ 𝔭 = fun z ↦ ∑' m : ℕ,
        artinFrobAvgPow k K χ 𝔭 (m + 1) / ((m : ℂ) + 1) *
          ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-z)) ^ (m + 1) := by
      ext z
      exact artinLocalLog_def k K χ 𝔭 z
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun m : ℕ ↦ (M * r) * r ^ m)
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (M * r)) ?_ hU_open ?_
    · intro m
      have hcpow : Differentiable ℂ fun z : ℂ ↦ (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-z) :=
        (differentiable_const _).cpow differentiable_neg (fun _ ↦ Or.inl (by simpa using hNpos))
      exact ((differentiable_const _).mul (hcpow.pow (m + 1))).differentiableOn
    · intro m z hz
      have hz' : ε < z.re := hz
      rw [norm_mul, norm_div, norm_pow, norm_absNorm_cpow_neg_eq]
      have h1 : ‖artinFrobAvgPow k K χ 𝔭 (m + 1)‖ / ‖(m : ℂ) + 1‖ ≤ M :=
        (div_le_self (norm_nonneg _) (one_le_norm_natCast_add_one m)).trans
          (norm_artinFrobAvgPow_le k K hM 𝔭 (m + 1))
      have hbase : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-z.re) ≤ r :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (neg_le_neg (le_of_lt hz'))
      have h2 : ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-z.re)) ^ (m + 1) ≤ r ^ (m + 1) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hbase (m + 1)
      calc ‖artinFrobAvgPow k K χ 𝔭 (m + 1)‖ / ‖(m : ℂ) + 1‖ *
            ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-z.re)) ^ (m + 1)
          ≤ M * r ^ (m + 1) := mul_le_mul h1 h2 (pow_nonneg (Real.rpow_nonneg hNpos.le _) _) hM0
        _ = (M * r) * r ^ m := by rw [pow_succ']; ring
  exact (hdiff_U.differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt

/-- The unramified logarithmic Artin series is analytic on the open half-plane `{s | 1 < s.re}`. -/
theorem analyticOnNhd_unramifiedArtinLog (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) :
    AnalyticOnNhd ℂ (unramifiedArtinLog k K S χ) {s : ℂ | 1 < s.re} := by
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  have hs' : 1 < s.re := hs
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound k K χ
  set σ : ℝ := (1 + s.re) / 2
  have hσ1 : 1 < σ := by dsimp [σ]; linarith
  have hσs : σ < s.re := by dsimp [σ]; linarith
  set U : Set ℂ := {z : ℂ | σ < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff_U : DifferentiableOn ℂ (unramifiedArtinLog k K S χ) U := by
    have hfun : unramifiedArtinLog k K S χ = fun z ↦
        ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S}, artinLocalLog k K χ 𝔭.1 z := by
      ext z
      exact unramifiedArtinLog_def k K S χ z
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 k) // 𝔭 ∉ S} ↦
        2 * M * (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-σ))
      (((summable_absNorm_rpow_neg k hσ1).mul_left (2 * M)).comp_injective Subtype.val_injective)
      ?_ hU_open ?_
    · intro 𝔭
      exact (differentiableOn_artinLocalLog k K χ 𝔭.1).mono fun z hz ↦
        lt_trans (zero_lt_one.trans hσ1) hz
    · intro 𝔭 z hz
      have hz' : σ < z.re := hz
      exact norm_artinLocalLog_le_of_re_ge k K hM0 hM 𝔭.1 hσ1.le (le_of_lt hz')
  exact (hdiff_U.differentiableAt (hU_open.mem_nhds hσs)).differentiableWithinAt

/-- The unramified partial Artin `L`-series is analytic on the open half-plane
`{s | 1 < s.re}`. -/
theorem analyticOnNhd_unramifiedArtinL (S : Finset (HeightOneSpectrum (𝓞 k)))
    (χ : (K ≃ₐ[k] K) → ℂ) :
    AnalyticOnNhd ℂ (unramifiedArtinL k K S χ) {s : ℂ | 1 < s.re} := by
  have hfun : unramifiedArtinL k K S χ = fun s ↦ Complex.exp (unramifiedArtinLog k K S χ s) := by
    ext s
    exact unramifiedArtinL_def k K S χ s
  rw [hfun]
  exact fun s hs ↦ (analyticOnNhd_unramifiedArtinLog k K S χ s hs).cexp

end PartialArtinSeries

end NumberField
