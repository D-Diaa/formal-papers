/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.Basic
public import Mathlib.RingTheory.Length

/-!
# Ideal Reductions, Binomial Hilbert Coefficients, and the L-Construction

This module formalizes Northcott–Rees ideal reductions and reduction numbers on modules,
alternating binomial Hilbert polynomial evaluations and Hilbert coefficients of decreasing
`I`-filtrations, Puthenpurakal's `L`-construction with its First and Second Fundamental Exact
Sequences, and concrete separation witnesses over `ZMod 8`, `ZMod 4`, and `ℤ`.

## Main declarations

* `Ideal.IsReductionOn`, `Ideal.isReductionOn_self`, `Ideal.IsReductionOn.smul_pow_eq_of_ge`,
  `Ideal.IsReductionOn.trans`, `Ideal.reductionNumberOn`,
  `Ideal.reductionNumberOn_eq_zero_of_forall_ne`, `Ideal.IsReductionOn.reductionNumberOn_spec`,
  `Ideal.IsReductionOn.reductionNumberOn_le_iff`, `Ideal.IsReductionOn.le_reductionNumberOn_iff`,
  `Ideal.reductionNumberOn_self`: Northcott–Rees ideal reductions on modules, transitivity,
  persistence, and reduction number threshold characterizations.
* `Ideal.Filtration.hilbertBinomEval`, `Ideal.Filtration.hilbertBinomEval_succ_apply`,
  `Ideal.Filtration.hilbertBinomEval_succ_sub`,
  `Ideal.Filtration.eq_of_hilbertBinomEval_eq_of_ge`, `Ideal.Filtration.HasHilbertCoeffs`,
  `Ideal.Filtration.HasHilbertCoeffs.eq_of_le`,
  `Ideal.Filtration.hasHilbertCoeffs_zero_of_eventually_eq_bot`,
  `Ideal.Filtration.hilbertCoeff`, `Ideal.Filtration.HasHilbertCoeffs.hilbertCoeff_eq`:
  binomial Hilbert polynomials, uniqueness of Hilbert coefficients, and Artinian multiplicity.
* `Ideal.Filtration.LComponent`, `Ideal.Filtration.lProj`, `Ideal.Filtration.gradedToLComponent`,
  `Ideal.Filtration.exact_gradedToLComponent_lProj`, `Ideal.Filtration.bKernelStepSubmodule`,
  `Ideal.Filtration.BKernelPiece`, `Ideal.Filtration.bKernelProj`,
  `Ideal.Filtration.bKernelToQuotient`, `Ideal.Filtration.lSmulMap`,
  `Ideal.Filtration.lQuotientElemProj`, `Ideal.Filtration.exact_bKernelToQuotient_lSmulMap`,
  `Ideal.Filtration.exact_lSmulMap_lQuotientElemProj`,
  `Ideal.Filtration.subsingleton_bKernelPiece_of_colon_le`,
  `Ideal.Filtration.lSmulMap_injective_of_colon_le`: Puthenpurakal's `L`-construction, First and
  Second Fundamental Exact Sequences, length identities, and colon vanishing.
* `Ideal.span_four_zmod_eight_ne_bot`, `Ideal.span_two_zmod_eight_ne_top`,
  `Ideal.span_four_lt_span_two_zmod_eight`, `Ideal.isReductionOn_span_four_span_two_zmod_eight`,
  `Ideal.reductionNumberOn_span_four_span_two_zmod_eight`, `Ideal.not_isReductionOn_bot_top_int`,
  `Ideal.Filtration.length_zmod_four`,
  `Ideal.Filtration.hasHilbertCoeffs_adicFiltration_span_two_zmod_four`,
  `Ideal.Filtration.hilbertCoeff_adicFiltration_span_two_zmod_four`,
  `Ideal.Filtration.not_hasHilbertCoeffs_adicFiltration_span_two_zmod_four_zero`,
  `Ideal.Filtration.not_hasHilbertCoeffs_adicFiltration_bot_int`,
  `Ideal.Filtration.hilbertCoeff_adicFiltration_bot_int`: separation and fallback witnesses.
-/

public section

open Finset

/-! ### Ideal reductions and reduction numbers on modules -/

section IdealReductions

namespace Ideal

variable {R : Type*} [CommRing R]

/-- An ideal `J` is a reduction of `I` on an `R`-module `M` if `J ≤ I` and
`J • (I ^ n • ⊤) = I ^ (n + 1) • ⊤` for some `n : ℕ`. -/
def IsReductionOn (J I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  J ≤ I ∧ ∃ n : ℕ, J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤

/-- Definitional unfolding of `Ideal.IsReductionOn`. -/
lemma isReductionOn_def (J I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    J.IsReductionOn I M =
      (J ≤ I ∧ ∃ n : ℕ, J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤) := (rfl)

/-- Unfolding characterization of `Ideal.IsReductionOn`. -/
@[grind =]
lemma isReductionOn_iff (J I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    J.IsReductionOn I M ↔
      J ≤ I ∧ ∃ n : ℕ, J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤ := Iff.rfl

/-- If `J` is a reduction of `I` on `M`, then `J ≤ I`. -/
lemma IsReductionOn.le {J I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (h : J.IsReductionOn I M) : J ≤ I := h.1

/-- If `J` is a reduction of `I` on `M`, then `J • (I ^ n • ⊤) = I ^ (n + 1) • ⊤` for some `n`. -/
lemma IsReductionOn.exists_smul_pow_eq {J I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (h : J.IsReductionOn I M) :
    ∃ n : ℕ, J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤ := h.2

/-- On `R` as a module over itself, `J.IsReductionOn I R` holds iff `J ≤ I` and
`J * I ^ n = I ^ (n + 1)` for some `n : ℕ`. -/
theorem isReductionOn_ring_iff (J I : Ideal R) :
    J.IsReductionOn I R ↔ J ≤ I ∧ ∃ n : ℕ, J * I ^ n = I ^ (n + 1) := by
  simp only [isReductionOn_iff, smul_eq_mul, Ideal.mul_top]

/-- Every ideal `I` is a reduction of itself on any `R`-module `M`. -/
theorem isReductionOn_self (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    I.IsReductionOn I M :=
  ⟨le_rfl, 0, by simp [pow_one]⟩

/-- Persistence of reduction stabilization: if `J • (I ^ n₀ • ⊤) = I ^ (n₀ + 1) • ⊤`, then
`J • (I ^ n • ⊤) = I ^ (n + 1) • ⊤` for all `n ≥ n₀`. -/
theorem IsReductionOn.smul_pow_eq_of_ge {J I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    {n₀ : ℕ} (hn₀ : J • (I ^ n₀ • ⊤ : Submodule R M) = I ^ (n₀ + 1) • ⊤) {n : ℕ} (hn : n ≥ n₀) :
    J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm n₀ k, pow_add, mul_smul, smul_comm J (I ^ k), hn₀, ← mul_smul, ← pow_add,
    add_assoc]

/-- Iterated reduction identity: if `J • (I ^ n₀ • ⊤) = I ^ (n₀ + 1) • ⊤`, then
`J ^ m • (I ^ n₀ • ⊤) = I ^ (n₀ + m) • ⊤` for every `m : ℕ`. -/
theorem IsReductionOn.pow_smul_pow_eq {J I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    {n₀ : ℕ} (hn₀ : J • (I ^ n₀ • ⊤ : Submodule R M) = I ^ (n₀ + 1) • ⊤) (m : ℕ) :
    J ^ m • (I ^ n₀ • ⊤ : Submodule R M) = I ^ (n₀ + m) • ⊤ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, IsReductionOn.smul_pow_eq_of_ge hn₀ (Nat.le_add_right n₀ m),
      add_assoc]

/-- Any intermediate ideal `J ≤ K ≤ I` above a reduction `J` of `I` on `M` is also a reduction of
`I` on `M`. -/
theorem IsReductionOn.of_le_of_le {J K I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hJ : J.IsReductionOn I M) (hJK : J ≤ K) (hKI : K ≤ I) : K.IsReductionOn I M := by
  obtain ⟨n, hn⟩ := hJ.exists_smul_pow_eq
  refine ⟨hKI, n, le_antisymm ?_ ?_⟩
  · calc
      K • (I ^ n • ⊤ : Submodule R M) ≤ I • (I ^ n • ⊤) := Submodule.smul_mono_left hKI
      _ = I ^ (n + 1) • ⊤ := by rw [← mul_smul, ← pow_succ']
  · rw [← hn]
    exact Submodule.smul_mono_left hJK

private lemma pow_add_one_smul_le_of_smul_pow_eq {K J I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hJI_le : J ≤ I) {a b : ℕ}
    (ha : K • (J ^ a • ⊤ : Submodule R M) = J ^ (a + 1) • ⊤)
    (hb : J • (I ^ b • ⊤ : Submodule R M) = I ^ (b + 1) • ⊤) :
    I ^ (a + b + 1) • (⊤ : Submodule R M) ≤ K • (I ^ (a + b) • ⊤) := calc
  I ^ (a + b + 1) • (⊤ : Submodule R M)
    = J ^ (a + 1) • (I ^ b • ⊤) := by
      rw [show a + b + 1 = b + (a + 1) by omega, ← IsReductionOn.pow_smul_pow_eq hb (a + 1)]
  _ = I ^ b • (J ^ (a + 1) • ⊤) := smul_comm (J ^ (a + 1)) (I ^ b) ⊤
  _ = I ^ b • (K • (J ^ a • ⊤)) := by rw [ha]
  _ = K • (I ^ b • (J ^ a • ⊤)) := smul_comm (I ^ b) K (J ^ a • ⊤)
  _ ≤ K • (I ^ b • (I ^ a • ⊤)) :=
    smul_mono_right K
      (smul_mono_right (I ^ b) (Submodule.smul_mono_left (Ideal.pow_right_mono hJI_le a)))
  _ = K • (I ^ (a + b) • ⊤) := by rw [smul_smul (I ^ b) (I ^ a), ← pow_add, add_comm b a]

/-- Transitivity of Northcott–Rees reductions on an `R`-module `M`. -/
theorem IsReductionOn.trans {K J I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hKJ : K.IsReductionOn J M) (hJI : J.IsReductionOn I M) : K.IsReductionOn I M := by
  obtain ⟨a, ha⟩ := hKJ.exists_smul_pow_eq
  obtain ⟨b, hb⟩ := hJI.exists_smul_pow_eq
  have hKI : K ≤ I := hKJ.le.trans hJI.le
  refine ⟨hKI, a + b, le_antisymm ?_ (pow_add_one_smul_le_of_smul_pow_eq hJI.le ha hb)⟩
  calc
    K • (I ^ (a + b) • ⊤ : Submodule R M) ≤ I • (I ^ (a + b) • ⊤) :=
      Submodule.smul_mono_left hKI
    _ = I ^ (a + b + 1) • ⊤ := by rw [← mul_smul, ← pow_succ']

private lemma smul_pow_top_eq_iff_of_linearEquiv {J I : Ideal R}
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤ ↔
      J • (I ^ n • ⊤ : Submodule R N) = I ^ (n + 1) • ⊤ := by
  have htop : (⊤ : Submodule R M).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  rw [← (Submodule.map_injective_of_injective e.injective).eq_iff]
  simp only [Submodule.map_smul'', htop]

/-- `Ideal.IsReductionOn` is invariant under `R`-linear equivalences of modules. -/
theorem IsReductionOn.congr {J I : Ideal R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    J.IsReductionOn I M ↔ J.IsReductionOn I N := by
  simp only [isReductionOn_iff, smul_pow_top_eq_iff_of_linearEquiv e]

/-- The reduction number of `I` with respect to `J` on `M`, defined as
`sInf {n : ℕ | J • (I ^ n • ⊤) = I ^ (n + 1) • ⊤}` (which defaults to `0` when the set is empty;
use `IsReductionOn.reductionNumberOn_spec` when `J.IsReductionOn I M` and
`reductionNumberOn_eq_zero_of_forall_ne` otherwise). -/
noncomputable def reductionNumberOn (J I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    ℕ :=
  sInf {n : ℕ | J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤}

/-- Definitional unfolding of `Ideal.reductionNumberOn`. -/
lemma reductionNumberOn_def (J I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    J.reductionNumberOn I M =
      sInf {n : ℕ | J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤} := (rfl)

/-- Fallback characterization of `Ideal.reductionNumberOn`: when `J • (I ^ n • ⊤) ≠ I ^ (n + 1) • ⊤`
for every `n : ℕ`, the defining set is empty and `J.reductionNumberOn I M = 0`. -/
theorem reductionNumberOn_eq_zero_of_forall_ne {J I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (h : ∀ n : ℕ, J • (I ^ n • ⊤ : Submodule R M) ≠ I ^ (n + 1) • ⊤) :
    J.reductionNumberOn I M = 0 := by
  have hemp : {n : ℕ | J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr h
  rw [reductionNumberOn_def, hemp, Nat.sInf_empty]

/-- When `J ≤ I` and `¬ J.IsReductionOn I M`, `J.reductionNumberOn I M` takes the fallback value
`0`. -/
theorem reductionNumberOn_eq_zero_of_le_of_not_isReductionOn {J I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hle : J ≤ I) (hnot : ¬ J.IsReductionOn I M) :
    J.reductionNumberOn I M = 0 :=
  reductionNumberOn_eq_zero_of_forall_ne fun n hn ↦ hnot ⟨hle, n, hn⟩

/-- `Ideal.reductionNumberOn` is invariant under `R`-linear equivalences of modules. -/
theorem reductionNumberOn_congr (J I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    J.reductionNumberOn I M = J.reductionNumberOn I N := by
  simp only [reductionNumberOn_def, smul_pow_top_eq_iff_of_linearEquiv e]

/-- When `J` is a reduction of `I` on `M`, `r = J.reductionNumberOn I M` satisfies
`J • (I ^ r • ⊤) = I ^ (r + 1) • ⊤`. -/
theorem IsReductionOn.reductionNumberOn_spec {J I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (h : J.IsReductionOn I M) :
    J • (I ^ (J.reductionNumberOn I M) • ⊤ : Submodule R M) =
      I ^ (J.reductionNumberOn I M + 1) • ⊤ :=
  Nat.sInf_mem (s := {n : ℕ | J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤})
    h.exists_smul_pow_eq

/-- When `J` is a reduction of `I` on `M`, `J.reductionNumberOn I M ≤ n` holds iff
`J • (I ^ n • ⊤) = I ^ (n + 1) • ⊤`. -/
theorem IsReductionOn.reductionNumberOn_le_iff {J I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (h : J.IsReductionOn I M) (n : ℕ) :
    J.reductionNumberOn I M ≤ n ↔
      J • (I ^ n • ⊤ : Submodule R M) = I ^ (n + 1) • ⊤ :=
  ⟨fun hle ↦ IsReductionOn.smul_pow_eq_of_ge h.reductionNumberOn_spec hle,
    fun hn ↦ Nat.sInf_le hn⟩

/-- When `J` is a reduction of `I` on `M`, `n ≤ J.reductionNumberOn I M` holds iff
`J • (I ^ k • ⊤) ≠ I ^ (k + 1) • ⊤` for every `k < n`. -/
theorem IsReductionOn.le_reductionNumberOn_iff {J I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (h : J.IsReductionOn I M) (n : ℕ) :
    n ≤ J.reductionNumberOn I M ↔
      ∀ k < n, J • (I ^ k • ⊤ : Submodule R M) ≠ I ^ (k + 1) • ⊤ := by
  refine ⟨fun hle k hk hkeq ↦ ?_, fun hlt ↦ ?_⟩
  · have hle' := (h.reductionNumberOn_le_iff k).mpr hkeq
    omega
  · by_contra! hgt
    exact hlt (J.reductionNumberOn I M) hgt h.reductionNumberOn_spec

/-- Every ideal `I` has reduction number `0` with respect to itself on any `R`-module `M`. -/
@[simp]
theorem reductionNumberOn_self (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    I.reductionNumberOn I M = 0 :=
  Nat.le_zero.mp (((I.isReductionOn_self M).reductionNumberOn_le_iff 0).mpr (by simp [pow_one]))

/-- Subadditivity of reduction numbers along transitivity `K.IsReductionOn J M` and
`J.IsReductionOn I M`. -/
theorem IsReductionOn.reductionNumberOn_trans_le {K J I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hKJ : K.IsReductionOn J M) (hJI : J.IsReductionOn I M) :
    K.reductionNumberOn I M ≤ K.reductionNumberOn J M + J.reductionNumberOn I M := by
  set a := K.reductionNumberOn J M
  set b := J.reductionNumberOn I M
  rw [(hKJ.trans hJI).reductionNumberOn_le_iff]
  refine le_antisymm ?_
    (pow_add_one_smul_le_of_smul_pow_eq hJI.le hKJ.reductionNumberOn_spec
      hJI.reductionNumberOn_spec)
  calc
    K • (I ^ (a + b) • ⊤ : Submodule R M) ≤ I • (I ^ (a + b) • ⊤) :=
      Submodule.smul_mono_left (hKJ.le.trans hJI.le)
    _ = I ^ (a + b + 1) • ⊤ := by rw [← mul_smul, ← pow_succ']

end Ideal

end IdealReductions

/-! ### Binomial Hilbert polynomials and Hilbert coefficients -/

section BinomialHilbertPolynomials

namespace Ideal.Filtration

/-- Evaluation at `n : ℕ` of the degree-`d` binomial Hilbert polynomial
`∑ i ∈ range (d + 1), (-1) ^ i * e i * Nat.choose (n + d - i) (d - i)`. -/
def hilbertBinomEval (d : ℕ) (e : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range (d + 1), (-1 : ℤ) ^ i * e i * (Nat.choose (n + d - i) (d - i) : ℤ)

/-- Definitional unfolding of `Ideal.Filtration.hilbertBinomEval`. -/
lemma hilbertBinomEval_def (d : ℕ) (e : ℕ → ℤ) (n : ℕ) :
    hilbertBinomEval d e n =
      ∑ i ∈ range (d + 1), (-1 : ℤ) ^ i * e i * (Nat.choose (n + d - i) (d - i) : ℤ) := (rfl)

/-- At degree `0`, `hilbertBinomEval 0 e n` evaluates to the constant `e 0`. -/
@[simp, grind =]
theorem hilbertBinomEval_zero (e : ℕ → ℤ) (n : ℕ) : hilbertBinomEval 0 e n = e 0 := by
  simp [hilbertBinomEval]

/-- Congruence of `hilbertBinomEval d e n` when two sequences agree on `0, ..., d`. -/
theorem hilbertBinomEval_congr {d : ℕ} {e₁ e₂ : ℕ → ℤ} (h : ∀ i ≤ d, e₁ i = e₂ i) (n : ℕ) :
    hilbertBinomEval d e₁ n = hilbertBinomEval d e₂ n :=
  sum_congr rfl fun i hi ↦ by rw [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]

/-- Splitting off the `i = d + 1` constant term `(-1) ^ (d + 1) * e (d + 1)` from
`hilbertBinomEval (d + 1) e n`. -/
theorem hilbertBinomEval_succ_apply (d : ℕ) (e : ℕ → ℤ) (n : ℕ) :
    hilbertBinomEval (d + 1) e n =
      (∑ i ∈ range (d + 1),
        (-1 : ℤ) ^ i * e i * (Nat.choose (n + (d + 1) - i) (d + 1 - i) : ℤ)) +
        (-1 : ℤ) ^ (d + 1) * e (d + 1) := by
  rw [hilbertBinomEval, sum_range_succ]
  simp

/-- Forward-difference identity `hilbertBinomEval (d + 1) e (n + 1) - hilbertBinomEval (d + 1) e n =
hilbertBinomEval d e (n + 1)`. -/
theorem hilbertBinomEval_succ_sub (d : ℕ) (e : ℕ → ℤ) (n : ℕ) :
    hilbertBinomEval (d + 1) e (n + 1) - hilbertBinomEval (d + 1) e n =
      hilbertBinomEval d e (n + 1) := by
  rw [hilbertBinomEval_succ_apply, hilbertBinomEval_succ_apply, add_sub_add_right_eq_sub,
    ← sum_sub_distrib, hilbertBinomEval]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : n + 1 + (d + 1) - i = (n + 1 + d - i) + 1 := by omega
  have h2 : n + (d + 1) - i = n + 1 + d - i := by omega
  have h3 : d + 1 - i = (d - i) + 1 := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ (n + 1 + d - i) (d - i), Nat.cast_add]
  ring

/-- Uniqueness of binomial Hilbert coefficients: if `hilbertBinomEval d e₁ n =
hilbertBinomEval d e₂ n` for all `n ≥ N₀`, then `e₁ i = e₂ i` for every `i ≤ d`. -/
theorem eq_of_hilbertBinomEval_eq_of_ge {d : ℕ} {e₁ e₂ : ℕ → ℤ} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, hilbertBinomEval d e₁ n = hilbertBinomEval d e₂ n) :
    ∀ i ≤ d, e₁ i = e₂ i := by
  induction d generalizing N₀ with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa using h N₀ le_rfl
  | succ d ih =>
    have hdiff : ∀ n ≥ N₀ + 1, hilbertBinomEval d e₁ n = hilbertBinomEval d e₂ n := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [← hilbertBinomEval_succ_sub d e₁ m, ← hilbertBinomEval_succ_sub d e₂ m,
        h (m + 1) (by omega), h m (by omega)]
    have hle := ih hdiff
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have hN := h N₀ le_rfl
      rw [hilbertBinomEval_succ_apply, hilbertBinomEval_succ_apply] at hN
      have hsum :
          (∑ j ∈ range (d + 1),
            (-1 : ℤ) ^ j * e₁ j * (Nat.choose (N₀ + (d + 1) - j) (d + 1 - j) : ℤ)) =
          ∑ j ∈ range (d + 1),
            (-1 : ℤ) ^ j * e₂ j * (Nat.choose (N₀ + (d + 1) - j) (d + 1 - j) : ℤ) :=
        sum_congr rfl fun j hj ↦ by rw [hle j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      rw [hsum] at hN
      exact mul_left_cancel₀ (pow_ne_zero (d + 1) (by decide)) (add_left_cancel hN)
    · exact hle i (Nat.lt_succ_iff.mp hlt)

end Ideal.Filtration

end BinomialHilbertPolynomials

section HilbertCoefficients

namespace Ideal.Filtration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- Predicate that a decreasing `I`-filtration `F` on `M` has finite colengths
`Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤` at all degrees `n : ℕ` and eventual binomial Hilbert
polynomial representation `((Module.length R (M ⧸ F.N (n + 1))).toNat : ℤ) = hilbertBinomEval d e n`
for `n ≥ N₀`. -/
def HasHilbertCoeffs (F : I.Filtration M) (d : ℕ) (e : ℕ → ℤ) : Prop :=
  (∀ n : ℕ, Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((Module.length R (M ⧸ F.N (n + 1))).toNat : ℤ) = hilbertBinomEval d e n

/-- Definitional unfolding of `Ideal.Filtration.HasHilbertCoeffs`. -/
lemma hasHilbertCoeffs_def (F : I.Filtration M) (d : ℕ) (e : ℕ → ℤ) :
    F.HasHilbertCoeffs d e =
      ((∀ n : ℕ, Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤) ∧
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ((Module.length R (M ⧸ F.N (n + 1))).toNat : ℤ) = hilbertBinomEval d e n) := (rfl)

/-- Unfolding characterization of `Ideal.Filtration.HasHilbertCoeffs`. -/
@[grind =]
lemma hasHilbertCoeffs_iff (F : I.Filtration M) (d : ℕ) (e : ℕ → ℤ) :
    F.HasHilbertCoeffs d e ↔
      (∀ n : ℕ, Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤) ∧
        ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ((Module.length R (M ⧸ F.N (n + 1))).toNat : ℤ) = hilbertBinomEval d e n := Iff.rfl

/-- Every filtration satisfying `HasHilbertCoeffs` has finite colength
`Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤` at every degree `n : ℕ`. -/
lemma HasHilbertCoeffs.length_quotient_ne_top {F : I.Filtration M} {d : ℕ} {e : ℕ → ℤ}
    (h : F.HasHilbertCoeffs d e) (n : ℕ) :
    Module.length R (M ⧸ F.N (n + 1)) ≠ ⊤ := h.1 n

/-- Eventual binomial Hilbert polynomial equality extracted from `HasHilbertCoeffs`. -/
lemma HasHilbertCoeffs.exists_natCast_toNat_eq {F : I.Filtration M} {d : ℕ} {e : ℕ → ℤ}
    (h : F.HasHilbertCoeffs d e) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((Module.length R (M ⧸ F.N (n + 1))).toNat : ℤ) = hilbertBinomEval d e n := h.2

/-- `HasHilbertCoeffs` depends on the coefficient sequence `e` only on indices `0, ..., d`. -/
theorem HasHilbertCoeffs.congr_coeff {F : I.Filtration M} {d : ℕ} {e₁ e₂ : ℕ → ℤ}
    (h₁ : F.HasHilbertCoeffs d e₁) (heq : ∀ i ≤ d, e₁ i = e₂ i) :
    F.HasHilbertCoeffs d e₂ := by
  obtain ⟨N₀, hN₀⟩ := h₁.exists_natCast_toNat_eq
  exact ⟨h₁.length_quotient_ne_top, N₀, fun n hn ↦ (hN₀ n hn).trans (hilbertBinomEval_congr heq n)⟩

/-- Uniqueness of Hilbert coefficients `e 0, ..., e d` for a filtration `F` in degree `d`. -/
theorem HasHilbertCoeffs.eq_of_le {F : I.Filtration M} {d : ℕ} {e₁ e₂ : ℕ → ℤ}
    (h₁ : F.HasHilbertCoeffs d e₁) (h₂ : F.HasHilbertCoeffs d e₂) {i : ℕ} (hi : i ≤ d) :
    e₁ i = e₂ i := by
  obtain ⟨N₁, hN₁⟩ := h₁.exists_natCast_toNat_eq
  obtain ⟨N₂, hN₂⟩ := h₂.exists_natCast_toNat_eq
  refine eq_of_hilbertBinomEval_eq_of_ge (N₀ := max N₁ N₂) (fun n hn ↦ ?_) i hi
  rw [← hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)]

/-- If `Module.length R M ≠ ⊤` and `F.N (n + 1) = ⊥` for all `n ≥ N₀`, then `F` has degree-`0`
Hilbert coefficients equal to `((Module.length R M).toNat : ℤ)`. -/
theorem hasHilbertCoeffs_zero_of_eventually_eq_bot {F : I.Filtration M}
    (hlen : Module.length R M ≠ ⊤) {N₀ : ℕ} (hbot : ∀ n ≥ N₀, F.N (n + 1) = ⊥) :
    F.HasHilbertCoeffs 0 (fun _ ↦ ((Module.length R M).toNat : ℤ)) := by
  refine ⟨fun n ↦ ne_top_of_le_ne_top hlen
    (Module.length_le_of_surjective (F.N (n + 1)).mkQ (Submodule.mkQ_surjective _)),
    N₀, fun n hn ↦ ?_⟩
  rw [hbot n hn, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, hilbertBinomEval_zero]

/-- The `i`-th Hilbert coefficient `e_i^F(M) ∈ ℤ` of an `I`-filtration `F` on `M` in degree `d`
(returning `0` when no degree-`d` Hilbert coefficient sequence exists; see
`hilbertCoeff_eq_zero_of_not_exists`). -/
noncomputable def hilbertCoeff (F : I.Filtration M) (d i : ℕ) : ℤ := by
  classical exact if h : ∃ e : ℕ → ℤ, F.HasHilbertCoeffs d e then h.choose i else 0

/-- Definitional unfolding of `Ideal.Filtration.hilbertCoeff`. -/
lemma hilbertCoeff_def (F : I.Filtration M) (d i : ℕ) :
    F.hilbertCoeff d i =
      @dite ℤ (∃ e : ℕ → ℤ, F.HasHilbertCoeffs d e) (Classical.propDecidable _)
        (fun h ↦ h.choose i) (fun _ ↦ 0) := (rfl)

/-- If `F.HasHilbertCoeffs d e` holds, then `F.hilbertCoeff d i = e i` for all `i ≤ d`. -/
theorem HasHilbertCoeffs.hilbertCoeff_eq {F : I.Filtration M} {d : ℕ} {e : ℕ → ℤ}
    (h : F.HasHilbertCoeffs d e) {i : ℕ} (hi : i ≤ d) :
    F.hilbertCoeff d i = e i := by
  have hex : ∃ e' : ℕ → ℤ, F.HasHilbertCoeffs d e' := ⟨e, h⟩
  rw [hilbertCoeff_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.eq_of_le h hi

/-- When no degree-`d` Hilbert coefficient sequence exists for `F`, `F.hilbertCoeff d i = 0`. -/
theorem hilbertCoeff_eq_zero_of_not_exists {F : I.Filtration M} {d : ℕ}
    (h : ¬ ∃ e : ℕ → ℤ, F.HasHilbertCoeffs d e) (i : ℕ) :
    F.hilbertCoeff d i = 0 := by
  rw [hilbertCoeff_def]
  simp only [h, ↓reduceDIte]

/-- Artinian degree-`0` multiplicity formula: if `Module.length R M ≠ ⊤` and `F.N (n + 1) = ⊥`
eventually, then `F.hilbertCoeff 0 0 = ((Module.length R M).toNat : ℤ)`. -/
theorem hilbertCoeff_zero_zero_of_eventually_eq_bot {F : I.Filtration M}
    (hlen : Module.length R M ≠ ⊤) {N₀ : ℕ} (hbot : ∀ n ≥ N₀, F.N (n + 1) = ⊥) :
    F.hilbertCoeff 0 0 = ((Module.length R M).toNat : ℤ) :=
  (hasHilbertCoeffs_zero_of_eventually_eq_bot hlen hbot).hilbertCoeff_eq le_rfl

end Ideal.Filtration

end HilbertCoefficients

/-! ### Puthenpurakal's `L`-construction and Fundamental Exact Sequences -/

section LConstructionExactSequences

namespace Ideal.Filtration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- Degree-`n` component `L^F(M)_n := M ⧸ F.N (n + 1)` of Puthenpurakal's `L`-construction. -/
abbrev LComponent (F : I.Filtration M) (n : ℕ) : Type _ := M ⧸ F.N (n + 1)

/-- Canonical `R`-linear transition projection `M ⧸ F.N (n + 1) →ₗ[R] M ⧸ F.N n` induced by
`F.mono n : F.N (n + 1) ≤ F.N n`. -/
def lProj (F : I.Filtration M) (n : ℕ) : F.LComponent n →ₗ[R] M ⧸ F.N n :=
  Submodule.factor (F.mono n)

/-- Definitional unfolding of `Ideal.Filtration.lProj`. -/
lemma lProj_def (F : I.Filtration M) (n : ℕ) :
    F.lProj n = Submodule.factor (F.mono n) := (rfl)

/-- Action of `Ideal.Filtration.lProj` on a quotient class `Submodule.Quotient.mk m`. -/
@[simp, grind =]
lemma lProj_mk (F : I.Filtration M) (n : ℕ) (m : M) :
    F.lProj n (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := (rfl)

/-- The transition projection `F.lProj n : F.LComponent n →ₗ[R] M ⧸ F.N n` is surjective. -/
theorem lProj_surjective (F : I.Filtration M) (n : ℕ) :
    Function.Surjective (F.lProj n) :=
  Submodule.factor_surjective (F.mono n)

/-- Canonical `R`-linear inclusion `F.GradedPiece n →ₗ[R] F.LComponent n` of the `n`-th associated
graded piece into `M ⧸ F.N (n + 1)`. -/
def gradedToLComponent (F : I.Filtration M) (n : ℕ) :
    F.GradedPiece n →ₗ[R] F.LComponent n :=
  Submodule.mapQ (F.stepSubmodule n) (F.N (n + 1)) (F.N n).subtype
    (fun x hx ↦ (F.mem_stepSubmodule_iff n x).mp hx)

/-- Definitional unfolding of `Ideal.Filtration.gradedToLComponent`. -/
lemma gradedToLComponent_def (F : I.Filtration M) (n : ℕ) :
    F.gradedToLComponent n =
      Submodule.mapQ (F.stepSubmodule n) (F.N (n + 1)) (F.N n).subtype
        (fun x hx ↦ (F.mem_stepSubmodule_iff n x).mp hx) := (rfl)

/-- Evaluation of `Ideal.Filtration.gradedToLComponent` on a projected class `F.gradedProj n x`. -/
@[simp, grind =]
lemma gradedToLComponent_gradedProj (F : I.Filtration M) (n : ℕ) (x : F.N n) :
    F.gradedToLComponent n (F.gradedProj n x) = Submodule.Quotient.mk (x : M) := by
  rw [F.gradedProj_def n]; rfl

/-- Left exactness of Puthenpurakal's First Fundamental Exact Sequence:
`F.gradedToLComponent n : F.GradedPiece n →ₗ[R] F.LComponent n` is injective. -/
theorem gradedToLComponent_injective (F : I.Filtration M) (n : ℕ) :
    Function.Injective (F.gradedToLComponent n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨x, rfl⟩ := F.gradedProj_surjective n z
  rw [LinearMap.mem_ker, gradedToLComponent_gradedProj, Submodule.Quotient.mk_eq_zero,
    ← F.gradedProj_eq_zero_iff n x] at hz
  rwa [Submodule.mem_bot]

/-- Middle exactness identity `range (F.gradedToLComponent n) = ker (F.lProj n)` inside
`F.LComponent n`. -/
theorem range_gradedToLComponent_eq_ker_lProj (F : I.Filtration M) (n : ℕ) :
    LinearMap.range (F.gradedToLComponent n) = LinearMap.ker (F.lProj n) := by
  ext z
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (F.N (n + 1)) z
  rw [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mkQ_apply, lProj_mk,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨?_, fun hm ↦ ⟨F.gradedProj n ⟨m, hm⟩, F.gradedToLComponent_gradedProj n ⟨m, hm⟩⟩⟩
  rintro ⟨w, hw⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := F.gradedProj_surjective n w
  rw [gradedToLComponent_gradedProj] at hw
  have hsub : x - m ∈ F.N (n + 1) := (Submodule.Quotient.eq (F.N (n + 1))).mp hw
  have hxm : m = x - (x - m) := by abel
  rw [hxm]
  exact (F.N n).sub_mem hx (F.mono n hsub)

/-- Puthenpurakal's First Fundamental Exact Sequence at degree `n`:
`F.GradedPiece n →ₗ[R] F.LComponent n →ₗ[R] M ⧸ F.N n` is exact. -/
theorem exact_gradedToLComponent_lProj (F : I.Filtration M) (n : ℕ) :
    Function.Exact (F.gradedToLComponent n) (F.lProj n) :=
  LinearMap.exact_iff.mpr (F.range_gradedToLComponent_eq_ker_lProj n).symm

/-- Length additivity along Puthenpurakal's First Fundamental Exact Sequence. -/
theorem length_lComponent_eq_add (F : I.Filtration M) (n : ℕ) :
    Module.length R (F.LComponent n) =
      Module.length R (F.GradedPiece n) + Module.length R (M ⧸ F.N n) :=
  Module.length_eq_add_of_exact (F.gradedToLComponent n) (F.lProj n)
    (F.gradedToLComponent_injective n) (F.lProj_surjective n) (F.exact_gradedToLComponent_lProj n)

/-- Pullback of `F.N n` into the colon submodule `(F.N (n + 1)).comap (LinearMap.lsmul R M x) =
{m : M | x • m ∈ F.N (n + 1)}`. -/
def bKernelStepSubmodule (F : I.Filtration M) (x : R) (n : ℕ) :
    Submodule R ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x)) :=
  (F.N n).comap ((F.N (n + 1)).comap (LinearMap.lsmul R M x)).subtype

/-- Definitional unfolding of `Ideal.Filtration.bKernelStepSubmodule`. -/
lemma bKernelStepSubmodule_def (F : I.Filtration M) (x : R) (n : ℕ) :
    F.bKernelStepSubmodule x n =
      (F.N n).comap ((F.N (n + 1)).comap (LinearMap.lsmul R M x)).subtype := (rfl)

/-- Membership in `F.bKernelStepSubmodule x n` reduces to membership in `F.N n`. -/
@[simp, grind =]
lemma mem_bKernelStepSubmodule_iff (F : I.Filtration M) (x : R) (n : ℕ)
    (m : ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x))) :
    m ∈ F.bKernelStepSubmodule x n ↔ (m : M) ∈ F.N n := Iff.rfl

/-- Colon kernel piece `B^F(x, M)_n = (F_{n+1} M :_M x) / (F_n M ∩ (F_{n+1} M :_M x))` at degree
`n`. -/
abbrev BKernelPiece (F : I.Filtration M) (x : R) (n : ℕ) : Type _ :=
  ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x)) ⧸ F.bKernelStepSubmodule x n

/-- Canonical quotient projection `(F_{n+1} M :_M x) →ₗ[R] F.BKernelPiece x n`. -/
def bKernelProj (F : I.Filtration M) (x : R) (n : ℕ) :
    ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x)) →ₗ[R] F.BKernelPiece x n :=
  Submodule.mkQ (F.bKernelStepSubmodule x n)

/-- Definitional unfolding of `Ideal.Filtration.bKernelProj`. -/
lemma bKernelProj_def (F : I.Filtration M) (x : R) (n : ℕ) :
    F.bKernelProj x n = Submodule.mkQ (F.bKernelStepSubmodule x n) := (rfl)

/-- The canonical projection `F.bKernelProj x n` onto `F.BKernelPiece x n` is surjective. -/
theorem bKernelProj_surjective (F : I.Filtration M) (x : R) (n : ℕ) :
    Function.Surjective (F.bKernelProj x n) :=
  Submodule.mkQ_surjective (F.bKernelStepSubmodule x n)

/-- Kernel characterization of `Ideal.Filtration.bKernelProj`. -/
@[simp, grind =]
lemma bKernelProj_eq_zero_iff (F : I.Filtration M) (x : R) (n : ℕ)
    (m : ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x))) :
    F.bKernelProj x n m = 0 ↔ (m : M) ∈ F.N n := by
  rw [bKernelProj_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_bKernelStepSubmodule_iff]

/-- Canonical `R`-linear embedding `F.BKernelPiece x n →ₗ[R] M ⧸ F.N n`. -/
def bKernelToQuotient (F : I.Filtration M) (x : R) (n : ℕ) :
    F.BKernelPiece x n →ₗ[R] M ⧸ F.N n :=
  Submodule.mapQ (F.bKernelStepSubmodule x n) (F.N n)
    ((F.N (n + 1)).comap (LinearMap.lsmul R M x)).subtype
    (fun m hm ↦ (F.mem_bKernelStepSubmodule_iff x n m).mp hm)

/-- Definitional unfolding of `Ideal.Filtration.bKernelToQuotient`. -/
lemma bKernelToQuotient_def (F : I.Filtration M) (x : R) (n : ℕ) :
    F.bKernelToQuotient x n =
      Submodule.mapQ (F.bKernelStepSubmodule x n) (F.N n)
        ((F.N (n + 1)).comap (LinearMap.lsmul R M x)).subtype
        (fun m hm ↦ (F.mem_bKernelStepSubmodule_iff x n m).mp hm) := (rfl)

/-- Evaluation of `Ideal.Filtration.bKernelToQuotient` on a projected class
`F.bKernelProj x n m`. -/
@[simp, grind =]
lemma bKernelToQuotient_bKernelProj (F : I.Filtration M) (x : R) (n : ℕ)
    (m : ↥((F.N (n + 1)).comap (LinearMap.lsmul R M x))) :
    F.bKernelToQuotient x n (F.bKernelProj x n m) = Submodule.Quotient.mk (m : M) := by
  rw [F.bKernelProj_def x n]; rfl

/-- The canonical map `F.bKernelToQuotient x n : F.BKernelPiece x n →ₗ[R] M ⧸ F.N n` is
injective. -/
theorem bKernelToQuotient_injective (F : I.Filtration M) (x : R) (n : ℕ) :
    Function.Injective (F.bKernelToQuotient x n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨m, rfl⟩ := F.bKernelProj_surjective x n z
  rw [LinearMap.mem_ker, bKernelToQuotient_bKernelProj, Submodule.Quotient.mk_eq_zero,
    ← F.bKernelProj_eq_zero_iff x n m] at hz
  rwa [Submodule.mem_bot]

/-- Scalar-multiplication map `M ⧸ F.N n →ₗ[R] F.LComponent n` induced by `x ∈ I` sending
`m + F.N n ↦ x • m + F.N (n + 1)`. -/
def lSmulMap (F : I.Filtration M) {x : R} (hx : x ∈ I) (n : ℕ) :
    (M ⧸ F.N n) →ₗ[R] F.LComponent n :=
  Submodule.mapQ (F.N n) (F.N (n + 1)) (LinearMap.lsmul R M x)
    (fun _ hm ↦ F.smul_le n (Submodule.smul_mem_smul hx hm))

/-- Definitional unfolding of `Ideal.Filtration.lSmulMap`. -/
lemma lSmulMap_def (F : I.Filtration M) {x : R} (hx : x ∈ I) (n : ℕ) :
    F.lSmulMap hx n =
      Submodule.mapQ (F.N n) (F.N (n + 1)) (LinearMap.lsmul R M x)
        (fun _ hm ↦ F.smul_le n (Submodule.smul_mem_smul hx hm)) := (rfl)

/-- Action of `Ideal.Filtration.lSmulMap` on a quotient class `Submodule.Quotient.mk m`. -/
@[simp, grind =]
lemma lSmulMap_mk (F : I.Filtration M) {x : R} (hx : x ∈ I) (n : ℕ) (m : M) :
    F.lSmulMap hx n (Submodule.Quotient.mk m) = Submodule.Quotient.mk (x • m) := (rfl)

/-- First exactness identity of Puthenpurakal's Second Fundamental Exact Sequence:
`range (F.bKernelToQuotient x n) = ker (F.lSmulMap hx n)` inside `M ⧸ F.N n`. -/
theorem range_bKernelToQuotient_eq_ker_lSmulMap (F : I.Filtration M) {x : R} (hx : x ∈ I)
    (n : ℕ) :
    LinearMap.range (F.bKernelToQuotient x n) = LinearMap.ker (F.lSmulMap hx n) := by
  ext z
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (F.N n) z
  rw [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mkQ_apply, lSmulMap_mk,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨?_, fun hxm ↦
    ⟨F.bKernelProj x n ⟨m, hxm⟩, F.bKernelToQuotient_bKernelProj x n ⟨m, hxm⟩⟩⟩
  rintro ⟨w, hw⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := F.bKernelProj_surjective x n w
  rw [bKernelToQuotient_bKernelProj] at hw
  have hsub : y - m ∈ F.N n := (Submodule.Quotient.eq (F.N n)).mp hw
  have hym : x • m = x • y - x • (y - m) := by rw [smul_sub, sub_sub_cancel]
  rw [hym]
  exact (F.N (n + 1)).sub_mem hy (F.smul_le n (Submodule.smul_mem_smul hx hsub))

/-- Exactness of `F.BKernelPiece x n →ₗ[R] M ⧸ F.N n →ₗ[R] F.LComponent n` at `M ⧸ F.N n`. -/
theorem exact_bKernelToQuotient_lSmulMap (F : I.Filtration M) {x : R} (hx : x ∈ I) (n : ℕ) :
    Function.Exact (F.bKernelToQuotient x n) (F.lSmulMap hx n) :=
  LinearMap.exact_iff.mpr (F.range_bKernelToQuotient_eq_ker_lSmulMap hx n).symm

/-- Canonical projection `F.LComponent n →ₗ[R] M ⧸ (F.N (n + 1) ⊔ range (lsmul R M x))` onto
`M / (F_{n+1} M + x M)`. -/
def lQuotientElemProj (F : I.Filtration M) (x : R) (n : ℕ) :
    F.LComponent n →ₗ[R] M ⧸ (F.N (n + 1) ⊔ LinearMap.range (LinearMap.lsmul R M x)) :=
  Submodule.factor le_sup_left

/-- Definitional unfolding of `Ideal.Filtration.lQuotientElemProj`. -/
lemma lQuotientElemProj_def (F : I.Filtration M) (x : R) (n : ℕ) :
    F.lQuotientElemProj x n = Submodule.factor le_sup_left := (rfl)

/-- Action of `Ideal.Filtration.lQuotientElemProj` on a quotient class `Submodule.Quotient.mk m`. -/
@[simp, grind =]
lemma lQuotientElemProj_mk (F : I.Filtration M) (x : R) (n : ℕ) (m : M) :
    F.lQuotientElemProj x n (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := (rfl)

/-- The quotient-by-`x` projection `F.lQuotientElemProj x n` is surjective. -/
theorem lQuotientElemProj_surjective (F : I.Filtration M) (x : R) (n : ℕ) :
    Function.Surjective (F.lQuotientElemProj x n) :=
  Submodule.factor_surjective le_sup_left

/-- Second exactness identity of Puthenpurakal's Second Fundamental Exact Sequence:
`range (F.lSmulMap hx n) = ker (F.lQuotientElemProj x n)` inside `F.LComponent n`. -/
theorem range_lSmulMap_eq_ker_lQuotientElemProj (F : I.Filtration M) {x : R} (hx : x ∈ I)
    (n : ℕ) :
    LinearMap.range (F.lSmulMap hx n) = LinearMap.ker (F.lQuotientElemProj x n) := by
  ext z
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (F.N (n + 1)) z
  rw [LinearMap.mem_range, LinearMap.mem_ker, Submodule.mkQ_apply, lQuotientElemProj_mk,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (F.N n) w
    rw [Submodule.mkQ_apply, lSmulMap_mk] at hw
    have hsub : x • u - m ∈ F.N (n + 1) := (Submodule.Quotient.eq (F.N (n + 1))).mp hw
    exact ⟨-(x • u - m), (F.N (n + 1)).neg_mem hsub, x • u, ⟨u, rfl⟩, by abel⟩
  · rintro ⟨a, ha, _, ⟨u, rfl⟩, rfl⟩
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [lSmulMap_mk, Submodule.Quotient.eq]
    have heq : x • u - (a + LinearMap.lsmul R M x u) = -a := by simp [LinearMap.lsmul_apply]
    rw [heq]
    exact (F.N (n + 1)).neg_mem ha

/-- Exactness of `M ⧸ F.N n →ₗ[R] F.LComponent n →ₗ[R] M ⧸ (F.N (n + 1) ⊔ range (lsmul R M x))`
at `F.LComponent n`. -/
theorem exact_lSmulMap_lQuotientElemProj (F : I.Filtration M) {x : R} (hx : x ∈ I) (n : ℕ) :
    Function.Exact (F.lSmulMap hx n) (F.lQuotientElemProj x n) :=
  LinearMap.exact_iff.mpr (F.range_lSmulMap_eq_ker_lQuotientElemProj hx n).symm

/-- Four-term `ℕ∞`-length identity along Puthenpurakal's Second Fundamental Exact Sequence. -/
theorem length_lComponent_add_length_bKernelPiece_eq (F : I.Filtration M) {x : R} (hx : x ∈ I)
    (n : ℕ) :
    Module.length R (F.LComponent n) + Module.length R (F.BKernelPiece x n) =
      Module.length R (M ⧸ F.N n) +
        Module.length R (M ⧸ (F.N (n + 1) ⊔ LinearMap.range (LinearMap.lsmul R M x))) := by
  have h1 : Module.length R (M ⧸ F.N n) =
      Module.length R (F.BKernelPiece x n) +
        Module.length R (LinearMap.range (F.lSmulMap hx n)) := by
    refine Module.length_eq_add_of_exact (F.bKernelToQuotient x n)
      (LinearMap.rangeRestrict (F.lSmulMap hx n)) (F.bKernelToQuotient_injective x n)
      (LinearMap.surjective_rangeRestrict _) ?_
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict,
      F.range_bKernelToQuotient_eq_ker_lSmulMap hx n]
  have h2 : Module.length R (F.LComponent n) =
      Module.length R (LinearMap.range (F.lSmulMap hx n)) +
        Module.length R (M ⧸ (F.N (n + 1) ⊔ LinearMap.range (LinearMap.lsmul R M x))) := by
    refine Module.length_eq_add_of_exact (LinearMap.range (F.lSmulMap hx n)).subtype
      (F.lQuotientElemProj x n) (Submodule.subtype_injective _)
      (F.lQuotientElemProj_surjective x n) ?_
    rw [LinearMap.exact_iff, Submodule.range_subtype,
      F.range_lSmulMap_eq_ker_lQuotientElemProj hx n]
  rw [h1, h2]
  ac_rfl

/-- Colon vanishing: if `(F_{n+1} M :_M x) ≤ F_n M`, then `F.BKernelPiece x n` is a
`Subsingleton`. -/
theorem subsingleton_bKernelPiece_of_colon_le (F : I.Filtration M) {x : R} {n : ℕ}
    (h : (F.N (n + 1)).comap (LinearMap.lsmul R M x) ≤ F.N n) :
    Subsingleton (F.BKernelPiece x n) := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨m, hm⟩ _
  exact h hm

/-- If `(F_{n+1} M :_M x) ≤ F_n M` for `x ∈ I`, then `F.lSmulMap hx n : M ⧸ F.N n →ₗ[R]
F.LComponent n` is injective. -/
theorem lSmulMap_injective_of_colon_le (F : I.Filtration M) {x : R} (hx : x ∈ I) {n : ℕ}
    (h : (F.N (n + 1)).comap (LinearMap.lsmul R M x) ≤ F.N n) :
    Function.Injective (F.lSmulMap hx n) := by
  have : Subsingleton (F.BKernelPiece x n) := F.subsingleton_bKernelPiece_of_colon_le h
  rw [← LinearMap.ker_eq_bot, ← F.range_bKernelToQuotient_eq_ker_lSmulMap hx n, eq_bot_iff]
  rintro _ ⟨w, rfl⟩
  rw [Subsingleton.elim w 0, map_zero, Submodule.mem_bot]

end Ideal.Filtration

end LConstructionExactSequences

/-! ### Strict reductions and Hilbert coefficient separation witnesses -/

section SeparationWitnesses

namespace Ideal

/-- In `ZMod 8`, the principal ideal `(4)` is nonzero. -/
theorem span_four_zmod_eight_ne_bot : Ideal.span {(4 : ZMod 8)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]; decide

/-- In `ZMod 8`, the principal ideal `(2)` is proper. -/
theorem span_two_zmod_eight_ne_top : Ideal.span {(2 : ZMod 8)} ≠ ⊤ := fun htop ↦ by
  have hmem : (1 : ZMod 8) ∈ Ideal.span {(2 : ZMod 8)} := htop ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  revert c hc; decide

/-- In `ZMod 8`, `(4)` is strictly contained in `(2)`. -/
theorem span_four_lt_span_two_zmod_eight :
    Ideal.span {(4 : ZMod 8)} < Ideal.span {(2 : ZMod 8)} := by
  refine lt_of_le_not_ge (Ideal.span_le.mpr ?_) fun hge ↦ ?_
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ⟨2, by decide⟩
  · have hmem : (2 : ZMod 8) ∈ Ideal.span {(4 : ZMod 8)} :=
      hge (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    revert c hc; decide

private lemma span_four_smul_span_two_sq_zmod_eight :
    (Ideal.span {(4 : ZMod 8)}) •
        ((Ideal.span {(2 : ZMod 8)}) ^ 2 • ⊤ : Submodule (ZMod 8) (ZMod 8)) =
      (Ideal.span {(2 : ZMod 8)}) ^ 3 • ⊤ := by
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Ideal.mul_top, Ideal.mul_top,
    Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  have h1 : (4 : ZMod 8) * (2 : ZMod 8) ^ 2 = 0 := by decide
  have h2 : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [h1, h2]

/-- In `ZMod 8`, the nonzero ideal `(4)` is a strict reduction of the proper ideal `(2)` on
`ZMod 8`. -/
theorem isReductionOn_span_four_span_two_zmod_eight :
    (Ideal.span {(4 : ZMod 8)}).IsReductionOn (Ideal.span {(2 : ZMod 8)}) (ZMod 8) :=
  ⟨span_four_lt_span_two_zmod_eight.le, 2, span_four_smul_span_two_sq_zmod_eight⟩

/-- In `ZMod 8`, the strict reduction `(4) < (2)` has reduction number `2`. -/
theorem reductionNumberOn_span_four_span_two_zmod_eight :
    (Ideal.span {(4 : ZMod 8)}).reductionNumberOn (Ideal.span {(2 : ZMod 8)}) (ZMod 8) = 2 := by
  have hred := isReductionOn_span_four_span_two_zmod_eight
  refine le_antisymm ((hred.reductionNumberOn_le_iff 2).mpr span_four_smul_span_two_sq_zmod_eight)
    ((hred.le_reductionNumberOn_iff 2).mpr fun k hk ↦ ?_)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Ideal.mul_top, Ideal.mul_top]
  rcases k with _ | _ | k
  · rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top, pow_one]
    exact span_four_lt_span_two_zmod_eight.ne
  · rw [pow_one, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
    have h1 : (4 : ZMod 8) * 2 = 0 := by decide
    have h2 : (2 : ZMod 8) ^ 2 = 4 := by decide
    rw [h1, Ideal.span_singleton_zero, h2]
    exact span_four_zmod_eight_ne_bot.symm
  · omega

/-- Over `ℤ`, the zero ideal `⊥` is not a reduction of `⊤` on `ℤ`. -/
theorem not_isReductionOn_bot_top_int : ¬ (⊥ : Ideal ℤ).IsReductionOn (⊤ : Ideal ℤ) ℤ := by
  rintro ⟨_, n, hn⟩
  rw [Submodule.bot_smul, ← Ideal.one_eq_top, one_pow, one_smul, Ideal.one_eq_top] at hn
  exact bot_ne_top hn

/-- Over `ℤ`, `(⊥ : Ideal ℤ).reductionNumberOn ⊤ ℤ` evaluates to the fallback value `0`. -/
theorem reductionNumberOn_bot_top_int : (⊥ : Ideal ℤ).reductionNumberOn (⊤ : Ideal ℤ) ℤ = 0 :=
  reductionNumberOn_eq_zero_of_le_of_not_isReductionOn bot_le not_isReductionOn_bot_top_int

namespace Filtration

private lemma mem_span_two_zmod_four_iff (x : ZMod 4) :
    x ∈ Ideal.span {(2 : ZMod 4)} ↔ x = 0 ∨ x = 2 := by
  rw [Ideal.mem_span_singleton, dvd_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    revert c; decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private lemma isSimpleModule_span_two_zmod_four :
    IsSimpleModule (ZMod 4) ↥(Ideal.span {(2 : ZMod 4)}) := by
  let g : ↥(Ideal.span {(2 : ZMod 4)}) := ⟨2, Ideal.mem_span_singleton_self 2⟩
  have hg0 : g ≠ 0 := by
    intro hg
    have hval : (2 : ZMod 4) = 0 := congrArg Subtype.val hg
    revert hval; decide
  have : Nontrivial (Submodule (ZMod 4) ↥(Ideal.span {(2 : ZMod 4)})) := by
    refine ⟨⟨⊥, ⊤, fun h ↦ hg0 ?_⟩⟩
    have hgmem : g ∈ (⊥ : Submodule (ZMod 4) ↥(Ideal.span {(2 : ZMod 4)})) := by
      rw [h]; exact Submodule.mem_top
    rwa [Submodule.mem_bot] at hgmem
  rw [isSimpleModule_iff]
  refine ⟨fun N ↦ ?_⟩
  by_cases hg : g ∈ N
  · right
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    rcases (mem_span_two_zmod_four_iff x).mp hx with rfl | rfl
    · exact N.zero_mem
    · exact hg
  · left
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hxN
    rcases (mem_span_two_zmod_four_iff x).mp hx with rfl | rfl
    · rfl
    · exact False.elim (hg hxN)

/-- As a module over itself, `ZMod 4` has length `2`. -/
theorem length_zmod_four : Module.length (ZMod 4) (ZMod 4) = 2 := by
  set J : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  set f : ZMod 4 →ₗ[ZMod 4] ZMod 4 := LinearMap.lsmul (ZMod 4) (ZMod 4) (2 : ZMod 4)
  have hker : LinearMap.ker f = J := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul, mem_span_two_zmod_four_iff]
    revert x; decide
  have hrange : LinearMap.range f = J := by
    ext x
    rw [LinearMap.mem_range, mem_span_two_zmod_four_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      change 2 * y = 0 ∨ 2 * y = 2
      revert y; decide
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  have hlenJ : Module.length (ZMod 4) ↥J = 1 :=
    Module.length_eq_one_iff.mpr isSimpleModule_span_two_zmod_four
  have eQuot : (ZMod 4 ⧸ J) ≃ₗ[ZMod 4] ↥J :=
    ((Submodule.quotEquivOfEq J (LinearMap.ker f) hker.symm).trans
      (LinearMap.quotKerEquivRange f)).trans (LinearEquiv.ofEq (LinearMap.range f) J hrange)
  have hlenQuot : Module.length (ZMod 4) (ZMod 4 ⧸ J) = 1 := by
    rw [eQuot.length_eq, hlenJ]
  rw [Module.length_eq_add_of_exact J.subtype J.mkQ (Submodule.subtype_injective J)
    (Submodule.mkQ_surjective J) (LinearMap.exact_subtype_mkQ J), hlenJ, hlenQuot]
  rfl

private lemma adicFiltration_span_two_zmod_four_eq_bot {m : ℕ} (hm : 2 ≤ m) :
    ((Ideal.span {(2 : ZMod 4)}).adicFiltration (ZMod 4)).N m = ⊥ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Ideal.adicFiltration_ring_N, Ideal.span_singleton_pow, pow_add]
  have h4 : (2 : ZMod 4) ^ 2 = 0 := by decide
  rw [h4, zero_mul, Ideal.span_singleton_zero]

/-- On `ZMod 4`, the `(2)`-adic filtration has degree-`0` binomial Hilbert coefficients equal to
`2`. -/
theorem hasHilbertCoeffs_adicFiltration_span_two_zmod_four :
    ((Ideal.span {(2 : ZMod 4)}).adicFiltration (ZMod 4)).HasHilbertCoeffs 0 (fun _ ↦ 2) := by
  have hlen : Module.length (ZMod 4) (ZMod 4) ≠ ⊤ := by
    rw [length_zmod_four]; decide
  have h := hasHilbertCoeffs_zero_of_eventually_eq_bot
    (F := (Ideal.span {(2 : ZMod 4)}).adicFiltration (ZMod 4)) hlen (N₀ := 1)
    (fun n hn ↦ adicFiltration_span_two_zmod_four_eq_bot (by omega))
  simpa [length_zmod_four] using h

/-- For the `(2)`-adic filtration on `ZMod 4`, the degree-`0` Hilbert coefficient `e_0` is `2`. -/
theorem hilbertCoeff_adicFiltration_span_two_zmod_four :
    ((Ideal.span {(2 : ZMod 4)}).adicFiltration (ZMod 4)).hilbertCoeff 0 0 = 2 :=
  hasHilbertCoeffs_adicFiltration_span_two_zmod_four.hilbertCoeff_eq le_rfl

/-- On `ZMod 4`, the `(2)`-adic filtration does not have degree-`0` Hilbert coefficient `0`. -/
theorem not_hasHilbertCoeffs_adicFiltration_span_two_zmod_four_zero :
    ¬ ((Ideal.span {(2 : ZMod 4)}).adicFiltration (ZMod 4)).HasHilbertCoeffs 0 0 := fun h ↦
  absurd (hasHilbertCoeffs_adicFiltration_span_two_zmod_four.eq_of_le h (i := 0) le_rfl)
    (by decide)

/-- On `ℤ`, the `⊥`-adic filtration has infinite colength and admits no degree-`d` Hilbert
coefficients. -/
theorem not_hasHilbertCoeffs_adicFiltration_bot_int (d : ℕ) (e : ℕ → ℤ) :
    ¬ ((⊥ : Ideal ℤ).adicFiltration ℤ).HasHilbertCoeffs d e := by
  intro h
  have hfin := h.length_quotient_ne_top 0
  rw [Ideal.adicFiltration_N, pow_one, Submodule.bot_smul,
    (Submodule.quotEquivOfEqBot (⊥ : Submodule ℤ ℤ) rfl).length_eq] at hfin
  have hart : IsArtinian ℤ ℤ :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).2
  obtain ⟨I, ⟨k, rfl⟩, hmin⟩ :=
    hart.has_min (Set.range fun n : ℕ ↦ Ideal.span {((2 : ℤ) ^ n)}) (Set.range_nonempty _)
  refine hmin (Ideal.span {((2 : ℤ) ^ (k + 1))}) ⟨k + 1, rfl⟩ (lt_of_le_not_ge ?_ ?_)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ⟨2, by rw [pow_succ]⟩
  · intro hge
    have hmem : ((2 : ℤ) ^ k) ∈ Ideal.span {((2 : ℤ) ^ (k + 1))} :=
      hge (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hmul : (2 : ℤ) ^ k * 1 = (2 : ℤ) ^ k * (2 * c) := by
      calc
        (2 : ℤ) ^ k * 1 = (2 : ℤ) ^ k := mul_one _
        _ = (2 : ℤ) ^ (k + 1) * c := hc
        _ = (2 : ℤ) ^ k * (2 * c) := by rw [pow_succ, mul_assoc]
    have h1 := mul_left_cancel₀ (pow_ne_zero k (by decide)) hmul
    omega

/-- On `ℤ`, `((⊥ : Ideal ℤ).adicFiltration ℤ).hilbertCoeff d i` returns the fallback value `0`. -/
theorem hilbertCoeff_adicFiltration_bot_int (d i : ℕ) :
    ((⊥ : Ideal ℤ).adicFiltration ℤ).hilbertCoeff d i = 0 :=
  hilbertCoeff_eq_zero_of_not_exists
    (fun ⟨e, he⟩ ↦ not_hasHilbertCoeffs_adicFiltration_bot_int d e he) i

end Filtration

end Ideal

end SeparationWitnesses
