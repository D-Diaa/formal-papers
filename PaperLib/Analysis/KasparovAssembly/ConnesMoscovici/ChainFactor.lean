/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.TraceDuhamel

/-!
# Heat-Chain Factorization, Trace-Norm Continuity, and Uniform Trace Bounds

Establishes spectral summability along `D + s V` for arbitrary `s : ℝ`, the prefix/suffix
factorization `rawHeatChainSlot = prefix * M * suffix`, cyclic invariance of `rawHeatChainSlot`,
trace-norm continuity of `heatS` and `diracHeatS` on `ℝ × (0, ∞)`, joint trace continuity of
`rawHeatChainS` and `rawHeatChainSlotS` on `ℝ × {∀ i, 0 < u i}`, and the uniform trace bound
`norm_hilbertTrace_rawHeatChainS_le` for arbitrary `|s| ≤ R` (`R > 0`), under standard Lean axioms.

## Main definitions

* `rawHeatChainPrefix`, `rawHeatChainSuffix`, `rawHeatChainPrefixS`, `rawHeatChainSuffixS`.

## Main results

* `perturbEig_summable`, `norm_rawHeatChain_le_prod`, `rawHeatChainSlot_eq_prefix_mul_suffix`,
  `norm_rawHeatChainPrefix_le`, `norm_rawHeatChainSuffix_le`, `norm_prefix_mul_suffix_le`,
  `isTraceClass_rawHeatChainSlot`, `norm_hilbertTrace_rawHeatChainSlot_le`,
  `rawHeatChainSlot_eq_rawHeatChain_update`, `rawHeatChainSlot_zero_eq_head_mul_tail`,
  `rawHeatChainSlot_succ_eq_head_mul_tail`, `rawHeatChainSlot_hilbertTrace_finRotate`,
  `rawHeatChainSlot_hilbertTrace_finRotate_pow`, `rawHeatChainSlotS_eq_prefix_mul_suffix`,
  `continuousOn_rawHeatChainS_prod`, `continuousOn_rawHeatChainPrefixS_prod`,
  `continuousOn_rawHeatChainSuffixS_prod`, `continuousOn_hilbertTrace_mul_of_nuclear`,
  `tendsto_nuclearENorm_heatS_sub`, `tendsto_nuclearENorm_diracHeatS_sub`,
  `continuousOn_hilbertTrace_rawHeatChainS`,
  `continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS`,
  `norm_hilbertTrace_rawHeatChainS_le`.

## References

* Alain Connes and Henri Moscovici, *The local index formula in noncommutative geometry*,
  Geom. Funct. Anal. **5** (1995), 174–243, doi:10.1007/bf01895667.
* Ezra Getzler, John D. S. Jones, and Scott Petrack, *Differential forms on loop spaces and the
  cyclic bar complex*, Topology **30** (1991), 339–371, doi:10.1016/0040-9383(91)90019-z.
* José M. Gracia-Bondía, Joseph C. Várilly, and Héctor Figueroa,
  *Elements of Noncommutative Geometry*, Birkhäuser, 2001, doi:10.1007/978-1-4612-0005-5.
-/

noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace
open TauCeti TauCeti.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace PaperLib.Analysis.KasparovAssembly.ConnesMoscovici

section ChainFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Spectral Summability along `s : ℝ` and Prefix/Suffix Factorization -/

private lemma perturbDirac_scaled_spec {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {R s : ℝ} (hR : R ≠ 0) (j : perturbIdx hD hcomp hV s) :
    ∃ hj : perturbBasis hD hcomp hV s j ∈ (perturbDirac D (R • V) (s / R)).domain,
      perturbDirac D (R • V) (s / R) ⟨perturbBasis hD hcomp hV s j, hj⟩ =
        (perturbEig hD hcomp hV s j : ℂ) • perturbBasis hD hcomp hV s j := by
  have hpeq : perturbDirac D (R • V) (s / R) = perturbDirac D V s := by
    refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
    simp only [perturbDirac_def, LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe,
      smul_apply, smul_smul]
    rw [div_mul_cancel₀ _ hR]
  rw [hpeq]
  exact perturbEig_spec hD hcomp hV s j

/-- For every `s : ℝ`, the perturbed spectrum `(perturbBasis s, perturbEig s)` has finite kernel
and `(s₀ + 2)`-summable nonzero eigenvalues. -/
public theorem perturbEig_summable {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    {j : perturbIdx hD hcomp hV s | perturbEig hD hcomp hV s j = 0}.Finite ∧
    Summable (fun j : perturbIdx hD hcomp hV s ↦
      if perturbEig hD hcomp hV s j = 0 then (0 : ℝ)
      else |perturbEig hD hcomp hV s j| ^ (-(s₀ + 2))) := by
  let R : ℝ := max 1 |s|
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsR : |s / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    exact le_max_right _ _
  exact finite_ker_and_summable_perturbDirac hD b₀ lam₀ heig₀ hfin hs₀ hsumm hsR _ _
    (perturbDirac_scaled_spec hD hcomp hV hR_pos.ne')

/-- Unconditional operator-norm bound `‖rawHeatChain b lam X u‖ ≤ ∏ i, ‖X i‖`. -/
public theorem norm_rawHeatChain_le_prod {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ),
      ‖rawHeatChain b lam X u‖ ≤ ∏ i : Fin (m + 1), ‖X i‖
  | 0, X, u => by
      rw [rawHeatChain_zero, Fin.prod_univ_one]
      exact (norm_mul_le _ _).trans (by
        simpa using mul_le_mul_of_nonneg_left (norm_heatOp_le_one b lam (u 0)) (norm_nonneg _))
  | m + 1, X, u => by
      rw [rawHeatChain_succ, Fin.prod_univ_castSucc]
      have h1 := norm_rawHeatChain_le_prod b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc)
      have h2 : ‖X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))‖ ≤
          ‖X (Fin.last (m + 1))‖ :=
        (norm_mul_le _ _).trans (by
          simpa using mul_le_mul_of_nonneg_left
            (norm_heatOp_le_one b lam (u (Fin.last (m + 1)))) (norm_nonneg _))
      exact (norm_mul_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Prefix factor preceding slot `j` in `rawHeatChainSlot b lam X u j M`. -/
public def rawHeatChainPrefix {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → (H →L[ℂ] H)) → (Fin (m + 1) → ℝ) → Fin (m + 1) → (H →L[ℂ] H)
  | 0, X, _, _ => X 0
  | m + 1, X, u, j =>
      Fin.lastCases
        (rawHeatChain b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) * X (Fin.last (m + 1)))
        (fun j' ↦ rawHeatChainPrefix b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j')
        j

/-- Suffix factor following slot `j` in `rawHeatChainSlot b lam X u j M`. -/
public def rawHeatChainSuffix {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → (H →L[ℂ] H)) → (Fin (m + 1) → ℝ) → Fin (m + 1) → (H →L[ℂ] H)
  | 0, _, _, _ => 1
  | m + 1, X, u, j =>
      Fin.lastCases
        1
        (fun j' ↦ rawHeatChainSuffix b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j' *
          (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))))
        j

/-- Prefix factor at a single-slot chain (`m = 0`). -/
@[simp] public theorem rawHeatChainPrefix_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) :
    rawHeatChainPrefix b lam X u j = X 0 := by
  simp [rawHeatChainPrefix]

/-- Prefix factor at the last slot `Fin.last (m + 1)`. -/
@[simp] public theorem rawHeatChainPrefix_last {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChainPrefix b lam X u (Fin.last (m + 1)) =
      rawHeatChain b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) * X (Fin.last (m + 1)) := by
  simp [rawHeatChainPrefix]

/-- Recursive step for `rawHeatChainPrefix` at `j.castSucc`. -/
@[simp] public theorem rawHeatChainPrefix_castSucc {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ)
    (j : Fin (m + 1)) :
    rawHeatChainPrefix b lam X u j.castSucc =
      rawHeatChainPrefix b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j := by
  simp [rawHeatChainPrefix]

/-- Suffix factor at a single-slot chain (`m = 0`). -/
@[simp] public theorem rawHeatChainSuffix_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) :
    rawHeatChainSuffix b lam X u j = 1 := by
  simp [rawHeatChainSuffix]

/-- Suffix factor at the last slot `Fin.last (m + 1)`. -/
@[simp] public theorem rawHeatChainSuffix_last {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChainSuffix b lam X u (Fin.last (m + 1)) = 1 := by
  simp [rawHeatChainSuffix]

/-- Recursive step for `rawHeatChainSuffix` at `j.castSucc`. -/
@[simp] public theorem rawHeatChainSuffix_castSucc {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ)
    (j : Fin (m + 1)) :
    rawHeatChainSuffix b lam X u j.castSucc =
      rawHeatChainSuffix b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j *
        (X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))) := by
  simp [rawHeatChainSuffix]

/-- Factorization `rawHeatChainSlot b lam X u j M = prefix * M * suffix`. -/
public theorem rawHeatChainSlot_eq_prefix_mul_suffix {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
      (M : H →L[ℂ] H),
      rawHeatChainSlot b lam X u j M =
        rawHeatChainPrefix b lam X u j * M * rawHeatChainSuffix b lam X u j
  | 0, X, u, j, M => by simp
  | m + 1, X, u, j, M => by
      refine Fin.lastCases ?_ ?_ j
      · simp [mul_assoc]
      · intro j'
        simp only [rawHeatChainSlot_castSucc, rawHeatChainPrefix_castSucc,
          rawHeatChainSuffix_castSucc,
          rawHeatChainSlot_eq_prefix_mul_suffix b lam _ _ j' M, mul_assoc]

/-- Operator-norm bound `‖rawHeatChainPrefix b lam X u j‖ ≤ ∏ i, if i ≤ j then ‖X i‖ else 1`. -/
public theorem norm_rawHeatChainPrefix_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)),
      ‖rawHeatChainPrefix b lam X u j‖ ≤
        ∏ i : Fin (m + 1), if i ≤ j then ‖X i‖ else 1
  | 0, X, u, j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj; simp
  | m + 1, X, u, j => by
      refine Fin.lastCases ?_ ?_ j
      · rw [rawHeatChainPrefix_last, Fin.prod_univ_castSucc]
        have hle : ∀ i : Fin (m + 2), i ≤ Fin.last (m + 1) := Fin.le_last
        simp only [hle, ↓reduceIte]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_rawHeatChain_le_prod b lam _ _) (norm_nonneg _))
      · intro j'
        rw [rawHeatChainPrefix_castSucc, Fin.prod_univ_castSucc]
        have hnot : ¬ Fin.last (m + 1) ≤ j'.castSucc := by
          intro h; exact absurd h (not_le.mpr (Fin.castSucc_lt_last j'))
        simp only [hnot, ↓reduceIte, mul_one, Fin.castSucc_le_castSucc_iff]
        exact norm_rawHeatChainPrefix_le b lam _ _ j'

/-- Operator-norm bound `‖rawHeatChainSuffix b lam X u j‖ ≤ ∏ i, if j < i then ‖X i‖ else 1`. -/
public theorem norm_rawHeatChainSuffix_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)),
      ‖rawHeatChainSuffix b lam X u j‖ ≤
        ∏ i : Fin (m + 1), if j < i then ‖X i‖ else 1
  | 0, X, u, j => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      rw [rawHeatChainSuffix_zero, Fin.prod_univ_one]
      simp only [lt_self_iff_false, ↓reduceIte]
      exact ContinuousLinearMap.norm_id_le
  | m + 1, X, u, j => by
      refine Fin.lastCases ?_ ?_ j
      · rw [rawHeatChainSuffix_last]
        have hnot : ∀ i : Fin (m + 2), ¬ Fin.last (m + 1) < i := fun i h ↦
          absurd h (not_lt.mpr (Fin.le_last i))
        simp only [hnot, ↓reduceIte, Finset.prod_const_one]
        exact ContinuousLinearMap.norm_id_le
      · intro j'
        rw [rawHeatChainSuffix_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
        have h1 := norm_rawHeatChainSuffix_le b lam (fun i ↦ X i.castSucc)
          (fun i ↦ u i.castSucc) j'
        have h2 : ‖X (Fin.last (m + 1)) * heatOp b lam (u (Fin.last (m + 1)))‖ ≤
            ‖X (Fin.last (m + 1))‖ :=
          (norm_mul_le _ _).trans (by
            simpa using mul_le_mul_of_nonneg_left
              (norm_heatOp_le_one b lam (u (Fin.last (m + 1)))) (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _)
          (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity))

/-- Product bound
`‖rawHeatChainPrefix b lam X u j‖ * ‖rawHeatChainSuffix b lam X u j‖ ≤ ∏ i, ‖X i‖`. -/
public theorem norm_prefix_mul_suffix_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    ‖rawHeatChainPrefix b lam X u j‖ * ‖rawHeatChainSuffix b lam X u j‖ ≤
      ∏ i : Fin (m + 1), ‖X i‖ := by
  have h1 := norm_rawHeatChainPrefix_le b lam X u j
  have h2 := norm_rawHeatChainSuffix_le b lam X u j
  have hprod : (∏ i : Fin (m + 1), if i ≤ j then ‖X i‖ else 1) *
      (∏ i : Fin (m + 1), if j < i then ‖X i‖ else 1) = ∏ i : Fin (m + 1), ‖X i‖ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i ≤ j
    · simp [hij, not_lt.mpr hij]
    · simp [hij, lt_of_not_ge hij]
  calc ‖rawHeatChainPrefix b lam X u j‖ * ‖rawHeatChainSuffix b lam X u j‖
      ≤ (∏ i : Fin (m + 1), if i ≤ j then ‖X i‖ else 1) *
          (∏ i : Fin (m + 1), if j < i then ‖X i‖ else 1) :=
        mul_le_mul h1 h2 (norm_nonneg _)
          (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity)
    _ = ∏ i : Fin (m + 1), ‖X i‖ := hprod

/-- Trace-class membership of `rawHeatChainSlot b lam X u j M` when `M` is trace class. -/
public theorem isTraceClass_rawHeatChainSlot {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    {M : H →L[ℂ] H} (hM : IsTraceClass M) :
    IsTraceClass (rawHeatChainSlot b lam X u j M) := by
  rw [rawHeatChainSlot_eq_prefix_mul_suffix]
  exact isTraceClass_mul_right (isTraceClass_mul_left _ hM) _

/-- Trace bound
`‖hilbertTrace (rawHeatChainSlot b lam X u j M)‖ ≤ (∏ i, ‖X i‖) * M.nuclearENorm.toReal`. -/
public theorem norm_hilbertTrace_rawHeatChainSlot_le {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {M : H →L[ℂ] H} (hM : IsTraceClass M) :
    ‖hilbertTrace (rawHeatChainSlot b lam X u j M)‖ ≤
      (∏ i : Fin (m + 1), ‖X i‖) * M.nuclearENorm.toReal := by
  rw [rawHeatChainSlot_eq_prefix_mul_suffix]
  have htc : IsTraceClass (rawHeatChainPrefix b lam X u j * M * rawHeatChainSuffix b lam X u j) :=
    isTraceClass_mul_right (isTraceClass_mul_left _ hM) _
  have h1 := (norm_hilbertTrace_le htc).trans
    (nuclearENorm_toReal_mul_le (rawHeatChainPrefix b lam X u j) M
      (rawHeatChainSuffix b lam X u j) hM)
  have h2 : ‖rawHeatChainPrefix b lam X u j‖ * M.nuclearENorm.toReal *
      ‖rawHeatChainSuffix b lam X u j‖ =
      (‖rawHeatChainPrefix b lam X u j‖ * ‖rawHeatChainSuffix b lam X u j‖) *
        M.nuclearENorm.toReal := by ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (norm_prefix_mul_suffix_le b lam X u j)
    ENNReal.toReal_nonneg)

/-- Replacing slot `j` with `M` is identical to updating `X j ↦ X j * M` and `u j ↦ 0`. -/
public theorem rawHeatChainSlot_eq_rawHeatChain_update {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1))
      (M : H →L[ℂ] H),
      rawHeatChainSlot b lam X u j M =
        rawHeatChain b lam (Function.update X j (X j * M)) (Function.update u j 0)
  | 0, X, u, j, M => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simp [rawHeatChain_zero, heatOp_zero]
  | m + 1, X, u, j, M => by
      refine Fin.lastCases ?_ ?_ j
      · rw [rawHeatChainSlot_last, rawHeatChain_succ]
        have hX : (fun i : Fin (m + 1) ↦ Function.update X (Fin.last (m + 1))
            (X (Fin.last (m + 1)) * M) i.castSucc) = fun i ↦ X i.castSucc :=
          funext fun i ↦ Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
        have hu : (fun i : Fin (m + 1) ↦ Function.update u (Fin.last (m + 1)) 0 i.castSucc) =
            fun i ↦ u i.castSucc :=
          funext fun i ↦ Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
        rw [hX, hu, Function.update_self, Function.update_self, heatOp_zero, mul_one]
      · intro j'
        rw [rawHeatChainSlot_castSucc, rawHeatChain_succ]
        have hX : (fun i : Fin (m + 1) ↦ Function.update X j'.castSucc
            (X j'.castSucc * M) i.castSucc) =
            Function.update (fun i : Fin (m + 1) ↦ X i.castSucc) j' (X j'.castSucc * M) := by
          funext i
          by_cases hij : i = j'
          · subst hij; simp
          · simp [hij, Fin.castSucc_inj]
        have hu : (fun i : Fin (m + 1) ↦ Function.update u j'.castSucc 0 i.castSucc) =
            Function.update (fun i : Fin (m + 1) ↦ u i.castSucc) j' 0 := by
          funext i
          by_cases hij : i = j'
          · subst hij; simp
          · simp [hij, Fin.castSucc_inj]
        have hne : Fin.last (m + 1) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
        rw [hX, hu, Function.update_of_ne hne, Function.update_of_ne hne,
          rawHeatChainSlot_eq_rawHeatChain_update b lam _ _ j' M]

/-- Head-tail decomposition of `rawHeatChainSlot` at slot `0`. -/
public theorem rawHeatChainSlot_zero_eq_head_mul_tail {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (M : H →L[ℂ] H),
      rawHeatChainSlot b lam X u 0 M =
        (X 0 * M) * rawHeatChain b lam (fun i ↦ X i.succ) (fun i ↦ u i.succ)
  | 0, X, u, M => by
      have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      rw [h0, rawHeatChainSlot_castSucc, rawHeatChainSlot_zero, rawHeatChain_zero]
      rfl
  | m + 1, X, u, M => by
      have h0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [h0, rawHeatChainSlot_castSucc,
        rawHeatChainSlot_zero_eq_head_mul_tail b lam (fun i ↦ X i.castSucc)
          (fun i ↦ u i.castSucc) M,
        rawHeatChain_succ, mul_assoc]
      rfl

/-- Head-tail decomposition of `rawHeatChainSlot` at slot `j.succ`. -/
public theorem rawHeatChainSlot_succ_eq_head_mul_tail {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (j : Fin (m + 1))
      (M : H →L[ℂ] H),
      rawHeatChainSlot b lam X u j.succ M =
        (X 0 * heatOp b lam (u 0)) *
          rawHeatChainSlot b lam (fun i ↦ X i.succ) (fun i ↦ u i.succ) j M
  | 0, X, u, j, M => by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h1, rawHeatChainSlot_last, rawHeatChain_zero, rawHeatChainSlot_zero]
      rfl
  | m + 1, X, u, j, M => by
      refine Fin.lastCases ?_ ?_ j
      · have h1 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
        rw [h1, rawHeatChainSlot_last, rawHeatChainSlot_last,
          rawHeatChain_eq_head_mul_tail b lam (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc),
          mul_assoc]
        rfl
      · intro j'
        have h1 : j'.castSucc.succ = j'.succ.castSucc := rfl
        rw [h1, rawHeatChainSlot_castSucc, rawHeatChainSlot_castSucc,
          rawHeatChainSlot_succ_eq_head_mul_tail b lam (fun i ↦ X i.castSucc)
            (fun i ↦ u i.castSucc) j' M,
          mul_assoc]
        rfl

/-- Cyclic invariance of `hilbertTrace (rawHeatChainSlot b lam X u j M)` under `finRotate`. -/
public theorem rawHeatChainSlot_hilbertTrace_finRotate {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {M : H →L[ℂ] H} (hM : IsTraceClass M) :
    hilbertTrace (rawHeatChainSlot b lam (fun i ↦ X (finRotate (m + 1) i))
        (fun i ↦ u (finRotate (m + 1) i)) ((finRotate (m + 1)).symm j) M) =
      hilbertTrace (rawHeatChainSlot b lam X u j M) := by
  cases m with
  | zero =>
      have h0 : finRotate 1 = Equiv.refl _ := by ext i; omega
      simp [h0]
  | succ m =>
      have hrot_succ : ∀ i : Fin (m + 1), finRotate (m + 2) i.castSucc = i.succ := fun i ↦
        Fin.ext (by simp)
      have hrot_last : finRotate (m + 2) (Fin.last (m + 1)) = 0 := by simp
      refine Fin.cases ?_ ?_ j
      · have hsym0 : (finRotate (m + 2)).symm 0 = Fin.last (m + 1) := by
          apply (finRotate (m + 2)).injective; simp
        rw [hsym0, rawHeatChainSlot_last, rawHeatChainSlot_zero_eq_head_mul_tail]
        have hX : (fun i : Fin (m + 1) ↦ X (finRotate (m + 2) i.castSucc)) =
            fun i ↦ X i.succ := funext fun i ↦ by rw [hrot_succ]
        have hu : (fun i : Fin (m + 1) ↦ u (finRotate (m + 2) i.castSucc)) =
            fun i ↦ u i.succ := funext fun i ↦ by rw [hrot_succ]
        rw [hX, hu, hrot_last]
        exact hilbertTrace_mul_comm _ (isTraceClass_mul_left (X 0) hM)
      · intro j'
        have hsym : (finRotate (m + 2)).symm j'.succ = j'.castSucc := by
          apply (finRotate (m + 2)).injective
          rw [Equiv.apply_symm_apply, hrot_succ j']
        rw [hsym, rawHeatChainSlot_castSucc, rawHeatChainSlot_succ_eq_head_mul_tail]
        have hX : (fun i : Fin (m + 1) ↦ X (finRotate (m + 2) i.castSucc)) =
            fun i ↦ X i.succ := funext fun i ↦ by rw [hrot_succ]
        have hu : (fun i : Fin (m + 1) ↦ u (finRotate (m + 2) i.castSucc)) =
            fun i ↦ u i.succ := funext fun i ↦ by rw [hrot_succ]
        rw [hX, hu, hrot_last]
        exact (hilbertTrace_mul_comm _ (isTraceClass_rawHeatChainSlot b lam _ _ j' hM)).symm

/-- Cyclic invariance of `hilbertTrace (rawHeatChainSlot b lam X u j M)` under `finRotate^k`. -/
public theorem rawHeatChainSlot_hilbertTrace_finRotate_pow {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) {M : H →L[ℂ] H} (hM : IsTraceClass M) (k : ℕ) :
    hilbertTrace (rawHeatChainSlot b lam
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        (fun i ↦ u ((finRotate (m + 1) ^ k : Equiv.Perm _) i))
        ((finRotate (m + 1) ^ k : Equiv.Perm _).symm j) M) =
      hilbertTrace (rawHeatChainSlot b lam X u j M) := by
  induction k with
  | zero =>
      have h1 : (1 : Equiv.Perm (Fin (m + 1))).symm j = j := rfl
      simp only [pow_zero, Equiv.Perm.one_apply, h1]
  | succ k ih =>
      set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ k
      have hstep : ∀ i : Fin (m + 1),
          (finRotate (m + 1) ^ (k + 1) : Equiv.Perm _) i = ρ (finRotate (m + 1) i) := fun i ↦ by
        rw [pow_succ, Equiv.Perm.mul_apply]
      have hsym : (finRotate (m + 1) ^ (k + 1) : Equiv.Perm _).symm j =
          (finRotate (m + 1)).symm (ρ.symm j) := by
        apply (finRotate (m + 1) ^ (k + 1) : Equiv.Perm _).injective
        rw [Equiv.apply_symm_apply, hstep, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hX : (fun i ↦ X ((finRotate (m + 1) ^ (k + 1) : Equiv.Perm _) i)) =
          fun i ↦ (fun r ↦ X (ρ r)) (finRotate (m + 1) i) := funext fun i ↦ by rw [hstep]
      have hu : (fun i ↦ u ((finRotate (m + 1) ^ (k + 1) : Equiv.Perm _) i)) =
          fun i ↦ (fun r ↦ u (ρ r)) (finRotate (m + 1) i) := funext fun i ↦ by rw [hstep]
      rw [hX, hu, hsym]
      exact (rawHeatChainSlot_hilbertTrace_finRotate b lam (fun r ↦ X (ρ r)) (fun r ↦ u (ρ r))
        (ρ.symm j) hM).trans ih

/-- Canonical prefix factor along `perturbDirac D V s`. -/
@[expose] public def rawHeatChainPrefixS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : H →L[ℂ] H :=
  rawHeatChainPrefix (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u j

/-- Canonical suffix factor along `perturbDirac D V s`. -/
@[expose] public def rawHeatChainSuffixS {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : H →L[ℂ] H :=
  rawHeatChainSuffix (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) X u j

/-- Parameterized prefix factor at a single-slot chain (`m = 0`). -/
@[simp] public theorem rawHeatChainPrefixS_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) :
    rawHeatChainPrefixS hD hcomp hV s X u j = X 0 :=
  rawHeatChainPrefix_zero _ _ X u j

/-- Parameterized prefix factor at the last slot `Fin.last (m + 1)`. -/
@[simp] public theorem rawHeatChainPrefixS_last {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChainPrefixS hD hcomp hV s X u (Fin.last (m + 1)) =
      rawHeatChainS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) *
        X (Fin.last (m + 1)) := by
  dsimp only [rawHeatChainPrefixS]
  rw [rawHeatChainPrefix_last, rawHeatChainS_def]

/-- Recursive step for `rawHeatChainPrefixS` at `j.castSucc`. -/
@[simp] public theorem rawHeatChainPrefixS_castSucc {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (j : Fin (m + 1)) :
    rawHeatChainPrefixS hD hcomp hV s X u j.castSucc =
      rawHeatChainPrefixS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j :=
  rawHeatChainPrefix_castSucc _ _ X u j

/-- Parameterized suffix factor at a single-slot chain (`m = 0`). -/
@[simp] public theorem rawHeatChainSuffixS_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (X : Fin 1 → (H →L[ℂ] H)) (u : Fin 1 → ℝ) (j : Fin 1) :
    rawHeatChainSuffixS hD hcomp hV s X u j = 1 :=
  rawHeatChainSuffix_zero _ _ X u j

/-- Parameterized suffix factor at the last slot `Fin.last (m + 1)`. -/
@[simp] public theorem rawHeatChainSuffixS_last {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) :
    rawHeatChainSuffixS hD hcomp hV s X u (Fin.last (m + 1)) = 1 :=
  rawHeatChainSuffix_last _ _ X u

/-- Recursive step for `rawHeatChainSuffixS` at `j.castSucc`. -/
@[simp] public theorem rawHeatChainSuffixS_castSucc {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 2) → (H →L[ℂ] H)) (u : Fin (m + 2) → ℝ) (j : Fin (m + 1)) :
    rawHeatChainSuffixS hD hcomp hV s X u j.castSucc =
      rawHeatChainSuffixS hD hcomp hV s (fun i ↦ X i.castSucc) (fun i ↦ u i.castSucc) j *
        (X (Fin.last (m + 1)) * heatS hD hcomp hV s (u (Fin.last (m + 1)))) := by
  dsimp only [rawHeatChainSuffixS]
  rw [rawHeatChainSuffix_castSucc, heatS_def]

/-- Factorization `rawHeatChainSlotS s X u j M = prefixS * M * suffixS` along `D + s V`. -/
public theorem rawHeatChainSlotS_eq_prefix_mul_suffix {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (M : H →L[ℂ] H) :
    rawHeatChainSlotS hD hcomp hV s X u j M =
      rawHeatChainPrefixS hD hcomp hV s X u j * M * rawHeatChainSuffixS hD hcomp hV s X u j := by
  rw [rawHeatChainSlotS_def]
  dsimp only [rawHeatChainPrefixS, rawHeatChainSuffixS]
  exact rawHeatChainSlot_eq_prefix_mul_suffix _ _ X u j M

/-! ### 2. Operator Continuity, Trace-Norm Continuity, and Uniform Trace Bounds -/

private lemma nuclearENorm_toReal_add_le {S T : H →L[ℂ] H}
    (hS : IsTraceClass S) (hT : IsTraceClass T) :
    (S + T).nuclearENorm.toReal ≤ S.nuclearENorm.toReal + T.nuclearENorm.toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨isTraceClass_nuclearENorm_ne_top hS,
      isTraceClass_nuclearENorm_ne_top hT⟩)
    (nuclearENorm_add_le S T)
  rwa [ENNReal.toReal_add (isTraceClass_nuclearENorm_ne_top hS)
    (isTraceClass_nuclearENorm_ne_top hT)] at h1

private lemma uniform_nuclearENorm_heatS_bound {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R)
    {u : ℝ} (hu : 0 < u) :
    let q₀ : ℝ := s₀ / 2 + 1
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (heatS hD hcomp hV s u) ∧
    (heatS hD hcomp hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp u * u ^ (-q₀) := by
  have hsR : |s / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact hs
  simpa only [heatS_def] using uniform_nuclearENorm_heatOp_perturbDirac hD b₀ lam₀ heig₀ hfin hs₀
    hsumm hsR _ _ (perturbDirac_scaled_spec hD hcomp hV hR.ne') hu

private lemma uniform_nuclearENorm_diracHeatS_bound {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R)
    {u : ℝ} (hu : 0 < u) :
    let q₁ : ℝ := s₀ / 2 + 1 + 1 / 2
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (diracHeatS hD hcomp hV s u) ∧
    (diracHeatS hD hcomp hV s u).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₁).factorial : ℝ)) * B * Real.exp u * u ^ (-q₁) := by
  have hsR : |s / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact hs
  simpa only [diracHeatS_def] using
    uniform_nuclearENorm_diracHeat_perturbDirac hD b₀ lam₀ heig₀ hfin hs₀ hsumm hsR _ _
      (perturbDirac_scaled_spec hD hcomp hV hR.ne') hu

/-- Joint operator-norm continuity of `(s, u) ↦ rawHeatChainS s X u` on `ℝ × {∀ i, 0 < u i}`. -/
public theorem continuousOn_rawHeatChainS_prod {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)),
      ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ rawHeatChainS hD hcomp hV p.1 X p.2)
        (Set.univ ×ˢ {u | ∀ i, 0 < u i})
  | 0, X => by
      have hH : ContinuousOn (fun p : ℝ × (Fin 1 → ℝ) ↦ heatS hD hcomp hV p.1 (p.2 0))
          (Set.univ ×ˢ {u : Fin 1 → ℝ | ∀ i, 0 < u i}) :=
        (continuousOn_heatS_prod hD hcomp hV).comp
          ((continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).continuousOn
            (s := Set.univ ×ˢ {u : Fin 1 → ℝ | ∀ i, 0 < u i}))
          fun p hp ↦ ⟨trivial, hp.2 0⟩
      exact ((continuousOn_const (c := X 0)).mul hH).congr fun p _ ↦ by
        dsimp only [Pi.mul_apply]; rw [rawHeatChainS_zero]
  | m + 1, X => by
      set S : Set (ℝ × (Fin (m + 2) → ℝ)) := Set.univ ×ˢ {u | ∀ i, 0 < u i}
      have ih := continuousOn_rawHeatChainS_prod hD hcomp hV (fun i : Fin (m + 1) ↦ X i.castSucc)
      have hproj : Continuous (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          (p.1, fun i : Fin (m + 1) ↦ p.2 i.castSucc)) :=
        continuous_fst.prodMk
          (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd)
      have hleft : ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          rawHeatChainS hD hcomp hV p.1 (fun i ↦ X i.castSucc) (fun i ↦ p.2 i.castSucc)) S :=
        ih.comp (hproj.continuousOn (s := S)) fun p hp ↦ ⟨trivial, fun i ↦ hp.2 i.castSucc⟩
      have hH : ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          heatS hD hcomp hV p.1 (p.2 (Fin.last (m + 1)))) S :=
        (continuousOn_heatS_prod hD hcomp hV).comp
          ((continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)).continuousOn (s := S))
          fun p hp ↦ ⟨trivial, hp.2 _⟩
      exact (hleft.mul ((continuousOn_const (c := X (Fin.last (m + 1)))).mul hH)).congr
        fun p _ ↦ by dsimp only [Pi.mul_apply]; rw [rawHeatChainS_succ]

/-- Joint operator-norm continuity of `(s, u) ↦ rawHeatChainPrefixS s X u j`. -/
public theorem continuousOn_rawHeatChainPrefixS_prod {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)),
      ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ rawHeatChainPrefixS hD hcomp hV p.1 X p.2 j)
        (Set.univ ×ˢ {u | ∀ i, 0 < u i})
  | 0, X, j => by
      exact (continuousOn_const (c := X 0)).congr fun p _ ↦ by
        dsimp only [rawHeatChainPrefixS]; rw [rawHeatChainPrefix_zero]
  | m + 1, X, j => by
      set S : Set (ℝ × (Fin (m + 2) → ℝ)) := Set.univ ×ˢ {u | ∀ i, 0 < u i}
      have hproj : Continuous (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
          (p.1, fun i : Fin (m + 1) ↦ p.2 i.castSucc)) :=
        continuous_fst.prodMk
          (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd)
      refine Fin.lastCases ?_ ?_ j
      · have hleft := (continuousOn_rawHeatChainS_prod hD hcomp hV
            (fun i : Fin (m + 1) ↦ X i.castSucc)).comp (hproj.continuousOn (s := S))
            fun p hp ↦ ⟨trivial, fun i ↦ hp.2 i.castSucc⟩
        exact (hleft.mul (continuousOn_const (c := X (Fin.last (m + 1))))).congr fun p _ ↦ by
          dsimp only [Function.comp_apply, Pi.mul_apply, rawHeatChainPrefixS]
          rw [rawHeatChainPrefix_last, rawHeatChainS_def]
      · intro j'
        have ih := (continuousOn_rawHeatChainPrefixS_prod hD hcomp hV
            (fun i : Fin (m + 1) ↦ X i.castSucc) j').comp (hproj.continuousOn (s := S))
            fun p hp ↦ ⟨trivial, fun i ↦ hp.2 i.castSucc⟩
        exact ih.congr fun p _ ↦ by
          dsimp only [Function.comp_apply, rawHeatChainPrefixS]
          rw [rawHeatChainPrefix_castSucc]

/-- Joint operator-norm continuity of `(s, u) ↦ rawHeatChainSuffixS s X u j`. -/
public theorem continuousOn_rawHeatChainSuffixS_prod {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)),
      ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ rawHeatChainSuffixS hD hcomp hV p.1 X p.2 j)
        (Set.univ ×ˢ {u | ∀ i, 0 < u i})
  | 0, X, j => by
      exact (continuousOn_const (c := (1 : H →L[ℂ] H))).congr fun p _ ↦ by
        dsimp only [rawHeatChainSuffixS]; rw [rawHeatChainSuffix_zero]
  | m + 1, X, j => by
      set S : Set (ℝ × (Fin (m + 2) → ℝ)) := Set.univ ×ˢ {u | ∀ i, 0 < u i}
      refine Fin.lastCases ?_ ?_ j
      · exact (continuousOn_const (c := (1 : H →L[ℂ] H))).congr fun p _ ↦ by
          dsimp only [rawHeatChainSuffixS]; rw [rawHeatChainSuffix_last]
      · intro j'
        have hproj : Continuous (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
            (p.1, fun i : Fin (m + 1) ↦ p.2 i.castSucc)) :=
          continuous_fst.prodMk
            (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd)
        have ih := (continuousOn_rawHeatChainSuffixS_prod hD hcomp hV
            (fun i : Fin (m + 1) ↦ X i.castSucc) j').comp (hproj.continuousOn (s := S))
            fun p hp ↦ ⟨trivial, fun i ↦ hp.2 i.castSucc⟩
        have hH : ContinuousOn (fun p : ℝ × (Fin (m + 2) → ℝ) ↦
            heatS hD hcomp hV p.1 (p.2 (Fin.last (m + 1)))) S :=
          (continuousOn_heatS_prod hD hcomp hV).comp
            ((continuous_fst.prodMk
              ((continuous_apply _).comp continuous_snd)).continuousOn (s := S))
            fun p hp ↦ ⟨trivial, hp.2 _⟩
        exact (ih.mul ((continuousOn_const (c := X (Fin.last (m + 1)))).mul hH)).congr
          fun p _ ↦ by
            dsimp only [Function.comp_apply, Pi.mul_apply, rawHeatChainSuffixS]
            rw [rawHeatChainSuffix_castSucc, heatS_def]

/-- Continuity of `x ↦ hilbertTrace (A x * T x * B x)` from operator-norm continuity of `A, B`
and trace-norm continuity of `T`. -/
public theorem continuousOn_hilbertTrace_mul_of_nuclear {X : Type*} [TopologicalSpace X] {S : Set X}
    {A B T : X → (H →L[ℂ] H)} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hT_tc : ∀ x ∈ S, IsTraceClass (T x))
    (hT_nuc : ∀ x₀ ∈ S, Tendsto (fun x ↦ (T x - T x₀).nuclearENorm.toReal) (𝓝[S] x₀) (𝓝 0)) :
    ContinuousOn (fun x ↦ hilbertTrace (A x * T x * B x)) S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x ↦ ‖A x - A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x‖ +
      ‖A x‖ * (T x - T x₀).nuclearENorm.toReal * ‖B x‖ +
      ‖A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x - B x₀‖) (𝓝[S] x₀) (𝓝 0) := by
    have hA0 : Tendsto (fun x ↦ ‖A x - A x₀‖) (𝓝[S] x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hA x₀ hx₀)
    have hB0 : Tendsto (fun x ↦ ‖B x - B x₀‖) (𝓝[S] x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hB x₀ hx₀)
    have hAn : Tendsto (fun x ↦ ‖A x‖) (𝓝[S] x₀) (𝓝 ‖A x₀‖) := (hA x₀ hx₀).norm
    have hBn : Tendsto (fun x ↦ ‖B x‖) (𝓝[S] x₀) (𝓝 ‖B x₀‖) := (hB x₀ hx₀).norm
    have ht1 : Tendsto (fun x ↦ ‖A x - A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x‖)
        (𝓝[S] x₀) (𝓝 (0 * (T x₀).nuclearENorm.toReal * ‖B x₀‖)) :=
      (hA0.mul tendsto_const_nhds).mul hBn
    have ht2 : Tendsto (fun x ↦ ‖A x‖ * (T x - T x₀).nuclearENorm.toReal * ‖B x‖)
        (𝓝[S] x₀) (𝓝 (‖A x₀‖ * 0 * ‖B x₀‖)) :=
      (hAn.mul (hT_nuc x₀ hx₀)).mul hBn
    have ht3 : Tendsto (fun x ↦ ‖A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x - B x₀‖)
        (𝓝[S] x₀) (𝓝 (‖A x₀‖ * (T x₀).nuclearENorm.toReal * 0)) :=
      tendsto_const_nhds.mul hB0
    simpa using (ht1.add ht2).add ht3
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with x hx
  have htcx : IsTraceClass (A x * T x * B x) :=
    isTraceClass_mul_right (isTraceClass_mul_left _ (hT_tc x hx)) _
  have htc0 : IsTraceClass (A x₀ * T x₀ * B x₀) :=
    isTraceClass_mul_right (isTraceClass_mul_left _ (hT_tc x₀ hx₀)) _
  rw [Real.norm_of_nonneg (norm_nonneg _), ← hilbertTrace_sub htcx htc0]
  have hsplit : A x * T x * B x - A x₀ * T x₀ * B x₀ =
      (A x - A x₀) * T x₀ * B x + A x * (T x - T x₀) * B x + A x₀ * T x₀ * (B x - B x₀) := by
    noncomm_ring
  have htc1 : IsTraceClass ((A x - A x₀) * T x₀ * B x) :=
    isTraceClass_mul_right (isTraceClass_mul_left _ (hT_tc x₀ hx₀)) _
  have htc2 : IsTraceClass (A x * (T x - T x₀) * B x) :=
    isTraceClass_mul_right (isTraceClass_mul_left _
      (isTraceClass_sub (hT_tc x hx) (hT_tc x₀ hx₀))) _
  have htc3 : IsTraceClass (A x₀ * T x₀ * (B x - B x₀)) :=
    isTraceClass_mul_right (isTraceClass_mul_left _ (hT_tc x₀ hx₀)) _
  have hbd : ∀ (L M R : H →L[ℂ] H), IsTraceClass M →
      ‖hilbertTrace (L * M * R)‖ ≤ ‖L‖ * M.nuclearENorm.toReal * ‖R‖ := fun L M R hM ↦
    (norm_hilbertTrace_le (isTraceClass_mul_right (isTraceClass_mul_left L hM) R)).trans
      (nuclearENorm_toReal_mul_le L M R hM)
  rw [hsplit, hilbertTrace_add (isTraceClass_add htc1 htc2) htc3, hilbertTrace_add htc1 htc2]
  calc ‖hilbertTrace ((A x - A x₀) * T x₀ * B x) + hilbertTrace (A x * (T x - T x₀) * B x) +
        hilbertTrace (A x₀ * T x₀ * (B x - B x₀))‖
      ≤ ‖hilbertTrace ((A x - A x₀) * T x₀ * B x)‖ + ‖hilbertTrace (A x * (T x - T x₀) * B x)‖ +
          ‖hilbertTrace (A x₀ * T x₀ * (B x - B x₀))‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖A x - A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x‖ +
          ‖A x‖ * (T x - T x₀).nuclearENorm.toReal * ‖B x‖ +
          ‖A x₀‖ * (T x₀).nuclearENorm.toReal * ‖B x - B x₀‖ :=
        add_le_add (add_le_add (hbd _ _ _ (hT_tc x₀ hx₀))
          (hbd _ _ _ (isTraceClass_sub (hT_tc x hx) (hT_tc x₀ hx₀)))) (hbd _ _ _ (hT_tc x₀ hx₀))

/-- Trace-norm continuity of `(s, u) ↦ heatS s u` on `ℝ × (0, ∞)`. -/
public theorem tendsto_nuclearENorm_heatS_sub {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Tendsto (fun p : ℝ × ℝ ↦
      (heatS hD hcomp hV p.1 p.2 - heatS hD hcomp hV p₀.1 p₀.2).nuclearENorm.toReal)
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] p₀) (𝓝 0) := by
  have hu₀ : 0 < p₀.2 := hp₀.2
  let R : ℝ := |p₀.1| + 1
  have hR_pos : 0 < R := by positivity
  have hs₀_le : |p₀.1| ≤ R := by dsimp [R]; linarith
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
  set C : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp ((p₀.2 + 1) / 2) *
      (p₀.2 / 4) ^ (-q₀) + (heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal
  have hB_nn : 0 ≤ B := by
    refine mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))
  have hcont_half : ContinuousOn (fun p : ℝ × ℝ ↦ heatS hD hcomp hV p.1 (p.2 / 2))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_heatS_prod hD hcomp hV).comp
      ((continuous_fst.prodMk (continuous_snd.div_const 2)).continuousOn
        (s := Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      fun p hp ↦ ⟨trivial, half_pos hp.2⟩
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      C * ‖heatS hD hcomp hV p.1 (p.2 / 2) - heatS hD hcomp hV p₀.1 (p₀.2 / 2)‖)
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] p₀) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcont_half p₀ hp₀))
  refine squeeze_zero_norm' ?_ hlim
  have hnhds : Set.Ioo (-R) R ×ˢ Set.Ioo (p₀.2 / 2) (p₀.2 + 1) ∈ 𝓝 p₀ := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le p₀.1])
        (by dsimp [R]; linarith [le_abs_self p₀.1]))
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with p hp hpu
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hp_s : |p.1| ≤ R := abs_le.mpr ⟨hpu.1.1.le, hpu.1.2.le⟩
  have hu2 : 0 < p.2 / 2 := half_pos hp.2
  have hu02 : 0 < p₀.2 / 2 := half_pos hu₀
  have hH1 :=
    uniform_nuclearENorm_heatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hR_pos hp_s hu2
  have hH0 :=
    uniform_nuclearENorm_heatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hR_pos hs₀_le hu02
  set Δ := heatS hD hcomp hV p.1 (p.2 / 2) - heatS hD hcomp hV p₀.1 (p₀.2 / 2)
  have hsplit : heatS hD hcomp hV p.1 p.2 - heatS hD hcomp hV p₀.1 p₀.2 =
      heatS hD hcomp hV p.1 (p.2 / 2) * Δ + Δ * heatS hD hcomp hV p₀.1 (p₀.2 / 2) := by
    have h1 : heatS hD hcomp hV p.1 (p.2 / 2) * heatS hD hcomp hV p.1 (p.2 / 2) =
        heatS hD hcomp hV p.1 p.2 := by
      rw [heatS_mul_heatS hD hcomp hV p.1 hu2.le hu2.le, add_halves]
    have h0 : heatS hD hcomp hV p₀.1 (p₀.2 / 2) * heatS hD hcomp hV p₀.1 (p₀.2 / 2) =
        heatS hD hcomp hV p₀.1 p₀.2 := by
      rw [heatS_mul_heatS hD hcomp hV p₀.1 hu02.le hu02.le, add_halves]
    dsimp [Δ]; rw [← h1, ← h0]; noncomm_ring
  have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ht1 : (heatS hD hcomp hV p.1 (p.2 / 2) * Δ).nuclearENorm.toReal ≤
      (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal * ‖Δ‖ := by
    have h := nuclearENorm_toReal_mul_le 1 (heatS hD hcomp hV p.1 (p.2 / 2)) Δ hH1.1
    rw [one_mul] at h
    have hnn := ENNReal.toReal_nonneg (a := (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm)
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1le hnn) (norm_nonneg Δ)).trans (by rw [one_mul]))
  have ht2 : (Δ * heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal ≤
      ‖Δ‖ * (heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal := by
    have h := nuclearENorm_toReal_mul_le Δ (heatS hD hcomp hV p₀.1 (p₀.2 / 2)) 1 hH0.1
    rw [mul_one] at h
    have hnn := ENNReal.toReal_nonneg (a := (heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm)
    exact h.trans ((mul_le_mul_of_nonneg_left h1le
      (mul_nonneg (norm_nonneg Δ) hnn)).trans (by rw [mul_one]))
  have hle_r : (heatS hD hcomp hV p.1 p.2 - heatS hD hcomp hV p₀.1 p₀.2).nuclearENorm.toReal ≤
      ((heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal +
        (heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal) * ‖Δ‖ := by
    rw [hsplit]
    have hadd := nuclearENorm_toReal_add_le
      (isTraceClass_mul_right hH1.1 Δ) (isTraceClass_mul_left Δ hH0.1)
    linarith
  have hH1_le : (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp ((p₀.2 + 1) / 2) * (p₀.2 / 4) ^ (-q₀) := by
    have hexp : Real.exp (p.2 / 2) ≤ Real.exp ((p₀.2 + 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hpu.2.2])
    have hrpow : (p.2 / 2) ^ (-q₀) ≤ (p₀.2 / 4) ^ (-q₀) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hpu.2.1]) (by dsimp [q₀]; linarith)
    refine hH1.2.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hrpow (by positivity)
      (by positivity)
  have hsum_le : (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal +
      (heatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal ≤ C := by dsimp [C]; linarith
  exact hle_r.trans (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

/-- Trace-norm continuity of `(s, u) ↦ diracHeatS s u` on `ℝ × (0, ∞)`. -/
public theorem tendsto_nuclearENorm_diracHeatS_sub {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Tendsto (fun p : ℝ × ℝ ↦
      (diracHeatS hD hcomp hV p.1 p.2 - diracHeatS hD hcomp hV p₀.1 p₀.2).nuclearENorm.toReal)
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] p₀) (𝓝 0) := by
  have hu₀ : 0 < p₀.2 := hp₀.2
  let R : ℝ := |p₀.1| + 1
  have hR_pos : 0 < R := by positivity
  have hs₀_le : |p₀.1| ≤ R := by dsimp [R]; linarith
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
  set C1 : ℝ := (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp ((p₀.2 + 1) / 2) *
      (p₀.2 / 4) ^ (-q₀)
  set C2 : ℝ := (diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm.toReal
  have hB_nn : 0 ≤ B := by
    refine mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))
  have hcont_H : ContinuousOn (fun p : ℝ × ℝ ↦ heatS hD hcomp hV p.1 (p.2 / 2))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_heatS_prod hD hcomp hV).comp
      ((continuous_fst.prodMk (continuous_snd.div_const 2)).continuousOn
        (s := Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      fun p hp ↦ ⟨trivial, half_pos hp.2⟩
  have hcont_DH : ContinuousOn (fun p : ℝ × ℝ ↦ diracHeatS hD hcomp hV p.1 (p.2 / 2))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_diracHeatS_prod hD hcomp hV).comp
      ((continuous_fst.prodMk (continuous_snd.div_const 2)).continuousOn
        (s := Set.univ ×ˢ Set.Ioi (0 : ℝ)))
      fun p hp ↦ ⟨trivial, half_pos hp.2⟩
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      ‖diracHeatS hD hcomp hV p.1 (p.2 / 2) - diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2)‖ * C1 +
      C2 * ‖heatS hD hcomp hV p.1 (p.2 / 2) - heatS hD hcomp hV p₀.1 (p₀.2 / 2)‖)
      (𝓝[Set.univ ×ˢ Set.Ioi (0 : ℝ)] p₀) (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hcont_DH p₀ hp₀)).mul
      (tendsto_const_nhds (x := C1))
    have h2 := (tendsto_const_nhds (x := C2)).mul
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcont_H p₀ hp₀))
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  have hnhds : Set.Ioo (-R) R ×ˢ Set.Ioo (p₀.2 / 2) (p₀.2 + 1) ∈ 𝓝 p₀ := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le p₀.1])
        (by dsimp [R]; linarith [le_abs_self p₀.1]))
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with p hp hpu
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hp_s : |p.1| ≤ R := abs_le.mpr ⟨hpu.1.1.le, hpu.1.2.le⟩
  have hu2 : 0 < p.2 / 2 := half_pos hp.2
  have hu02 : 0 < p₀.2 / 2 := half_pos hu₀
  have hH1 :=
    uniform_nuclearENorm_heatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hR_pos hp_s hu2
  have hDH0 :=
    uniform_nuclearENorm_diracHeatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hR_pos
      hs₀_le hu02
  set ΔDH := diracHeatS hD hcomp hV p.1 (p.2 / 2) - diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2)
  set ΔH := heatS hD hcomp hV p.1 (p.2 / 2) - heatS hD hcomp hV p₀.1 (p₀.2 / 2)
  have hsplit : diracHeatS hD hcomp hV p.1 p.2 - diracHeatS hD hcomp hV p₀.1 p₀.2 =
      ΔDH * heatS hD hcomp hV p.1 (p.2 / 2) + diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2) * ΔH := by
    have h1 : diracHeatS hD hcomp hV p.1 (p.2 / 2) * heatS hD hcomp hV p.1 (p.2 / 2) =
        diracHeatS hD hcomp hV p.1 p.2 := by
      rw [diracHeatS_mul_heatS hD hcomp hV p.1 hu2 hu2.le, add_halves]
    have h0 : diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2) * heatS hD hcomp hV p₀.1 (p₀.2 / 2) =
        diracHeatS hD hcomp hV p₀.1 p₀.2 := by
      rw [diracHeatS_mul_heatS hD hcomp hV p₀.1 hu02 hu02.le, add_halves]
    dsimp [ΔDH, ΔH]; rw [← h1, ← h0]; noncomm_ring
  have h1le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have ht1 : (ΔDH * heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal ≤
      ‖ΔDH‖ * (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal := by
    have h := nuclearENorm_toReal_mul_le ΔDH (heatS hD hcomp hV p.1 (p.2 / 2)) 1 hH1.1
    rw [mul_one] at h
    have hnn := ENNReal.toReal_nonneg (a := (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm)
    exact h.trans ((mul_le_mul_of_nonneg_left h1le
      (mul_nonneg (norm_nonneg ΔDH) hnn)).trans (by rw [mul_one]))
  have ht2 : (diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2) * ΔH).nuclearENorm.toReal ≤ C2 * ‖ΔH‖ := by
    have h := nuclearENorm_toReal_mul_le 1 (diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2)) ΔH hDH0.1
    rw [one_mul] at h
    have hnn := ENNReal.toReal_nonneg (a := (diracHeatS hD hcomp hV p₀.1 (p₀.2 / 2)).nuclearENorm)
    dsimp [C2]
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1le hnn) (norm_nonneg ΔH)).trans (by rw [one_mul]))
  have hle_r : (diracHeatS hD hcomp hV p.1 p.2 -
      diracHeatS hD hcomp hV p₀.1 p₀.2).nuclearENorm.toReal ≤
      ‖ΔDH‖ * (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal + C2 * ‖ΔH‖ := by
    rw [hsplit]
    have hadd := nuclearENorm_toReal_add_le
      (isTraceClass_mul_left ΔDH hH1.1) (isTraceClass_mul_right hDH0.1 ΔH)
    linarith
  have hH1_le : (heatS hD hcomp hV p.1 (p.2 / 2)).nuclearENorm.toReal ≤ C1 := by
    have hexp : Real.exp (p.2 / 2) ≤ Real.exp ((p₀.2 + 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hpu.2.2])
    have hrpow : (p.2 / 2) ^ (-q₀) ≤ (p₀.2 / 4) ^ (-q₀) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hpu.2.1]) (by dsimp [q₀]; linarith)
    refine hH1.2.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hrpow (by positivity)
      (by positivity)
  have hm := mul_le_mul_of_nonneg_left hH1_le (norm_nonneg ΔDH)
  linarith

/-- Joint continuity of `(s, u) ↦ hilbertTrace (rawHeatChainS s X u)` on
`ℝ × {∀ i, 0 < u i}`. -/
public theorem continuousOn_hilbertTrace_rawHeatChainS {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) :
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      hilbertTrace (rawHeatChainS hD hcomp hV p.1 X p.2))
      (Set.univ ×ˢ {u | ∀ i, 0 < u i}) := by
  set S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.univ ×ˢ {u | ∀ i, 0 < u i}
  have hA := continuousOn_rawHeatChainPrefixS_prod hD hcomp hV X 0
  have hB := continuousOn_rawHeatChainSuffixS_prod hD hcomp hV X 0
  have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (p.1, p.2 0)) :=
    continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
  have hc := continuousOn_hilbertTrace_mul_of_nuclear hA hB
    (T := fun p ↦ heatS hD hcomp hV p.1 (p.2 0))
    (fun p hp ↦ (uniform_nuclearENorm_heatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (R := |p.1| + 1) (by positivity) (by linarith) (hp.2 0)).1)
    (fun p₀ hp₀ ↦ by
      have hp₀' : (p₀.1, p₀.2 0) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, hp₀.2 0⟩
      exact (tendsto_nuclearENorm_heatS_sub hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hp₀').comp
        (hmap.continuousWithinAt.tendsto_nhdsWithin fun p (hp : p ∈ S) ↦ ⟨trivial, hp.2 0⟩))
  exact hc.congr fun p _ ↦ by
    dsimp only
    rw [← rawHeatChainSlotS_eq_prefix_mul_suffix, rawHeatChainSlotS_heatS]

/-- Joint continuity of `(s, u) ↦ hilbertTrace (rawHeatChainSlotS s X u j (diracHeatS s (u j)))`
on `ℝ × {∀ i, 0 < u i}`. -/
public theorem continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    (j : Fin (m + 1)) :
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      hilbertTrace (rawHeatChainSlotS hD hcomp hV p.1 X p.2 j
        (diracHeatS hD hcomp hV p.1 (p.2 j))))
      (Set.univ ×ˢ {u | ∀ i, 0 < u i}) := by
  set S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.univ ×ˢ {u | ∀ i, 0 < u i}
  have hA := continuousOn_rawHeatChainPrefixS_prod hD hcomp hV X j
  have hB := continuousOn_rawHeatChainSuffixS_prod hD hcomp hV X j
  have hmap : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (p.1, p.2 j)) :=
    continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
  have hc := continuousOn_hilbertTrace_mul_of_nuclear hA hB
    (T := fun p ↦ diracHeatS hD hcomp hV p.1 (p.2 j))
    (fun p hp ↦ (uniform_nuclearENorm_diracHeatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (R := |p.1| + 1) (by positivity) (by linarith) (hp.2 j)).1)
    (fun p₀ hp₀ ↦ by
      have hp₀' : (p₀.1, p₀.2 j) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := ⟨trivial, hp₀.2 j⟩
      exact (tendsto_nuclearENorm_diracHeatS_sub hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hp₀').comp
        (hmap.continuousWithinAt.tendsto_nhdsWithin fun p (hp : p ∈ S) ↦ ⟨trivial, hp.2 j⟩))
  exact hc.congr fun p _ ↦ by
    dsimp only
    rw [← rawHeatChainSlotS_eq_prefix_mul_suffix]

/-- Uniform trace bound for `rawHeatChainS s X u` on `|s| ≤ R` (`R > 0`), `u ≥ 0`, `∑ u > 0`. -/
public theorem norm_hilbertTrace_rawHeatChainS_le {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hsum : 0 < ∑ i, u i) :
    let q₀ : ℝ := s₀ / 2 + 1
    let B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
      (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
        ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
    IsTraceClass (rawHeatChainS hD hcomp hV s X u) ∧
    ‖hilbertTrace (rawHeatChainS hD hcomp hV s X u)‖ ≤
      (∏ i : Fin (m + 1), ‖X i‖) * ((1 + ((Nat.ceil q₀).factorial : ℝ)) * B *
        Real.exp (∑ i, u i) * ((∑ i, u i) / ((m + 1 : ℕ) : ℝ)) ^ (-q₀)) := by
  have hex : ∃ i₀ : Fin (m + 1), (∑ i, u i) / ((m + 1 : ℕ) : ℝ) ≤ u i₀ := by
    by_contra h
    push Not at h
    have hlt : ∑ i : Fin (m + 1), u i <
        ∑ _ : Fin (m + 1), (∑ i, u i) / ((m + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_pos : 0 < u i₀ := lt_of_lt_of_le (div_pos hsum (by positivity)) hi₀
  have hi₀_le : u i₀ ≤ ∑ i, u i :=
    Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ i₀)
  have hH := uniform_nuclearENorm_heatS_bound hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hR hs hi₀_pos
  have heq : rawHeatChainS hD hcomp hV s X u =
      rawHeatChainSlotS hD hcomp hV s X u i₀ (heatS hD hcomp hV s (u i₀)) :=
    (rawHeatChainSlotS_heatS hD hcomp hV s X u i₀).symm
  refine ⟨by rw [heq, rawHeatChainSlotS_def]
             exact isTraceClass_rawHeatChainSlot _ _ X u i₀ hH.1, ?_⟩
  rw [heq, rawHeatChainSlotS_def]
  have h1 := norm_hilbertTrace_rawHeatChainSlot_le (perturbBasis hD hcomp hV s)
    (perturbEig hD hcomp hV s) X u i₀ hH.1
  set q₀ : ℝ := s₀ / 2 + 1
  set B : ℝ := 2 * ((hfin.toFinset.card : ℝ) +
    (∑' k : κ, if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)) *
      ((2 + 2 * ‖R • V‖ ^ 2) * 2) ^ (s₀ / 2))
  have hB_nn : 0 ≤ B := by
    refine mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (tsum_nonneg fun k ↦ by split_ifs <;> positivity) (by positivity)))
  have h2 : (heatS hD hcomp hV s (u i₀)).nuclearENorm.toReal ≤
      (1 + ((Nat.ceil q₀).factorial : ℝ)) * B * Real.exp (∑ i, u i) *
        ((∑ i, u i) / ((m + 1 : ℕ) : ℝ)) ^ (-q₀) := by
    refine hH.2.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi₀_le) (by positivity))
      (Real.rpow_le_rpow_of_nonpos (div_pos hsum (by positivity)) hi₀ (by dsimp [q₀]; linarith))
      (by positivity) (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

end ChainFactor

end PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
end
