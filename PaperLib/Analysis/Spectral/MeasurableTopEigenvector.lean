/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CourantFischerPerturbation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.Bases
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Borel-Measurable Top Eigenvector Selection and Perturbation

Deterministic Borel-measurable orthonormal top eigenvector selection for compact self-adjoint
operators on separable real Hilbert spaces, spectral-contraction convergence onto eigenspaces,
`(2√2 / δ_j) ‖A - B‖` perturbation bounds against both arbitrary unit target eigenvectors and
measurable target selections, Borel measurability along continuous operator families, and a
two-dimensional non-vacuity witness, all proved under standard Lean axioms.

## Main declarations

- **Borel-measurable top eigenvector selection and perturbation** (`ContinuousLinearMap`):
  `measurableTopEigenvector`, `norm_measurableTopEigenvector_le_one`,
  `norm_measurableTopEigenvector_eq_one`, `apply_measurableTopEigenvector_eq_smul`,
  `inner_measurableTopEigenvector_eq_zero`,
  `norm_sign_smul_measurableTopEigenvector_sub_eigenvector_le`,
  `norm_measurableTopEigenvector_sub_sign_smul_eigenvector_le`,
  `norm_sign_smul_measurableTopEigenvector_sub_le`,
  `norm_measurableTopEigenvector_sub_sign_smul_le`,
  `measurable_comp_measurableTopEigenvector`, `measurable_measurableTopEigenvector`.
- **Concrete non-vacuity witness** (`ContinuousLinearMap`):
  `measurableTopEigenvector_diag_fin2_witness`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace MeasureTheory
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. Borel-Measurable Top Eigenvectors on Separable Hilbert Spaces -/

section MeasurableTopEigenvector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SecondCountableTopology H]

private abbrev rayleighBallSup (A : H →L[ℝ] H) (W : Submodule ℝ H) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ Wᗮ, ‖x‖ ≤ 1 ∧ q = ⟪A x, x⟫_ℝ}

private def eigContraction (A : H →L[ℝ] H) (j : ℕ) : H →L[ℝ] H :=
  let D := A - A.variationalEigenvalue j • ContinuousLinearMap.id ℝ H
  ContinuousLinearMap.id ℝ H -
    (4 * (‖A‖ ^ 2 + (A.variationalEigenvalue j) ^ 2) + 1)⁻¹ • (D * D)

omit [SecondCountableTopology H] in
private theorem continuous_eigContraction (j : ℕ) :
    Continuous (fun A : H →L[ℝ] H ↦ eigContraction A j) := by
  have hD : Continuous (fun A : H →L[ℝ] H ↦
      A - A.variationalEigenvalue j • ContinuousLinearMap.id ℝ H) :=
    continuous_id.sub ((continuous_topEigenvalue j).smul continuous_const)
  have hden : Continuous (fun A : H →L[ℝ] H ↦
      4 * (‖A‖ ^ 2 + (A.variationalEigenvalue j) ^ 2) + 1) :=
    (continuous_const.mul ((continuous_norm.pow 2).add
      ((continuous_topEigenvalue j).pow 2))).add continuous_const
  have hc : Continuous (fun A : H →L[ℝ] H ↦
      (4 * (‖A‖ ^ 2 + (A.variationalEigenvalue j) ^ 2) + 1)⁻¹) :=
    hden.inv₀ fun A ↦ by positivity
  exact continuous_const.sub (hc.smul (hD.mul hD))

private def IsCauchySeqNat (s : ℕ → H) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (s m) (s n) ≤ 1 / ((k : ℝ) + 1)

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in
private theorem isCauchySeqNat_of_tendsto {s : ℕ → H} {z : H} (hs : Tendsto s atTop (𝓝 z)) :
    IsCauchySeqNat s := fun k ↦ by
  have hpos : (0 : ℝ) < (1 / ((k : ℝ) + 1)) / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs _ hpos
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  calc dist (s m) (s n) ≤ dist (s m) z + dist z (s n) := dist_triangle _ _ _
    _ = dist (s m) z + dist (s n) z := by rw [dist_comm z (s n)]
    _ ≤ (1 / ((k : ℝ) + 1)) / 2 + (1 / ((k : ℝ) + 1)) / 2 := add_le_add hm'.le hn'.le
    _ = 1 / ((k : ℝ) + 1) := by ring

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in
private theorem cauchySeq_of_isCauchySeqNat {s : ℕ → H} (hs : IsCauchySeqNat s) :
    CauchySeq s := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hs k
  exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans_lt hk⟩

private def firstLargeTerm (w : ℕ → H) (m : ℕ) : H :=
  @ite H ((∀ r < m, ‖w r‖ ≤ 1 / 2) ∧ 1 / 2 < ‖w m‖) (Classical.propDecidable _)
    (‖w m‖⁻¹ • w m) 0

private def firstLargeUnit (w : ℕ → H) : H :=
  ∑' m : ℕ, firstLargeTerm w m

omit [SecondCountableTopology H] in
private theorem firstLargeTerm_eq_zero_of_ne {w : ℕ → H} {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂)
    (h₁ : (∀ r < m₁, ‖w r‖ ≤ 1 / 2) ∧ 1 / 2 < ‖w m₁‖) :
    firstLargeTerm w m₂ = 0 := by
  classical
  unfold firstLargeTerm
  rw [ite_eq_right]
  intro h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [h₂.1 m₁ hlt, h₁.2]
  · linarith [h₁.1 m₂ hgt, h₂.2]

omit [SecondCountableTopology H] in
private theorem summable_firstLargeTerm (w : ℕ → H) :
    Summable (firstLargeTerm w) := by
  classical
  by_cases hex : ∃ m, (∀ r < m, ‖w r‖ ≤ 1 / 2) ∧ 1 / 2 < ‖w m‖
  · obtain ⟨m₀, hm₀⟩ := hex
    exact summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦
      firstLargeTerm_eq_zero_of_ne (Ne.symm (Finset.notMem_singleton.1 hm)) hm₀
  · have hzero : firstLargeTerm w = 0 := by
      ext m
      unfold firstLargeTerm
      simp only [Pi.zero_apply]
      split_ifs with hm
      · exact (hex ⟨m, hm⟩).elim
      · rfl
    rw [hzero]
    exact summable_zero

omit [SecondCountableTopology H] in
private theorem firstLargeUnit_eq_of_exists {w : ℕ → H}
    (hex : ∃ m, 1 / 2 < ‖w m‖) :
    ∃ m₀ : ℕ, 1 / 2 < ‖w m₀‖ ∧ firstLargeUnit w = ‖w m₀‖⁻¹ • w m₀ := by
  classical
  let m₀ := Nat.find hex
  have hm₀_gt : 1 / 2 < ‖w m₀‖ := Nat.find_spec hex
  have hm₀_min : ∀ r < m₀, ‖w r‖ ≤ 1 / 2 := fun r hr ↦ not_lt.1 (Nat.find_min hex hr)
  have hm₀ : (∀ r < m₀, ‖w r‖ ≤ 1 / 2) ∧ 1 / 2 < ‖w m₀‖ := ⟨hm₀_min, hm₀_gt⟩
  refine ⟨m₀, hm₀_gt, ?_⟩
  rw [firstLargeUnit, tsum_eq_single m₀ fun m hm ↦ firstLargeTerm_eq_zero_of_ne hm.symm hm₀]
  unfold firstLargeTerm
  split_ifs with hnot
  · rfl
  · exact (hnot hm₀).elim

omit [SecondCountableTopology H] in
private theorem norm_firstLargeUnit_le_one (w : ℕ → H) :
    ‖firstLargeUnit w‖ ≤ 1 := by
  classical
  by_cases hex : ∃ m, 1 / 2 < ‖w m‖
  · obtain ⟨m₀, hm₀, heq⟩ := firstLargeUnit_eq_of_exists hex
    have hne : ‖w m₀‖ ≠ 0 := by linarith
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
  · have hzero : ∀ m, firstLargeTerm w m = 0 := fun m ↦ by
      unfold firstLargeTerm
      split_ifs with hm
      · exact (hex ⟨m, hm.2⟩).elim
      · rfl
    simp [firstLargeUnit, hzero]

private def guardedContractionLim (A : H →L[ℝ] H) (j : ℕ) (prev : Fin j → H) (m : ℕ) : H :=
  let orth := TopologicalSpace.denseSeq H m -
    ∑ k : Fin j, ⟪prev k, TopologicalSpace.denseSeq H m⟫_ℝ • prev k
  let seq : ℕ → H := fun n ↦ ((eigContraction A j) ^ n) orth
  let seq' : ℕ → H := fun n ↦
    @ite H (IsCauchySeqNat seq) (Classical.propDecidable _) (seq n) 0
  limUnder atTop seq'

/-- **Borel-measurable Courant–Fischer `j`-th top eigenvector** on a separable Hilbert space `H`:
constructed deterministically from `TopologicalSpace.denseSeq H` by orthogonalizing against
earlier eigenvectors, iterating the spectral contraction `I - c (A - λ_j I)^2`, guarding Cauchy
convergence via `limUnder`, and normalizing the first sequence index exceeding norm `1 / 2`. -/
def measurableTopEigenvector (A : H →L[ℝ] H) : ℕ → H :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦
    firstLargeUnit (guardedContractionLim A n (fun k : Fin n ↦ ih k.1 k.2))

private theorem measurableTopEigenvector_eq_rec (A : H →L[ℝ] H) (j : ℕ) :
    A.measurableTopEigenvector j =
      firstLargeUnit
        (guardedContractionLim A j (fun k : Fin j ↦ A.measurableTopEigenvector k.1)) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf _ j

/-- Every `measurableTopEigenvector` has norm at most `1`. -/
theorem norm_measurableTopEigenvector_le_one (A : H →L[ℝ] H) (j : ℕ) :
    ‖A.measurableTopEigenvector j‖ ≤ 1 := by
  rw [measurableTopEigenvector_eq_rec]
  exact norm_firstLargeUnit_le_one _

variable [CompleteSpace H]

omit [SecondCountableTopology H] [CompleteSpace H] in
private theorem eigContraction_pow_apply_eigenbasis {ι : Type*} {A : H →L[ℝ] H}
    (b : HilbertBasis ι ℝ H) {nu : ι → ℝ} (hb : ∀ i, A (b i) = nu i • b i)
    (j : ℕ) (i : ι) (n : ℕ) :
    let c := (4 * (‖A‖ ^ 2 + (A.variationalEigenvalue j) ^ 2) + 1)⁻¹
    ((eigContraction A j) ^ n) (b i) =
      (1 - c * (nu i - A.variationalEigenvalue j) ^ 2) ^ n • b i := by
  intro c
  have h1 : eigContraction A j (b i) = (1 - c * (nu i - A.variationalEigenvalue j) ^ 2) • b i := by
    let D := A - A.variationalEigenvalue j • ContinuousLinearMap.id ℝ H
    have hD : D (b i) = (nu i - A.variationalEigenvalue j) • b i := by
      simp [D, sub_apply, hb i, sub_smul]
    have hDD : (D * D) (b i) = (nu i - A.variationalEigenvalue j) ^ 2 • b i := by
      change (D.comp D) (b i) = _
      rw [comp_apply, hD, map_smul, hD, smul_smul, sq]
    change (ContinuousLinearMap.id ℝ H - c • (D * D)) (b i) = _
    rw [sub_apply, id_apply, smul_apply, hDD, smul_smul, sub_smul, one_smul]
  induction n with
  | zero => simp
  | succ m ih =>
    have hmul : ((eigContraction A j) ^ (m + 1)) (b i) =
        (eigContraction A j) (((eigContraction A j) ^ m) (b i)) := by
      rw [pow_succ']
      rfl
    rw [hmul, ih, map_smul, h1, smul_smul, ← pow_succ]

omit [SecondCountableTopology H] in
private theorem exists_eigenspace_proj_tendsto_eigContraction {A : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A) {j : ℕ}
    (hpos : 0 < A.variationalEigenvalue j) :
    ∃ P : H →ₗ[ℝ] H,
      (∀ y, Tendsto (fun n ↦ ((eigContraction A j) ^ n) y) atTop (𝓝 (P y))) ∧
      (∀ y, ‖P y‖ ≤ ‖y‖) ∧
      (∀ y, A (P y) = A.variationalEigenvalue j • P y) ∧
      (∀ u, A u = A.variationalEigenvalue j • u → P u = u) := by
  classical
  set lam := A.variationalEigenvalue j
  set c := (4 * (‖A‖ ^ 2 + lam ^ 2) + 1)⁻¹
  have hc_pos : 0 < c := by positivity
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hAc hAsa.isSymmetric
  have hb : ∀ i : s, A (b i) = nu i • b i := fun i ↦ by
    rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_le : ∀ i : s, |nu i| ≤ ‖A‖ := fun i ↦ by
    have h1 := A.le_opNorm (b i)
    rw [hb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1
  let q : s → ℝ := fun i ↦ 1 - c * (nu i - lam) ^ 2
  have hq_nn : ∀ i : s, 0 ≤ q i := fun i ↦ by
    have hsq1 : (nu i) ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [← sq_abs (nu i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hnu_le i) 2
    have hsq2 : (nu i - lam) ^ 2 ≤ 4 * (‖A‖ ^ 2 + lam ^ 2) + 1 := by
      nlinarith [sq_nonneg (nu i + lam), sq_nonneg ‖A‖, sq_nonneg lam]
    have hle1 : c * (nu i - lam) ^ 2 ≤ 1 := by
      have hd : 0 < 4 * (‖A‖ ^ 2 + lam ^ 2) + 1 := by positivity
      calc c * (nu i - lam) ^ 2
          ≤ (4 * (‖A‖ ^ 2 + lam ^ 2) + 1)⁻¹ * (4 * (‖A‖ ^ 2 + lam ^ 2) + 1) :=
            mul_le_mul_of_nonneg_left hsq2 hc_pos.le
        _ = 1 := inv_mul_cancel₀ hd.ne'
    linarith
  have htend0 : Tendsto (fun i : s ↦ |nu i|) cofinite (𝓝 0) := by
    have hnorm := b.orthonormal.tendsto_norm_apply_cofinite hAc
    refine hnorm.congr fun i ↦ ?_
    rw [hb i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
  have hfinF : {i : s | lam / 2 ≤ |nu i|}.Finite := by
    exact (htend0 (Iio_mem_nhds (by linarith))).subset fun i hi ↦ not_lt.2 hi
  let F₀ : Finset s := hfinF.toFinset
  let E : Finset s := F₀.filter fun i ↦ nu i = lam
  let F' : Finset s := F₀.filter fun i ↦ nu i ≠ lam
  have hmemE : ∀ i : s, i ∈ E ↔ nu i = lam := fun i ↦ by
    simp only [E, Finset.mem_filter, F₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [h, abs_of_pos hpos]; linarith
  let r₁ : ℝ := 1 - c * (lam / 2) ^ 2
  let r₂ : ℝ := if h : F'.Nonempty then F'.sup' h q else 0
  let ρ : ℝ := max r₁ r₂
  have hr₂_nn : 0 ≤ r₂ := by
    dsimp only [r₂]
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      exact (hq_nn i₀).trans (Finset.le_sup' q hi₀)
    · exact le_rfl
  have hρ_nn : 0 ≤ ρ := le_max_of_le_right hr₂_nn
  have hρ_lt_one : ρ < 1 := by
    refine max_lt ?_ ?_
    · have hpos_term : 0 < c * (lam / 2) ^ 2 := by positivity
      dsimp only [r₁]; linarith
    · dsimp only [r₂]
      split_ifs with h
      · refine (Finset.sup'_lt_iff h).2 fun i hi ↦ ?_
        have hne : nu i ≠ lam := (Finset.mem_filter.1 hi).2
        have hsq_pos : 0 < (nu i - lam) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
        have hprod_pos : 0 < c * (nu i - lam) ^ 2 := mul_pos hc_pos hsq_pos
        dsimp only [q]
        linarith
      · exact zero_lt_one
  have hq_le_ρ : ∀ i : s, i ∉ E → q i ≤ ρ := fun i hiE ↦ by
    have hne : nu i ≠ lam := fun h ↦ hiE ((hmemE i).2 h)
    by_cases hiF : i ∈ F₀
    · have hiF' : i ∈ F' := Finset.mem_filter.2 ⟨hiF, hne⟩
      have hneF' : F'.Nonempty := ⟨i, hiF'⟩
      have hle_r₂ : q i ≤ r₂ := by
        dsimp only [r₂]
        split_ifs
        exact Finset.le_sup' q hiF'
      exact hle_r₂.trans (le_max_right _ _)
    · have hlt : |nu i| < lam / 2 :=
        not_le.1 fun hle ↦ hiF ((Set.Finite.mem_toFinset hfinF).2 hle)
      have hdiff : lam / 2 ≤ |nu i - lam| := by
        have h1 := abs_lt.1 hlt
        rw [abs_sub_comm]
        exact (le_abs_self (lam - nu i)).trans' (by linarith)
      have hsq : (lam / 2) ^ 2 ≤ (nu i - lam) ^ 2 := by
        rw [← sq_abs (nu i - lam)]
        exact pow_le_pow_left₀ (by positivity) hdiff 2
      have hle_r₁ : q i ≤ r₁ := by
        dsimp only [q, r₁]
        linarith [mul_le_mul_of_nonneg_left hsq hc_pos.le]
      exact hle_r₁.trans (le_max_left _ _)
  let P : H →ₗ[ℝ] H :=
    ∑ i ∈ E, (LinearMap.id.smulRight (b i)).comp (innerSL ℝ (b i)).toLinearMap
  have hP_apply : ∀ y : H, P y = ∑ i ∈ E, ⟪b i, y⟫_ℝ • b i := fun y ↦ by
    simp [P, LinearMap.sum_apply]
  have hP_inner : ∀ (y : H) (k : s),
      ⟪b k, P y⟫_ℝ = if k ∈ E then ⟪b k, y⟫_ℝ else 0 := fun y k ↦ by
    rw [hP_apply, inner_sum]
    by_cases hk : k ∈ E
    · rw [Finset.sum_eq_single k]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
        split_ifs
        rfl
      · intro i _ hik
        rw [inner_smul_right, b.orthonormal.2 (Ne.symm hik), mul_zero]
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero]
      · simp [hk]
      · intro i hi
        have hik : k ≠ i := fun h ↦ hk (h ▸ hi)
        rw [inner_smul_right, b.orthonormal.2 hik, mul_zero]
  have hQn_inner : ∀ (y : H) (n : ℕ) (k : s),
      ⟪b k, ((eigContraction A j) ^ n) y⟫_ℝ = q k ^ n * ⟪b k, y⟫_ℝ := fun y n k ↦ by
    have hexp := (b.hasSum_inner_smul_apply ((eigContraction A j) ^ n) y).mapL (innerSL ℝ (b k))
    have hterm :
        (fun i : s ↦ (innerSL ℝ (b k)) (⟪b i, y⟫_ℝ • ((eigContraction A j) ^ n) (b i))) =
          fun i : s ↦ if i = k then q k ^ n * ⟪b k, y⟫_ℝ else 0 := by
      ext i
      simp only [innerSL_apply_apply, eigContraction_pow_apply_eigenbasis b hb j i n,
        inner_smul_right]
      by_cases hik : i = k
      · subst hik; simp [q, c, lam, b.orthonormal.1 i, mul_comm]
      · simp [b.orthonormal.2 (Ne.symm hik), hik]
    exact hexp.unique (hterm ▸ hasSum_ite_eq k (q k ^ n * ⟪b k, y⟫_ℝ))
  refine ⟨P, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun u hu ↦ ?_⟩
  · have hbound : ∀ n : ℕ, ‖((eigContraction A j) ^ n) y - P y‖ ≤ ρ ^ n * ‖y‖ := fun n ↦ by
      have hcoord : ∀ k : s,
          ⟪b k, ((eigContraction A j) ^ n) y - P y⟫_ℝ ^ 2 ≤
            (ρ ^ n) ^ 2 * ⟪b k, y⟫_ℝ ^ 2 := fun k ↦ by
        rw [inner_sub_right, hQn_inner, hP_inner]
        by_cases hk : k ∈ E
        · have hqk : q k = 1 := by simp [q, (hmemE k).1 hk]
          split_ifs
          rw [hqk, one_pow, one_mul, sub_self, sq, zero_mul]
          positivity
        · simp only [hk, ↓reduceIte, sub_zero, mul_pow]
          have hpow : q k ^ n ≤ ρ ^ n := pow_le_pow_left₀ (hq_nn k) (hq_le_ρ k hk) n
          have hpow2 : (q k ^ n) ^ 2 ≤ (ρ ^ n) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (hq_nn k) n) hpow 2
          exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
      have hp1 : HasSum (fun k : s ↦ ⟪b k, ((eigContraction A j) ^ n) y - P y⟫_ℝ ^ 2)
          (‖((eigContraction A j) ^ n) y - P y‖ ^ 2) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          b.hasSum_norm_sq_inner (((eigContraction A j) ^ n) y - P y)
      have hp2 : HasSum (fun k : s ↦ (ρ ^ n) ^ 2 * ⟪b k, y⟫_ℝ ^ 2)
          ((ρ ^ n * ‖y‖) ^ 2) := by
        rw [mul_pow]
        simpa only [Real.norm_eq_abs, sq_abs] using
          (b.hasSum_norm_sq_inner y).mul_left ((ρ ^ n) ^ 2)
      have hsq := hasSum_le hcoord hp1 hp2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hρ_nn n) (norm_nonneg y))).1 hsq
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt_one).mul_const ‖y‖
  · have hp1 : HasSum (fun k : s ↦ ⟪b k, P y⟫_ℝ ^ 2) (‖P y‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_sq_inner (P y)
    have hp2 : HasSum (fun k : s ↦ ⟪b k, y⟫_ℝ ^ 2) (‖y‖ ^ 2) := by
      simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_sq_inner y
    have hsq : ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 := hasSum_le (fun k ↦ by
      rw [hP_inner]
      by_cases hk : k ∈ E <;> simp [hk, sq_nonneg]) hp1 hp2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  · rw [hP_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, hb i, (hmemE i).1 hi, smul_comm]
  · have hexp := (b.hasSum_repr u).congr_fun fun i ↦ by rw [b.repr_apply_apply]
    have horth : ∀ i ∉ E, ⟪b i, u⟫_ℝ = 0 := fun i hiE ↦ by
      have hne : nu i ≠ lam := fun h ↦ hiE ((hmemE i).2 h)
      have h1 : nu i * ⟪b i, u⟫_ℝ = lam * ⟪b i, u⟫_ℝ := by
        calc nu i * ⟪b i, u⟫_ℝ = ⟪A (b i), u⟫_ℝ := by rw [hb i, inner_smul_left]; simp
          _ = ⟪b i, A u⟫_ℝ := hAsa.isSymmetric (b i) u
          _ = lam * ⟪b i, u⟫_ℝ := by rw [hu, inner_smul_right]
      have hsub : (nu i - lam) * ⟪b i, u⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
    rw [hP_apply]
    exact (hexp.unique (hasSum_sum_of_ne_finset_zero fun i hi ↦ by simp [horth i hi])).symm

omit [CompleteSpace H] in
private theorem guardedContractionLim_eq_of_tendsto {A : H →L[ℝ] H} {j : ℕ}
    {prev : Fin j → H} {m : ℕ} {z : H}
    (htend : Tendsto (fun n ↦ ((eigContraction A j) ^ n)
      (TopologicalSpace.denseSeq H m -
        ∑ k : Fin j, ⟪prev k, TopologicalSpace.denseSeq H m⟫_ℝ • prev k))
      atTop (𝓝 z)) :
    guardedContractionLim A j prev m = z := by
  classical
  have hcauchy := isCauchySeqNat_of_tendsto htend
  unfold guardedContractionLim
  dsimp only
  have hseq : (fun n ↦ if IsCauchySeqNat (fun n ↦ ((eigContraction A j) ^ n)
        (TopologicalSpace.denseSeq H m -
          ∑ k : Fin j, ⟪prev k, TopologicalSpace.denseSeq H m⟫_ℝ • prev k))
      then ((eigContraction A j) ^ n)
        (TopologicalSpace.denseSeq H m -
          ∑ k : Fin j, ⟪prev k, TopologicalSpace.denseSeq H m⟫_ℝ • prev k)
      else 0) =
      fun n ↦ ((eigContraction A j) ^ n)
        (TopologicalSpace.denseSeq H m -
          ∑ k : Fin j, ⟪prev k, TopologicalSpace.denseSeq H m⟫_ℝ • prev k) := by
    ext n; rw [ite_eq_left_iff.mpr fun h ↦ (h hcauchy).elim]
  rw [hseq]
  exact htend.limUnder_eq

omit [SecondCountableTopology H] [CompleteSpace H] in
private theorem orth_mem_and_norm_le {m : ℕ} {v : Fin m → H} (hv : Orthonormal ℝ v) (x : H) :
    let z := x - ∑ k : Fin m, ⟪v k, x⟫_ℝ • v k
    z ∈ (Submodule.span ℝ (Set.range v))ᗮ ∧ ‖z‖ ≤ ‖x‖ := by
  intro z
  have hz_orth : ∀ k : Fin m, ⟪v k, z⟫_ℝ = 0 := fun k ↦ by
    simp only [z, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single k]
    · simp [hv.1 k]
    · intro i _ hik
      rw [hv.2 (Ne.symm hik), mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hmem : z ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, z⟫_ℝ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨k, rfl⟩
    exact hz_orth k
  let s := ∑ k : Fin m, ⟪v k, x⟫_ℝ • v k
  have hsz : ⟪s, z⟫_ℝ = 0 := by
    simp only [s, sum_inner, inner_smul_left, RCLike.conj_to_real, hz_orth, mul_zero,
      Finset.sum_const_zero]
  have hx_eq : x = s + z := by simp [s, z]
  have hpyth : ‖x‖ ^ 2 = ‖s‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [hx_eq, norm_add_sq_real, hsz]
    ring
  have hle : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖s‖]
  exact ⟨hmem, (sq_le_sq₀ (norm_nonneg z) (norm_nonneg x)).1 hle⟩

private theorem measurableTopEigenvector_inductive {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) (j : ℕ) (hpos : 0 < A.variationalEigenvalue j) :
    (∀ k ≤ j, ‖A.measurableTopEigenvector k‖ = 1 ∧
      A (A.measurableTopEigenvector k) =
        A.variationalEigenvalue k • A.measurableTopEigenvector k ∧
      rayleighBallSup A
        (Submodule.span ℝ (Set.range fun m : Fin k ↦ A.measurableTopEigenvector m.1)) =
          A.variationalEigenvalue k) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ ≤ j →
      ⟪A.measurableTopEigenvector k₁, A.measurableTopEigenvector k₂⟫_ℝ = 0) := by
  have step : ∀ (n : ℕ) (prev : Fin n → H),
      Orthonormal ℝ prev →
      (∀ k : Fin n, A (prev k) = A.variationalEigenvalue k.1 • prev k) →
      (∀ k : Fin n,
        rayleighBallSup A
          (Submodule.span ℝ (Set.range fun i : Fin k.1 ↦ prev ⟨i.1, i.2.trans k.2⟩)) =
            A.variationalEigenvalue k.1) →
      0 < A.variationalEigenvalue n →
      let W := Submodule.span ℝ (Set.range prev)
      let v_new := firstLargeUnit (guardedContractionLim A n prev)
      rayleighBallSup A W = A.variationalEigenvalue n ∧
        v_new ∈ Wᗮ ∧ ‖v_new‖ = 1 ∧ A v_new = A.variationalEigenvalue n • v_new := by
    intro n prev hprev_ortho hprev_eig hprev_ray hnpos W v_new
    obtain ⟨hray_eq, ⟨u, huW, hu_norm, hu_eig⟩⟩ :=
      exists_unit_eigenvector_mem_orthogonal_topEigenvalue hAc hAsa hprev_ortho hprev_eig
        hprev_ray hnpos
    obtain ⟨P, hPtend, hPnorm, hPeig, hPfix⟩ :=
      exists_eigenspace_proj_tendsto_eigContraction hAc hAsa hnpos
    let orthL : H → H := fun x ↦ x - ∑ k : Fin n, ⟪prev k, x⟫_ℝ • prev k
    have horth_sub : ∀ x y : H, orthL x - orthL y = orthL (x - y) := fun x y ↦ by
      simp only [orthL, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
      abel
    have horth_u : orthL u = u := by
      have hz : ∀ k : Fin n, ⟪prev k, u⟫_ℝ = 0 := fun k ↦
        (Submodule.mem_orthogonal W u).1 huW (prev k) (Submodule.subset_span ⟨k, rfl⟩)
      simp [orthL, hz]
    have hW_inv : ∀ w ∈ W, A w ∈ W := by
      intro w hw
      refine Submodule.span_induction (p := fun z _ ↦ A z ∈ W) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact W.smul_mem c hx) hw
      rintro _ ⟨k, rfl⟩
      rw [hprev_eig k]
      exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    have hWorth_A : ∀ z ∈ Wᗮ, A z ∈ Wᗮ := fun z hz w hw ↦ by
      have hsym : ⟪w, A z⟫_ℝ = ⟪A w, z⟫_ℝ := (hAsa.isSymmetric w z).symm
      rw [hsym]
      exact (Submodule.mem_orthogonal W z).1 hz (A w) (hW_inv w hw)
    have hWorth_Q : ∀ z ∈ Wᗮ, ∀ r : ℕ, ((eigContraction A n) ^ r) z ∈ Wᗮ := by
      intro z hz r
      induction r with
      | zero => simpa using hz
      | succ r ihr =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
          Function.comp_apply]
        set y := ((eigContraction A n) ^ r) z
        let D := A - A.variationalEigenvalue n • ContinuousLinearMap.id ℝ H
        have hyD : D y ∈ Wᗮ := Wᗮ.sub_mem (hWorth_A y ihr) (Wᗮ.smul_mem _ ihr)
        have hyDD : (D * D) y ∈ Wᗮ := Wᗮ.sub_mem (hWorth_A (D y) hyD) (Wᗮ.smul_mem _ hyD)
        exact Wᗮ.sub_mem ihr (Wᗮ.smul_mem _ hyDD)
    have hWorth_P : ∀ z ∈ Wᗮ, P z ∈ Wᗮ := fun z hz ↦ by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have ht1 := ((innerSL ℝ w).continuous.tendsto (P z)).comp (hPtend z)
      have ht0 : Tendsto (fun r : ℕ ↦ ⟪w, ((eigContraction A n) ^ r) z⟫_ℝ) atTop (𝓝 0) := by
        have hzero : (fun r : ℕ ↦ ⟪w, ((eigContraction A n) ^ r) z⟫_ℝ) = fun _ ↦ 0 := by
          ext r
          exact (Submodule.mem_orthogonal W _).1 (hWorth_Q z hz r) w hw
        rw [hzero]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht0
    have hw_eq : ∀ m : ℕ,
        guardedContractionLim A n prev m = P (orthL (TopologicalSpace.denseSeq H m)) :=
      fun m ↦ guardedContractionLim_eq_of_tendsto (hPtend (orthL (TopologicalSpace.denseSeq H m)))
    have hex_near : ∃ m₁ : ℕ, dist u (TopologicalSpace.denseSeq H m₁) < 1 / 2 := by
      have hm := Metric.mem_closure_iff.1 ((TopologicalSpace.denseRange_denseSeq H) u)
        (1 / 2) (by norm_num)
      rcases hm with ⟨y, hy, hdist⟩
      rcases hy with ⟨m₁, rfl⟩
      exact ⟨m₁, hdist⟩
    obtain ⟨m₁, hdist⟩ := hex_near
    have hnorm_diff : ‖P (orthL (TopologicalSpace.denseSeq H m₁)) - u‖ < 1 / 2 := by
      have hPu : P (orthL u) = u := by rw [horth_u]; exact hPfix u hu_eig
      rw [← hPu, ← map_sub, horth_sub]
      have h1 := hPnorm (orthL (TopologicalSpace.denseSeq H m₁ - u))
      have h2 := (orth_mem_and_norm_le hprev_ortho (TopologicalSpace.denseSeq H m₁ - u)).2
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact (h1.trans h2).trans_lt hdist
    have hex_large : ∃ m, 1 / 2 < ‖guardedContractionLim A n prev m‖ := by
      refine ⟨m₁, ?_⟩
      rw [hw_eq m₁]
      have htri := norm_sub_norm_le u (P (orthL (TopologicalSpace.denseSeq H m₁)))
      rw [hu_norm, norm_sub_rev] at htri
      linarith
    obtain ⟨m₀, hm₀_gt, hv_eq⟩ := firstLargeUnit_eq_of_exists hex_large
    have hne0 : ‖guardedContractionLim A n prev m₀‖ ≠ 0 := by linarith
    have hw0_W : guardedContractionLim A n prev m₀ ∈ Wᗮ := by
      rw [hw_eq m₀]
      exact hWorth_P _ (orth_mem_and_norm_le hprev_ortho _).1
    have hw0_eig : A (guardedContractionLim A n prev m₀) =
        A.variationalEigenvalue n • guardedContractionLim A n prev m₀ := by
      rw [hw_eq m₀]
      exact hPeig _
    refine ⟨hray_eq, ?_, ?_, ?_⟩
    · change firstLargeUnit _ ∈ Wᗮ
      rw [hv_eq]
      exact Wᗮ.smul_mem _ hw0_W
    · change ‖firstLargeUnit _‖ = 1
      rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne0]
    · change A (firstLargeUnit _) = A.variationalEigenvalue n • firstLargeUnit _
      rw [hv_eq, map_smul, hw0_eig, smul_comm]
  induction j with
  | zero =>
    let v0 : Fin 0 → H := fun k ↦ A.measurableTopEigenvector k.1
    have hv0_ortho : Orthonormal ℝ v0 := ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    obtain ⟨hray0, _, hv_norm, hv_eig⟩ :=
      step 0 v0 hv0_ortho (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k) hpos
    rw [← measurableTopEigenvector_eq_rec A 0] at hv_norm hv_eig
    refine ⟨fun k hk ↦ ?_, fun _ _ h12 h2 ↦ by omega⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨hv_norm, hv_eig, hray0⟩
  | succ m ih =>
    have hm_pos : 0 < A.variationalEigenvalue m :=
      hpos.trans_le (antitone_topEigenvalue A (Nat.le_succ m))
    obtain ⟨ih_eig, ih_orth⟩ := ih hm_pos
    let vm : Fin (m + 1) → H := fun k ↦ A.measurableTopEigenvector k.1
    have hvm_ortho : Orthonormal ℝ vm := by
      refine ⟨fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).1, fun k₁ k₂ hne ↦ ?_⟩
      have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with h12 | h21
      · exact ih_orth k₁.1 k₂.1 h12 (Nat.le_of_lt_succ k₂.2)
      · dsimp only; rw [real_inner_comm]
        exact ih_orth k₂.1 k₁.1 h21 (Nat.le_of_lt_succ k₁.2)
    obtain ⟨hray_eq, hv_orthW, hv_norm, hv_eig⟩ := step (m + 1) vm hvm_ortho
      (fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).2.1)
      (fun k ↦ (ih_eig k.1 (Nat.le_of_lt_succ k.2)).2.2) hpos
    rw [← measurableTopEigenvector_eq_rec A (m + 1)] at hv_orthW hv_norm hv_eig
    refine ⟨fun k hk ↦ ?_, fun k₁ k₂ h12 h2 ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact ih_eig k (Nat.le_of_lt_succ hlt)
      · exact ⟨hv_norm, hv_eig, hray_eq⟩
    · rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
      · exact ih_orth k₁ k₂ h12 (Nat.le_of_lt_succ hlt)
      · exact (Submodule.mem_orthogonal _ (A.measurableTopEigenvector (m + 1))).1 hv_orthW _
          (Submodule.subset_span ⟨⟨k₁, h12⟩, rfl⟩)

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, every
`A.measurableTopEigenvector k` for `k ≤ j` has unit norm. -/
theorem norm_measurableTopEigenvector_eq_one {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k : ℕ} (hpos : 0 < A.variationalEigenvalue j) (hk : k ≤ j) :
    ‖A.measurableTopEigenvector k‖ = 1 :=
  ((measurableTopEigenvector_inductive hAc hAsa j hpos).1 k hk).1

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, every
`A.measurableTopEigenvector k` for `k ≤ j` is an eigenvector of `A` with eigenvalue
`A.variationalEigenvalue k`. -/
theorem apply_measurableTopEigenvector_eq_smul {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k : ℕ} (hpos : 0 < A.variationalEigenvalue j) (hk : k ≤ j) :
    A (A.measurableTopEigenvector k) = A.variationalEigenvalue k • A.measurableTopEigenvector k :=
  ((measurableTopEigenvector_inductive hAc hAsa j hpos).1 k hk).2.1

/-- For compact self-adjoint `A` with `0 < A.variationalEigenvalue j`, distinct measurable top
eigenvectors `A.measurableTopEigenvector k₁` and `A.measurableTopEigenvector k₂` (`k₁ < k₂ ≤ j`)
are orthogonal. -/
theorem inner_measurableTopEigenvector_eq_zero {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAsa : IsSelfAdjoint A) {j k₁ k₂ : ℕ} (hpos : 0 < A.variationalEigenvalue j)
    (h12 : k₁ < k₂) (hk₂ : k₂ ≤ j) :
    ⟪A.measurableTopEigenvector k₁, A.measurableTopEigenvector k₂⟫_ℝ = 0 :=
  (measurableTopEigenvector_inductive hAc hAsa j hpos).2 k₁ k₂ h12 hk₂

/-- **Perturbation of `A.measurableTopEigenvector j` against any unit
`B.variationalEigenvalue j`-vector `v` (`sign • u - v` form)**: for compact self-adjoint
`A, B : H →L[ℝ] H`, if `0 < spectralGapAt B.variationalEigenvalue j`, `‖v‖ = 1`, and
`B v = B.variationalEigenvalue j • v`, then
`‖sign ⟪A.measurableTopEigenvector j, v⟫ • A.measurableTopEigenvector j - v‖ ≤`
`(2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖`. -/
theorem norm_sign_smul_measurableTopEigenvector_sub_eigenvector_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {v : H} (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    ‖Real.sign ⟪A.measurableTopEigenvector j, v⟫_ℝ • A.measurableTopEigenvector j - v‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ :=
  (norm_sign_smul_sub_eigenvector_le_of_eigen hBc hBsa hgap
    (norm_measurableTopEigenvector_le_one A j)
    (fun hpos ↦ ⟨norm_measurableTopEigenvector_eq_one hAc hAsa hpos le_rfl,
      apply_measurableTopEigenvector_eq_smul hAc hAsa hpos le_rfl⟩) hv hBv).1

/-- **Perturbation of `A.measurableTopEigenvector j` against any unit
`B.variationalEigenvalue j`-vector `v` (`u - sign • v` form)**: symmetric sign placement of
`norm_sign_smul_measurableTopEigenvector_sub_eigenvector_le`. -/
theorem norm_measurableTopEigenvector_sub_sign_smul_eigenvector_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j)
    {v : H} (hv : ‖v‖ = 1) (hBv : B v = B.variationalEigenvalue j • v) :
    ‖A.measurableTopEigenvector j -
        Real.sign ⟪A.measurableTopEigenvector j, v⟫_ℝ • v‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ :=
  (norm_sign_smul_sub_eigenvector_le_of_eigen hBc hBsa hgap
    (norm_measurableTopEigenvector_le_one A j)
    (fun hpos ↦ ⟨norm_measurableTopEigenvector_eq_one hAc hAsa hpos le_rfl,
      apply_measurableTopEigenvector_eq_smul hAc hAsa hpos le_rfl⟩) hv hBv).2

/-- **Measurable Courant–Fischer eigenvector perturbation (`sign • u - v` form)**: for compact
self-adjoint `A, B : H →L[ℝ] H`, if `0 < spectralGapAt B.variationalEigenvalue j`, then
`‖sign ⟪A.measurableTopEigenvector j, B.measurableTopEigenvector j⟫ •`
`A.measurableTopEigenvector j - B.measurableTopEigenvector j‖ ≤`
`(2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖`. -/
theorem norm_sign_smul_measurableTopEigenvector_sub_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j) :
    ‖Real.sign ⟪A.measurableTopEigenvector j, B.measurableTopEigenvector j⟫_ℝ •
        A.measurableTopEigenvector j - B.measurableTopEigenvector j‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  have hBpos : 0 < B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  exact norm_sign_smul_measurableTopEigenvector_sub_eigenvector_le hAc hAsa hBc hBsa hgap
    (norm_measurableTopEigenvector_eq_one hBc hBsa hBpos le_rfl)
    (apply_measurableTopEigenvector_eq_smul hBc hBsa hBpos le_rfl)

/-- **Measurable Courant–Fischer eigenvector perturbation (`u - sign • v` form)**: symmetric sign
placement of `norm_sign_smul_measurableTopEigenvector_sub_le`. -/
theorem norm_measurableTopEigenvector_sub_sign_smul_le {A B : H →L[ℝ] H}
    (hAc : IsCompactOperator A) (hAsa : IsSelfAdjoint A)
    (hBc : IsCompactOperator B) (hBsa : IsSelfAdjoint B)
    {j : ℕ} (hgap : 0 < spectralGapAt B.variationalEigenvalue j) :
    ‖A.measurableTopEigenvector j -
        Real.sign ⟪A.measurableTopEigenvector j, B.measurableTopEigenvector j⟫_ℝ •
          B.measurableTopEigenvector j‖ ≤
      (2 * √2 / spectralGapAt B.variationalEigenvalue j) * ‖A - B‖ := by
  have hBpos : 0 < B.variationalEigenvalue j := by
    linarith [spectralGapAt_le_sub_succ B.variationalEigenvalue j,
      variationalEigenvalue_nonneg B (j + 1)]
  exact norm_measurableTopEigenvector_sub_sign_smul_eigenvector_le hAc hAsa hBc hBsa hgap
    (norm_measurableTopEigenvector_eq_one hBc hBsa hBpos le_rfl)
    (apply_measurableTopEigenvector_eq_smul hBc hBsa hBpos le_rfl)

variable [MeasurableSpace H] [BorelSpace H]

omit [CompleteSpace H] in
private theorem measurable_clm_apply {E₀ : Type*}
    [TopologicalSpace E₀] [MeasurableSpace E₀] [OpensMeasurableSpace E₀]
    {Φ : E₀ → H →L[ℝ] H} (hΦ : Continuous Φ) {v : E₀ → H} (hv : Measurable v) :
    Measurable (fun e : E₀ ↦ Φ e (v e)) := by
  have he : Continuous (fun p : E₀ × H ↦ Φ p.1 p.2) :=
    (hΦ.comp continuous_fst).clm_apply continuous_snd
  exact he.measurable.comp (measurable_id.prodMk hv)

private theorem measurable_guardedContractionLim {E₀ : Type*}
    [TopologicalSpace E₀] [MeasurableSpace E₀] [OpensMeasurableSpace E₀]
    {G : E₀ → (H →L[ℝ] H)} (hG : Continuous G) {n : ℕ}
    {v : Fin n → E₀ → H} (hv : ∀ k : Fin n, Measurable (v k)) (m : ℕ) :
    Measurable (fun e : E₀ ↦ guardedContractionLim (G e) n (fun k : Fin n ↦ v k e) m) := by
  classical
  have horth : Measurable (fun e : E₀ ↦
      TopologicalSpace.denseSeq H m -
        ∑ k : Fin n, ⟪v k e, TopologicalSpace.denseSeq H m⟫_ℝ • v k e) := by
    refine measurable_const.sub (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    exact ((hv k).inner measurable_const).smul (hv k)
  have hseq : ∀ r : ℕ, Measurable (fun e : E₀ ↦
      ((eigContraction (G e) n) ^ r)
        (TopologicalSpace.denseSeq H m -
          ∑ k : Fin n, ⟪v k e, TopologicalSpace.denseSeq H m⟫_ℝ • v k e)) := fun r ↦
    measurable_clm_apply (((continuous_eigContraction n).pow r).comp hG) horth
  let s : ℕ → E₀ → H := fun r e ↦
    ((eigContraction (G e) n) ^ r)
      (TopologicalSpace.denseSeq H m -
        ∑ k : Fin n, ⟪v k e, TopologicalSpace.denseSeq H m⟫_ℝ • v k e)
  have hScauchy : MeasurableSet {e : E₀ | IsCauchySeqNat (fun r ↦ s r e)} := by
    have heq : {e : E₀ | IsCauchySeqNat (fun r ↦ s r e)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ p : ℕ, ⋂ (_ : N ≤ p), ⋂ q : ℕ, ⋂ (_ : N ≤ q),
          {e : E₀ | ‖s p e - s q e‖ ≤ 1 / ((k : ℝ) + 1)} := by
      ext e
      simp [IsCauchySeqNat, dist_eq_norm]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_Iic.preimage (((hseq p).sub (hseq q)).norm)
  let s' : ℕ → E₀ → H := fun r e ↦
    @ite H (IsCauchySeqNat (fun l ↦ s l e)) (Classical.propDecidable _) (s r e) 0
  have hs'_meas : ∀ r : ℕ, Measurable (s' r) := fun r ↦ by
    have hind : s' r = {e : E₀ | IsCauchySeqNat (fun l ↦ s l e)}.indicator (s r) := by
      ext e; simp [s', Set.indicator_apply]
    rw [hind]
    exact (hseq r).indicator hScauchy
  have hs'_tend : Tendsto s' atTop (𝓝 fun e : E₀ ↦ limUnder atTop (fun r ↦ s' r e)) := by
    rw [tendsto_pi_nhds]
    intro e
    by_cases hc : IsCauchySeqNat (fun l ↦ s l e)
    · have hse : (fun r ↦ s' r e) = fun r ↦ s r e := by ext r; simp [s', hc]
      rw [hse]
      exact (cauchySeq_of_isCauchySeqNat hc).tendsto_limUnder
    · have hse : (fun r ↦ s' r e) = fun _ ↦ (0 : H) := by ext r; simp [s', hc]
      rw [hse, tendsto_const_nhds.limUnder_eq]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hs'_meas hs'_tend

omit [CompleteSpace H] in
private theorem measurable_firstLargeUnit {E₀ : Type*} [MeasurableSpace E₀]
    {w : ℕ → E₀ → H} (hw : ∀ m : ℕ, Measurable (w m)) :
    Measurable (fun e : E₀ ↦ firstLargeUnit (fun l ↦ w l e)) := by
  classical
  have hterm_meas : ∀ m : ℕ, Measurable (fun e : E₀ ↦ firstLargeTerm (fun l ↦ w l e) m) :=
    fun m ↦ by
      have hS1 : MeasurableSet {e : E₀ | ∀ r < m, ‖w r e‖ ≤ 1 / 2} := by
        have heq : {e : E₀ | ∀ r < m, ‖w r e‖ ≤ 1 / 2} =
            ⋂ r ∈ Finset.range m, {e : E₀ | ‖w r e‖ ≤ 1 / 2} := by
          ext e; simp
        rw [heq]
        exact Finset.measurableSet_biInter _ fun r _ ↦ measurableSet_Iic.preimage (hw r).norm
      have hS2 : MeasurableSet {e : E₀ | 1 / 2 < ‖w m e‖} :=
        measurableSet_Ioi.preimage (hw m).norm
      have hind : (fun e : E₀ ↦ firstLargeTerm (fun l ↦ w l e) m) =
          ({e : E₀ | ∀ r < m, ‖w r e‖ ≤ 1 / 2} ∩
            {e : E₀ | 1 / 2 < ‖w m e‖}).indicator
              (fun e ↦ ‖w m e‖⁻¹ • w m e) := by
        ext e; simp [firstLargeTerm, Set.indicator_apply]
      rw [hind]
      exact (((hw m).norm.inv).smul (hw m)).indicator (hS1.inter hS2)
  let partSum : ℕ → E₀ → H := fun N e ↦
    ∑ m ∈ Finset.range N, firstLargeTerm (fun l ↦ w l e) m
  have hpart_meas : ∀ N : ℕ, Measurable (partSum N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun m _ ↦ hterm_meas m
  have hpart_tend : Tendsto partSum atTop
      (𝓝 fun e : E₀ ↦ firstLargeUnit (fun l ↦ w l e)) := by
    rw [tendsto_pi_nhds]
    intro e
    exact (summable_firstLargeTerm (fun l ↦ w l e)).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable hpart_meas hpart_tend

/-- **Borel measurability of `measurableTopEigenvector` along continuous operator families**:
if `E₀` is a topological measurable space with measurable open sets and `G : E₀ → (H →L[ℝ] H)` is
continuous, then `e ↦ (G e).measurableTopEigenvector j` is Borel measurable for every `j : ℕ`. -/
theorem measurable_comp_measurableTopEigenvector {E₀ : Type*}
    [TopologicalSpace E₀] [MeasurableSpace E₀] [OpensMeasurableSpace E₀]
    {G : E₀ → (H →L[ℝ] H)} (hG : Continuous G) (j : ℕ) :
    Measurable (fun e : E₀ ↦ (G e).measurableTopEigenvector j) := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    have hrec :
        (fun e : E₀ ↦ (G e).measurableTopEigenvector n) =
          fun e : E₀ ↦
            firstLargeUnit
              (guardedContractionLim (G e) n
                (fun k : Fin n ↦ (G e).measurableTopEigenvector k.1)) :=
      funext fun e ↦ measurableTopEigenvector_eq_rec (G e) n
    rw [hrec]
    exact measurable_firstLargeUnit fun m ↦
      measurable_guardedContractionLim hG (fun k : Fin n ↦ ih k.1 k.2) m

/-- Direct Borel measurability of `A ↦ A.measurableTopEigenvector j` on `H →L[ℝ] H` equipped with
any measurable structure containing the operator-norm open sets. -/
theorem measurable_measurableTopEigenvector
    [MeasurableSpace (H →L[ℝ] H)] [OpensMeasurableSpace (H →L[ℝ] H)] (j : ℕ) :
    Measurable (fun A : H →L[ℝ] H ↦ A.measurableTopEigenvector j) :=
  measurable_comp_measurableTopEigenvector continuous_id j

end MeasurableTopEigenvector

/-! ### 2. Concrete Two-Dimensional Non-Vacuity Witness -/

section Witnesses

private theorem decreasingRearrangement_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    let r : Fin 2 → ℝ := ![a, b]
    TauCeti.decreasingRearrangement r 0 = a ∧
      TauCeti.decreasingRearrangement r 1 = b ∧
      TauCeti.decreasingRearrangement r 2 = 0 := by
  intro r
  have hbdd : BddAbove (Set.range r) := Set.Finite.bddAbove (Set.finite_range r)
  have hr_le : ∀ i : Fin 2, r i ≤ a := fun i ↦ by fin_cases i <;> simp [r, hba]
  have h0 : TauCeti.decreasingRearrangement r 0 = a := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.decreasingRearrangement_le_of_card_le ha (s := ∅) (by simp) fun i _ ↦ hr_le i
    · exact TauCeti.le_decreasingRearrangement hbdd (s := {0}) (by simp) fun i hi ↦ by
        rw [Finset.mem_singleton.1 hi]; simp [r]
  have h1 : TauCeti.decreasingRearrangement r 1 = b := by
    refine le_antisymm ?_ ?_
    · exact TauCeti.decreasingRearrangement_le_of_card_le hb (s := {0}) (by simp) fun i hi ↦ by
        fin_cases i
        · exact (hi (Finset.mem_singleton_self 0)).elim
        · simp [r]
    · exact TauCeti.le_decreasingRearrangement hbdd (s := Finset.univ) (by simp) fun i _ ↦ by
        fin_cases i <;> simp [r, hba]
  have h2 : TauCeti.decreasingRearrangement r 2 = 0 := by
    refine le_antisymm ?_ (TauCeti.decreasingRearrangement_nonneg 2)
    exact TauCeti.decreasingRearrangement_le_of_card_le le_rfl (s := Finset.univ) (by simp)
      fun i hi ↦ (hi (Finset.mem_univ i)).elim
  exact ⟨h0, h1, h2⟩

/-- **Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the diagonal operator with
eigenvalues `3` and `1` is compact, self-adjoint, and positive, has exact top eigenvalues
`3, 1, 0`, positive spectral gaps `2` and `1`, and an orthonormal `measurableTopEigenvector`
pair satisfying the eigenvalue equations. -/
theorem measurableTopEigenvector_diag_fin2_witness :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsCompactOperator D ∧ IsSelfAdjoint D ∧ D.IsPositive ∧
      D.variationalEigenvalue 0 = 3 ∧ D.variationalEigenvalue 1 = 1 ∧
        D.variationalEigenvalue 2 = 0 ∧
      spectralGapAt D.variationalEigenvalue 0 = 2 ∧ spectralGapAt D.variationalEigenvalue 1 = 1 ∧
      ‖D.measurableTopEigenvector 0‖ = 1 ∧
      D (D.measurableTopEigenvector 0) = (3 : ℝ) • D.measurableTopEigenvector 0 ∧
      ‖D.measurableTopEigenvector 1‖ = 1 ∧
      D (D.measurableTopEigenvector 1) = (1 : ℝ) • D.measurableTopEigenvector 1 ∧
      ⟪D.measurableTopEigenvector 0, D.measurableTopEigenvector 1⟫_ℝ = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • rankOne ℝ (b 0) (b 0) + (1 : ℝ) • rankOne ℝ (b 1) (b 1)
  have hD_eig : ∀ i : Fin 2, D (b i) = (![(3 : ℝ), 1] i) • b i := fun i ↦ by
    fin_cases i
    · simp [D, rankOne_apply, b.orthonormal.1 0, b.orthonormal.2 (show (1 : Fin 2) ≠ 0 by decide)]
    · simp [D, rankOne_apply, b.orthonormal.1 1, b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)]
  have hDc : IsCompactOperator D := isCompactOperator_of_locallyCompactSpace_dom D
  have hDsa : IsSelfAdjoint D := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(3 : ℝ) • rankOne ℝ (b 0) (b 0) x + (1 : ℝ) • rankOne ℝ (b 1) (b 1) x, y⟫_ℝ =
      ⟪x, (3 : ℝ) • rankOne ℝ (b 0) (b 0) y + (1 : ℝ) • rankOne ℝ (b 1) (b 1) y⟫_ℝ
    simp only [rankOne_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm x (b 0), real_inner_comm x (b 1)]
    ring
  have hDpos : D.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hDsa, fun x ↦ ?_⟩
    change 0 ≤ ⟪(3 : ℝ) • rankOne ℝ (b 0) (b 0) x + (1 : ℝ) • rankOne ℝ (b 1) (b 1) x, x⟫_ℝ
    simp only [rankOne_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    nlinarith [sq_nonneg ⟪b 0, x⟫_ℝ, sq_nonneg ⟪b 1, x⟫_ℝ]
  obtain ⟨h0, h1, h2⟩ := decreasingRearrangement_fin2 (a := 3) (b := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have htop0 : D.variationalEigenvalue 0 = 3 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 0).trans h0
  have htop1 : D.variationalEigenvalue 1 = 1 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 1).trans h1
  have htop2 : D.variationalEigenvalue 2 = 0 :=
    (topEigenvalue_eq_decreasingRearrangement b hD_eig 2).trans h2
  have hpos1 : 0 < D.variationalEigenvalue 1 := by rw [htop1]; norm_num
  refine ⟨D, hDc, hDsa, hDpos, htop0, htop1, htop2, ?_, ?_,
    norm_measurableTopEigenvector_eq_one hDc hDsa hpos1 (by decide),
    by
      simpa only [htop0] using
        apply_measurableTopEigenvector_eq_smul hDc hDsa hpos1 (k := 0) (by decide),
    norm_measurableTopEigenvector_eq_one hDc hDsa hpos1 le_rfl,
    by simpa only [htop1] using apply_measurableTopEigenvector_eq_smul hDc hDsa hpos1 le_rfl,
    inner_measurableTopEigenvector_eq_zero hDc hDsa hpos1 (by decide) le_rfl⟩
  · rw [spectralGapAt_zero, htop0, htop1]; norm_num
  · rw [spectralGapAt_succ, htop0, htop1, htop2]; norm_num

end Witnesses

end ContinuousLinearMap
