module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.ZeroReduction

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth Cutoffs and Wavelet Matrix Decay for Reduced $T(1) = T^t(1) = 0$ Operators

Establishes the almost-orthogonality / off-diagonal matrix decay estimate for a reduced
David–Journé operator `T₀` with `T₀(1) = 0` and `T₀^t(1) = 0`:

* `MeasureTheory.scaledCutoffTest`: smooth cutoff test function equal to `1` on
  `closedBall x (2 * s)`, supported in `closedBall x (4 * s)`, with $k$-th derivative
  bounds $O(s^{-k})$.
* `MeasureTheory.bilinear_wbp_rescaled`: rescaled form of the Weak Boundedness Property.
* `MeasureTheory.bilinear_wavelet_matrix_decay`: asymmetric wavelet matrix decay for
  `0 < s ≤ t` from WBP, off-diagonal kernel representation, and `B(1) = 0`.
* `MeasureTheory.zeroT1_wavelet_matrix_decay`: two-sided symmetric wavelet matrix decay
  for `T₀` valid for all `s, t > 0` and `x, y : V`.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section ScaledCutoff

variable {V : Type*} [NormedAddCommGroup V]

private noncomputable def unitCutoff1D : ContDiffBump (0 : ℝ) where
  rIn := 4
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth radial cutoff function on `V` equal to `1` on `closedBall 0 2` and supported in
`closedBall 0 4`. -/
noncomputable def unitCutoff (u : V) : ℝ := unitCutoff1D (‖u‖ ^ 2)

@[simp]
theorem unitCutoff_zero : unitCutoff (0 : V) = 1 := by
  dsimp only [unitCutoff]
  rw [norm_zero, zero_pow two_ne_zero]
  exact unitCutoff1D.one_of_mem_closedBall (by simp [unitCutoff1D])

theorem unitCutoff_nonneg (u : V) : 0 ≤ unitCutoff u :=
  unitCutoff1D.nonneg

theorem unitCutoff_le_one (u : V) : unitCutoff u ≤ 1 :=
  unitCutoff1D.le_one

theorem unitCutoff_eq_one_of_mem_closedBall {u : V} (hu : u ∈ closedBall (0 : V) 2) :
    unitCutoff u = 1 := by
  dsimp only [unitCutoff]
  refine unitCutoff1D.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖u‖ ≤ 2 := mem_closedBall_zero_iff.mp hu
  change ‖u‖ ^ 2 ≤ 4
  nlinarith [norm_nonneg u]

theorem tsupport_unitCutoff_subset :
    tsupport (unitCutoff (V := V)) ⊆ closedBall (0 : V) 4 := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hu
  have hmem : ‖u‖ ^ 2 ∈ Function.support unitCutoff1D := hu
  rw [unitCutoff1D.support_eq, mem_ball_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at hmem
  have hlt : ‖u‖ ^ 2 < 16 := hmem
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg u]

theorem contDiff_unitCutoff [InnerProductSpace ℝ V] :
    ContDiff ℝ (⊤ : ℕ∞) (unitCutoff (V := V)) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun u : V ↦ ‖u‖ ^ 2) := by
    have heq : (fun u : V ↦ ‖u‖ ^ 2) = fun u : V ↦ ⟪u, u⟫ := by
      ext u; exact (real_inner_self_eq_norm_sq u).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  exact unitCutoff1D.contDiff.comp hsq

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem hasCompactSupport_unitCutoff : HasCompactSupport (unitCutoff (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) 4)
    (subset_tsupport _ |>.trans tsupport_unitCutoff_subset)

/-- Smooth cutoff test function equal to `1` on `closedBall x (2 * s)` and supported in
`closedBall x (4 * s)` for `s > 0` (and identically `0` when `s = 0`). -/
noncomputable def scaledCutoffTest (s : ℝ) (x : V) : 𝓓((⊤ : Opens V), ℝ) where
  toFun u := if s = 0 then 0 else unitCutoff (s⁻¹ • (u - x))
  contDiff' := by
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]; exact contDiff_const
    · simp only [hs, ↓reduceIte]
      exact contDiff_unitCutoff.comp
        (contDiff_const.smul (contDiff_id.sub contDiff_const))
  hasCompactSupport' := by
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]; exact HasCompactSupport.zero
    · simp only [hs, ↓reduceIte]
      exact hasCompactSupport_unitCutoff.comp_homeomorph
        ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs)))
  tsupport_subset' := subset_univ _

@[simp]
theorem scaledCutoffTest_zero (x u : V) : scaledCutoffTest 0 x u = 0 := by
  change (if (0 : ℝ) = 0 then 0 else _) = 0
  simp

theorem scaledCutoffTest_apply {s : ℝ} (hs : s ≠ 0) (x u : V) :
    scaledCutoffTest s x u = unitCutoff (s⁻¹ • (u - x)) := by
  change (if s = 0 then 0 else unitCutoff (s⁻¹ • (u - x))) = _
  simp [hs]

theorem scaledCutoffTest_nonneg (s : ℝ) (x u : V) : 0 ≤ scaledCutoffTest s x u := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [scaledCutoffTest_apply hs]; exact unitCutoff_nonneg _

theorem scaledCutoffTest_le_one (s : ℝ) (x u : V) : scaledCutoffTest s x u ≤ 1 := by
  by_cases hs : s = 0
  · subst hs; simp
  · rw [scaledCutoffTest_apply hs]; exact unitCutoff_le_one _

theorem scaledCutoffTest_eq_one_of_mem_closedBall {s : ℝ} (hs : 0 < s) (x : V) {u : V}
    (hu : u ∈ closedBall x (2 * s)) : scaledCutoffTest s x u = 1 := by
  rw [scaledCutoffTest_apply hs.ne']
  refine unitCutoff_eq_one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le]
  have hle : ‖u - x‖ ≤ 2 * s := by rw [← dist_eq_norm]; exact mem_closedBall.mp hu
  calc s⁻¹ * ‖u - x‖ ≤ s⁻¹ * (2 * s) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 := by field_simp [hs.ne']

theorem scaledCutoffTest_eq_one_of_mem_ball {s : ℝ} (hs : 0 < s) (x : V) {u : V}
    (hu : u ∈ ball x (2 * s)) : scaledCutoffTest s x u = 1 :=
  scaledCutoffTest_eq_one_of_mem_closedBall hs x (ball_subset_closedBall hu)

theorem tsupport_scaledCutoffTest_subset {s : ℝ} (hs : 0 < s) (x : V) :
    tsupport (scaledCutoffTest s x : V → ℝ) ⊆ closedBall x (4 * s) := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, scaledCutoffTest_apply hs.ne'] at hu
  have hmem := mem_closedBall_zero_iff.mp (tsupport_unitCutoff_subset (subset_tsupport _ hu))
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le] at hmem
  rw [mem_closedBall, dist_eq_norm]
  calc ‖u - x‖ = s * (s⁻¹ * ‖u - x‖) := by field_simp [hs.ne']
    _ ≤ s * 4 := mul_le_mul_of_nonneg_left hmem hs.le
    _ = 4 * s := by ring

theorem exists_norm_iteratedFDeriv_scaledCutoffTest_le (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {s : ℝ}, 0 < s → ∀ x u : V,
      ‖iteratedFDeriv ℝ k (scaledCutoffTest s x : V → ℝ) u‖ ≤ D * s ^ (-(k : ℝ)) := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ k (unitCutoff (V := V))) :=
    hasCompactSupport_unitCutoff.iteratedFDeriv k
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous
    (contDiff_unitCutoff.continuous_iteratedFDeriv (by simp))
  refine ⟨max M 0 + 1, by positivity, fun {s} hs x u ↦ ?_⟩
  set g : V →L[ℝ] V := s⁻¹ • ContinuousLinearMap.id ℝ V
  have hfun : (scaledCutoffTest s x : V → ℝ) = fun z : V ↦ (unitCutoff ∘ g) (z - x) := by
    ext z
    rw [scaledCutoffTest_apply hs.ne']
    simp [g]
  rw [hfun, iteratedFDeriv_comp_sub k x u]
  have hcomp := g.norm_iteratedFDeriv_comp_right_le contDiff_unitCutoff (u - x) (i := k) (by simp)
  have hg : ‖g‖ ≤ s⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hs).le]
    rfl
  have hgk : ‖g‖ ^ k ≤ s ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg k
  calc ‖iteratedFDeriv ℝ k (unitCutoff ∘ g) (u - x)‖
      ≤ ‖iteratedFDeriv ℝ k (unitCutoff (V := V)) (g (u - x))‖ * ‖g‖ ^ k := hcomp
    _ ≤ (max M 0 + 1) * s ^ (-(k : ℝ)) :=
        mul_le_mul ((hM _).trans (by linarith [le_max_left M 0])) hgk
          (pow_nonneg (norm_nonneg _) _) (by positivity)

theorem exists_norm_iteratedFDeriv_scaledCutoffTest_le_range (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k ≤ N, ∀ {s : ℝ}, 0 < s → ∀ x u : V,
      ‖iteratedFDeriv ℝ k (scaledCutoffTest s x : V → ℝ) u‖ ≤ D * s ^ (-(k : ℝ)) := by
  choose D hD0 hD using exists_norm_iteratedFDeriv_scaledCutoffTest_le (V := V)
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), D k, ?_, fun k hk {s} hs x u ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), D k :=
      Finset.sum_nonneg fun k _ ↦ (hD0 k).le
    linarith
  · have hle : D k ≤ 1 + ∑ j ∈ Finset.range (N + 1), D j := by
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsum : D k ≤ ∑ j ∈ Finset.range (N + 1), D j :=
        Finset.single_le_sum (fun j _ ↦ (hD0 j).le) hmem
      linarith
    exact (hD k hs x u).trans (mul_le_mul_of_nonneg_right hle (by positivity))

end ScaledCutoff

section WaveletDerivBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

theorem exists_norm_iteratedFDeriv_calderonPsiTest_le (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ}, 0 < t → ∀ y u : V,
      ‖iteratedFDeriv ℝ k (calderonPsiTest t y : V → ℝ) u‖ ≤
        M * (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) := by
  have hcs : HasCompactSupport (iteratedFDeriv ℝ k (calderonPsi (V := V))) :=
    hasCompactSupport_calderonPsi.iteratedFDeriv k
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous
    (contDiff_calderonPsi.continuous_iteratedFDeriv (by simp))
  refine ⟨max M 0 + 1, by positivity, fun {t} ht y u ↦ ?_⟩
  have hfun : (calderonPsiTest t y : V → ℝ) = fun z : V ↦ calderonDilate calderonPsi t (z - y) := by
    ext z
    rw [calderonPsiTest_apply, show y - z = -(z - y) by abel, calderonPsiT_neg,
      calderonPsiT_apply, calderonDilate_apply]
  rw [hfun, iteratedFDeriv_comp_sub k y u]
  have h1 := norm_iteratedFDeriv_calderonDilate_le contDiff_calderonPsi ht k (u - y)
  have h2 : ‖iteratedFDeriv ℝ k (calderonPsi (V := V)) (t⁻¹ • (u - y))‖ ≤ max M 0 + 1 :=
    (hM _).trans (by linarith [le_max_left M 0])
  calc ‖iteratedFDeriv ℝ k (calderonDilate calderonPsi t) (u - y)‖
      ≤ (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) *
          ‖iteratedFDeriv ℝ k (calderonPsi (V := V)) (t⁻¹ • (u - y))‖ := h1
    _ ≤ (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) * (max M 0 + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (max M 0 + 1) * (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) := by ring

theorem exists_norm_iteratedFDeriv_calderonPsiTest_le_range (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k ≤ N, ∀ {t : ℝ}, 0 < t → ∀ y u : V,
      ‖iteratedFDeriv ℝ k (calderonPsiTest t y : V → ℝ) u‖ ≤
        M * (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) := by
  choose M hM0 hM using exists_norm_iteratedFDeriv_calderonPsiTest_le (V := V)
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), M k, ?_, fun k hk {t} ht y u ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k :=
      Finset.sum_nonneg fun k _ ↦ (hM0 k).le
    linarith
  · have hle : M k ≤ 1 + ∑ j ∈ Finset.range (N + 1), M j := by
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsum : M k ≤ ∑ j ∈ Finset.range (N + 1), M j :=
        Finset.single_le_sum (fun j _ ↦ (hM0 j).le) hmem
      linarith
    exact (hM k ht y u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))

theorem integral_norm_calderonPsiTest {t : ℝ} (ht : 0 < t) (y : V) :
    ∫ u : V, ‖calderonPsiTest t y u‖ = ∫ u : V, ‖calderonPsi u‖ := by
  have heq : (fun u : V ↦ ‖calderonPsiTest t y u‖) =
      fun u : V ↦ calderonDilate (fun z : V ↦ ‖calderonPsi z‖) t (y - u) := by
    ext u
    rw [calderonPsiTest_apply, calderonPsiT_apply, calderonDilate_apply, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
  rw [heq, integral_sub_left_eq_self _ volume y, integral_calderonDilate ht]

omit [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V] in
/-- Rescaled form of the Weak Boundedness Property for any bilinear functional `B` on real test
functions. -/
theorem bilinear_wbp_rescaled
    {B : 𝓓((⊤ : Opens V), ℝ) → 𝓓((⊤ : Opens V), ℝ) → ℂ}
    (hB_smul_left : ∀ (c : ℝ) φ ψ, B (c • φ) ψ = (c : ℂ) * B φ ψ)
    (hB_smul_right : ∀ (c : ℝ) φ ψ, B φ (c • ψ) = (c : ℂ) * B φ ψ)
    {N : ℕ} {Cw : ℝ≥0}
    (hwbp : ∀ (x : V) (r : ℝ), 0 < r → ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
      tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      ‖B φ ψ‖ ≤ Cw * r ^ finrank ℝ V)
    {x : V} {r A1 A2 : ℝ} (hr : 0 < r) (hA1 : 0 < A1) (hA2 : 0 < A2)
    {φ ψ : 𝓓((⊤ : Opens V), ℝ)}
    (hφ_supp : tsupport (φ : V → ℝ) ⊆ closedBall x r)
    (hψ_supp : tsupport (ψ : V → ℝ) ⊆ closedBall x r)
    (hφ_d : ∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ A1 * r ^ (-(k : ℝ)))
    (hψ_d : ∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ A2 * r ^ (-(k : ℝ))) :
    ‖B φ ψ‖ ≤ (Cw : ℝ) * r ^ finrank ℝ V * A1 * A2 := by
  have h1_supp : tsupport ((A1⁻¹ • φ : 𝓓((⊤ : Opens V), ℝ)) : V → ℝ) ⊆ closedBall x r :=
    (tsupport_smul_subset_right (fun _ : V ↦ A1⁻¹) (φ : V → ℝ)).trans hφ_supp
  have h2_supp : tsupport ((A2⁻¹ • ψ : 𝓓((⊤ : Opens V), ℝ)) : V → ℝ) ⊆ closedBall x r :=
    (tsupport_smul_subset_right (fun _ : V ↦ A2⁻¹) (ψ : V → ℝ)).trans hψ_supp
  have h1_d : ∀ k ≤ N, ∀ y : V,
      ‖iteratedFDeriv ℝ k ((A1⁻¹ • φ : 𝓓((⊤ : Opens V), ℝ)) : V → ℝ) y‖ ≤ r ^ (-(k : ℝ)) := by
    intro k hk y
    change ‖iteratedFDeriv ℝ k (A1⁻¹ • (φ : V → ℝ)) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (φ.contDiff.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hA1).le]
    calc A1⁻¹ * ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖
        ≤ A1⁻¹ * (A1 * r ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left (hφ_d k hk y) (by positivity)
      _ = r ^ (-(k : ℝ)) := by field_simp [hA1.ne']
  have h2_d : ∀ k ≤ N, ∀ y : V,
      ‖iteratedFDeriv ℝ k ((A2⁻¹ • ψ : 𝓓((⊤ : Opens V), ℝ)) : V → ℝ) y‖ ≤ r ^ (-(k : ℝ)) := by
    intro k hk y
    change ‖iteratedFDeriv ℝ k (A2⁻¹ • (ψ : V → ℝ)) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (ψ.contDiff.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hA2).le]
    calc A2⁻¹ * ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖
        ≤ A2⁻¹ * (A2 * r ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left (hψ_d k hk y) (by positivity)
      _ = r ^ (-(k : ℝ)) := by field_simp [hA2.ne']
  have hbound := hwbp x r hr (A1⁻¹ • φ) (A2⁻¹ • ψ) h1_supp h2_supp h1_d h2_d
  rw [hB_smul_left, hB_smul_right, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr hA1).le, Real.norm_of_nonneg (inv_pos.mpr hA2).le] at hbound
  calc ‖B φ ψ‖ = (A1⁻¹ * (A2⁻¹ * ‖B φ ψ‖)) * A1 * A2 := by field_simp [hA1.ne', hA2.ne']
    _ ≤ ((Cw : ℝ) * r ^ finrank ℝ V) * A1 * A2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hA1.le) hA2.le

end WaveletDerivBounds

section WaveletMatrixDecay

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
private lemma czKernel_const_left_cancel_integrable {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) {φ ψ : 𝓓((⊤ : Opens V), ℝ)} {x : V} {d : ℝ}
    (hd : 0 < d) (hdist : ∀ v ∈ tsupport (φ : V → ℝ), d ≤ dist x v)
    (hmean : ∫ u : V, ψ u = 0) :
    Integrable (fun p : V × V ↦ K x p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ))
      ((volume : Measure V).prod (volume : Measure V)) ∧
    ∫ p : V × V, K x p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ)
      ∂((volume : Measure V).prod (volume : Measure V)) = 0 := by
  set n := finrank ℝ V
  have hK_meas : StronglyMeasurable (fun v : V ↦ K x v) :=
    hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)
  have hφ_int : Integrable (fun v : V ↦ K x v * (φ v : ℂ)) volume := by
    have hdom : Integrable (fun v : V ↦ (C₀ : ℝ) * d ^ (-(n : ℝ)) * ‖φ v‖) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _
    refine hdom.mono'
      (hK_meas.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp φ.continuous).aestronglyMeasurable)
      (.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ tsupport (φ : V → ℝ)
    · have hdv : d ≤ dist x v := hdist v hv
      have hne : x ≠ v := fun heq ↦ by subst heq; simp only [dist_self] at hdv; linarith
      have hsz := hK.2.2.2.1 x v hne
      have hpow : dist x v ^ (-(n : ℝ)) ≤ d ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hd hdv (neg_nonpos.mpr (Nat.cast_nonneg n))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (hsz.trans (mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg C₀))) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero, mul_zero, norm_zero,
        norm_zero, mul_zero]
  have hψ_int : Integrable (fun u : V ↦ (ψ u : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ψ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hprod : Integrable (fun p : V × V ↦ (ψ p.1 : ℂ) * (K x p.2 * (φ p.2 : ℂ)))
      ((volume : Measure V).prod (volume : Measure V)) :=
    hψ_int.mul_prod hφ_int
  have hprod' : Integrable (fun p : V × V ↦ K x p.2 * (φ p.2 : ℂ) * (ψ p.1 : ℂ))
      ((volume : Measure V).prod (volume : Measure V)) :=
    hprod.congr (.of_forall fun p ↦ by ring)
  refine ⟨hprod', ?_⟩
  rw [integral_prod_symm _ hprod']
  have hinner : ∀ v : V, ∫ u : V, K x v * (φ v : ℂ) * (ψ u : ℂ) = 0 := fun v ↦ by
    rw [integral_const_mul, integral_complex_ofReal, hmean, Complex.ofReal_zero, mul_zero]
  simp_rw [hinner]
  exact integral_zero _ _

private lemma bilinear_wavelet_matrix_decay_far
    {B : 𝓓((⊤ : Opens V), ℝ) → 𝓓((⊤ : Opens V), ℝ) → ℂ}
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ)
    (hrep : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      B φ ψ = ∫ u : V, ∫ v : V, K u v * (φ v : ℂ) * (ψ u : ℂ))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {x y : V} (hfar : 4 * t ≤ dist x y) :
    ‖B (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
      (C : ℝ) * (2 : ℝ) ^ finrank ℝ V * (∫ u : V, ‖calderonPsi u‖) ^ 2 *
        (s / t) ^ δ * (t ^ δ / (t + dist x y) ^ ((finrank ℝ V : ℝ) + δ)) := by
  set n := finrank ℝ V
  have ht : 0 < t := hs.trans_le hst
  have hδ : 0 < δ := hK.2.2.1
  set ψt := calderonPsiTest t y
  set ψs := calderonPsiTest s x
  have hdisj : Disjoint (tsupport (ψt : V → ℝ)) (tsupport (ψs : V → ℝ)) := by
    rw [Set.disjoint_left]
    intro z hzt hzs
    have h1 : dist z y ≤ t / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset ht y hzt)
    have h2 : dist z x ≤ s / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset hs x hzs)
    have htri := dist_triangle x z y
    rw [dist_comm x z] at htri
    linarith
  have hdist_x : ∀ v ∈ tsupport (ψt : V → ℝ), (7 / 2 : ℝ) * t ≤ dist x v := fun v hv ↦ by
    have hvy : dist v y ≤ t / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset ht y hv)
    have htri := dist_triangle x v y
    linarith
  have hi_main := czKernel_offDiagonal_integrable hK hdisj
  obtain ⟨hi_const, hzero_const⟩ := czKernel_const_left_cancel_integrable hK
    (by positivity : (0 : ℝ) < (7 / 2 : ℝ) * t) hdist_x (integral_calderonPsiTest hs x)
  have hdiff_eq : B ψt ψs =
      ∫ p : V × V, (K p.1 p.2 - K x p.2) * (ψt p.2 : ℂ) * (ψs p.1 : ℂ)
        ∂((volume : Measure V).prod (volume : Measure V)) := by
    rw [hrep ψt ψs hdisj, ← integral_prod _ hi_main, ← sub_zero (∫ p : V × V, _ ∂_),
      ← hzero_const, ← integral_sub hi_main hi_const]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    ring
  have hhi_diff : Integrable (fun p : V × V ↦
      (K p.1 p.2 - K x p.2) * (ψt p.2 : ℂ) * (ψs p.1 : ℂ))
      ((volume : Measure V).prod (volume : Measure V)) :=
    (hi_main.sub hi_const).congr (.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)
  set Kcoef : ℝ := (C : ℝ) * (2 : ℝ) ^ n * (s / t) ^ δ *
    (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ))
  have hKcoef_nn : 0 ≤ Kcoef := by
    have htd : 0 < t + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
    positivity
  have hpt : ∀ p : V × V,
      ‖(K p.1 p.2 - K x p.2) * (ψt p.2 : ℂ) * (ψs p.1 : ℂ)‖ ≤
        Kcoef * (‖ψs p.1‖ * ‖ψt p.2‖) := fun ⟨u, v⟩ ↦ by
    by_cases hu : u ∈ tsupport (ψs : V → ℝ)
    · by_cases hv : v ∈ tsupport (ψt : V → ℝ)
      · have hux : dist u x ≤ s / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset hs x hu)
        have hvy : dist v y ≤ t / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset ht y hv)
        have hxv_t : (7 / 2 : ℝ) * t ≤ dist x v := hdist_x v hv
        have h2lt : 2 * dist u x < dist x v := by linarith
        have hsm := hK.2.2.2.2.2 u x v h2lt
        have hxv_sum : (1 / 2 : ℝ) * (t + dist x y) ≤ dist x v := by
          have htri := dist_triangle x v y
          linarith
        have htd : 0 < t + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
        have h1 : dist u x ^ δ ≤ (s / 2) ^ δ :=
          Real.rpow_le_rpow dist_nonneg hux hδ.le
        have h2 : dist x v ^ (-((n : ℝ) + δ)) ≤
            ((1 / 2 : ℝ) * (t + dist x y)) ^ (-((n : ℝ) + δ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hxv_sum (neg_nonpos.mpr (by positivity))
        have hpow : (s / 2) ^ δ * ((1 / 2 : ℝ) * (t + dist x y)) ^ (-((n : ℝ) + δ)) =
            (2 : ℝ) ^ n * (s / t) ^ δ * (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ)) := by
          rw [Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) htd.le,
            Real.rpow_neg htd.le, Real.div_rpow hs.le ht.le,
            show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          have h2δ : (2 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
          have htδ : t ^ δ ≠ 0 := (Real.rpow_pos_of_pos ht δ).ne'
          field_simp [h2δ, htδ]
        have hKbd : ‖K u v - K x v‖ ≤ Kcoef := by
          calc ‖K u v - K x v‖
              ≤ (C : ℝ) * (dist u x ^ δ * dist x v ^ (-((n : ℝ) + δ))) := hsm
            _ ≤ (C : ℝ) * ((s / 2) ^ δ * ((1 / 2 : ℝ) * (t + dist x y)) ^ (-((n : ℝ) + δ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (Real.rpow_nonneg dist_nonneg _) (by positivity))
                  (NNReal.coe_nonneg C)
            _ = Kcoef := by rw [hpow]; dsimp only [Kcoef]; ring
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        calc ‖K u v - K x v‖ * ‖ψt v‖ * ‖ψs u‖
            = ‖K u v - K x v‖ * (‖ψs u‖ * ‖ψt v‖) := by ring
          _ ≤ Kcoef * (‖ψs u‖ * ‖ψt v‖) :=
              mul_le_mul_of_nonneg_right hKbd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · rw [image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero, mul_zero, zero_mul,
          norm_zero, norm_zero, mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hu, Complex.ofReal_zero, mul_zero, norm_zero,
        norm_zero, zero_mul, mul_zero]
  have hnorm_prod : Integrable (fun p : V × V ↦ ‖ψs p.1‖ * ‖ψt p.2‖)
      ((volume : Measure V).prod (volume : Measure V)) :=
    (ψs.continuous.integrable_of_hasCompactSupport ψs.hasCompactSupport).norm.mul_prod
      (ψt.continuous.integrable_of_hasCompactSupport ψt.hasCompactSupport).norm
  rw [hdiff_eq]
  calc ‖∫ p : V × V, (K p.1 p.2 - K x p.2) * (ψt p.2 : ℂ) * (ψs p.1 : ℂ)
          ∂((volume : Measure V).prod (volume : Measure V))‖
      ≤ ∫ p : V × V, ‖(K p.1 p.2 - K x p.2) * (ψt p.2 : ℂ) * (ψs p.1 : ℂ)‖
          ∂((volume : Measure V).prod (volume : Measure V)) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : V × V, Kcoef * (‖ψs p.1‖ * ‖ψt p.2‖)
          ∂((volume : Measure V).prod (volume : Measure V)) :=
        integral_mono hhi_diff.norm (hnorm_prod.const_mul Kcoef) hpt
    _ = Kcoef * ∫ p : V × V, ‖ψs p.1‖ * ‖ψt p.2‖
          ∂((volume : Measure V).prod (volume : Measure V)) :=
        integral_const_mul _ _
    _ = Kcoef * ((∫ u : V, ‖ψs u‖) * (∫ v : V, ‖ψt v‖)) := by
        rw [integral_prod_mul (f := fun u : V ↦ ‖ψs u‖) (g := fun v : V ↦ ‖ψt v‖)]
    _ = (C : ℝ) * (2 : ℝ) ^ n * (∫ u : V, ‖calderonPsi u‖) ^ 2 *
          (s / t) ^ δ * (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ)) := by
        rw [integral_norm_calderonPsiTest hs x, integral_norm_calderonPsiTest ht y]
        dsimp only [Kcoef]; ring

private lemma bilinear_wavelet_matrix_decay_near
    {B : 𝓓((⊤ : Opens V), ℝ) → 𝓓((⊤ : Opens V), ℝ) → ℂ}
    (hB_add : ∀ φ₁ φ₂ ψ, B (φ₁ + φ₂) ψ = B φ₁ ψ + B φ₂ ψ)
    (hB_smul_left : ∀ (c : ℝ) φ ψ, B (c • φ) ψ = (c : ℂ) * B φ ψ)
    (hB_smul_right : ∀ (c : ℝ) φ ψ, B φ (c • ψ) = (c : ℂ) * B φ ψ)
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hδ_half : δ ≤ (1 / 2 : ℝ))
    (hrep : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      B φ ψ = ∫ u : V, ∫ v : V, K u v * (φ v : ℂ) * (ψ u : ℂ))
    {N : ℕ} {Cw : ℝ≥0}
    (hwbp : ∀ (x : V) (r : ℝ), 0 < r → ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
      tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      ‖B φ ψ‖ ≤ Cw * r ^ finrank ℝ V)
    (hB1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      B η ψ + ∫ u : V, ∫ v : V, (K u v - K x₀ v) * (1 - (η v : ℂ)) * (ψ u : ℂ) = 0)
    {M_ψ M_lip D_η : ℝ} (hM_ψ0 : 0 < M_ψ) (hM_lip0 : 0 < M_lip) (hD_η0 : 0 < D_η)
    (hM_ψ : ∀ k ≤ N, ∀ {t : ℝ}, 0 < t → ∀ y u : V,
      ‖iteratedFDeriv ℝ k (calderonPsiTest t y : V → ℝ) u‖ ≤
        M_ψ * (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)))
    (hM_lip : ∀ {t : ℝ}, 0 < t → ∀ y u v : V,
      ‖calderonPsiTest t y u - calderonPsiTest t y v‖ ≤
        M_lip * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist u v)
    (hD_η : ∀ k ≤ N, ∀ {s : ℝ}, 0 < s → ∀ x u : V,
      ‖iteratedFDeriv ℝ k (scaledCutoffTest s x : V → ℝ) u‖ ≤ D_η * s ^ (-(k : ℝ)))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {x y : V} (hnear : dist x y < 4 * t) :
    ‖B (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
      (5 : ℝ) ^ ((finrank ℝ V : ℝ) + δ) *
        ((Cw : ℝ) * (4 : ℝ) ^ finrank ℝ V * (32 : ℝ) ^ N *
            (max (4 * M_lip) M_ψ * D_η) * M_ψ +
          (∫ u : V, ‖calderonPsi u‖) * (C : ℝ) * (finrank ℝ V : ℝ) *
            (volume (ball (0 : V) 1)).toReal *
            (M_lip / (1 - δ) + 2 * M_ψ / δ)) *
        (s / t) ^ δ * (t ^ δ / (t + dist x y) ^ ((finrank ℝ V : ℝ) + δ)) := by
  set n := finrank ℝ V
  have ht : 0 < t := hs.trans_le hst
  have hδ : 0 < δ := hK.2.2.1
  have hst_le1 : s / t ≤ 1 := (div_le_one ht).mpr hst
  have hst_pos : 0 < s / t := div_pos hs ht
  set ψt := calderonPsiTest t y
  set ψs := calderonPsiTest s x
  set η := scaledCutoffTest s x
  set c : ℝ := ψt x
  set g₁ : 𝓓((⊤ : Opens V), ℝ) :=
    { toFun := fun v ↦ (ψt v - c) * η v
      contDiff' := (ψt.contDiff.sub contDiff_const).mul η.contDiff
      hasCompactSupport' := η.hasCompactSupport.mul_left
      tsupport_subset' := subset_univ _ }
  set g₂ : 𝓓((⊤ : Opens V), ℝ) :=
    { toFun := fun v ↦ ψt v * (1 - η v)
      contDiff' := ψt.contDiff.mul (contDiff_const.sub η.contDiff)
      hasCompactSupport' := ψt.hasCompactSupport.mul_right
      tsupport_subset' := subset_univ _ }
  have hψt_eq : ψt = c • η + g₁ + g₂ := by
    ext v
    change ψt v = c * η v + (ψt v - c) * η v + ψt v * (1 - η v)
    ring
  have hB_split : B ψt ψs = B g₁ ψs + ((c : ℂ) * B η ψs + B g₂ ψs) := by
    conv_lhs => rw [hψt_eq]
    rw [hB_add, hB_add, hB_smul_left]; ring
  set Kg : ℝ := max (4 * M_lip) M_ψ * D_η
  have hKg0 : 0 < Kg := mul_pos (lt_of_lt_of_le hM_ψ0 (le_max_right _ _)) hD_η0
  have hTermA : ‖B g₁ ψs‖ ≤
      (Cw : ℝ) * (4 : ℝ) ^ n * (32 : ℝ) ^ N * Kg * M_ψ * (s / t) ^ δ * (t ^ n)⁻¹ := by
    set r : ℝ := 4 * s
    have hr : 0 < r := by positivity
    set A1 : ℝ := (8 : ℝ) ^ N * Kg * (s / t) * (t ^ n)⁻¹
    set A2 : ℝ := M_ψ * (4 : ℝ) ^ N * (s ^ n)⁻¹
    have hA1 : 0 < A1 := by positivity
    have hA2 : 0 < A2 := by positivity
    have hg1_supp : tsupport (g₁ : V → ℝ) ⊆ closedBall x r :=
      (tsupport_mul_subset_right (f := fun v : V ↦ ψt v - c) (g := (η : V → ℝ))).trans
        (tsupport_scaledCutoffTest_subset hs x)
    have hψs_supp : tsupport (ψs : V → ℝ) ⊆ closedBall x r :=
      (tsupport_calderonPsiTest_subset hs x).trans (closedBall_subset_closedBall (by linarith))
    have hψs_d : ∀ k ≤ N, ∀ u : V,
        ‖iteratedFDeriv ℝ k (ψs : V → ℝ) u‖ ≤ A2 * r ^ (-(k : ℝ)) := by
      intro k hk u
      have h1 := hM_ψ k hk hs x u
      have hrk : s ^ (-(k : ℝ)) = (4 : ℝ) ^ k * r ^ (-(k : ℝ)) := by
        dsimp only [r]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
        have h4k : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [h4k]
      have h4le : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
      calc ‖iteratedFDeriv ℝ k (ψs : V → ℝ) u‖
          ≤ M_ψ * (s ^ n)⁻¹ * s ^ (-(k : ℝ)) := h1
        _ = M_ψ * (4 : ℝ) ^ k * (s ^ n)⁻¹ * r ^ (-(k : ℝ)) := by rw [hrk]; ring
        _ ≤ M_ψ * (4 : ℝ) ^ N * (s ^ n)⁻¹ * r ^ (-(k : ℝ)) := by gcongr
    have hg1_d : ∀ k ≤ N, ∀ u : V,
        ‖iteratedFDeriv ℝ k (g₁ : V → ℝ) u‖ ≤ A1 * r ^ (-(k : ℝ)) := by
      intro k hk u
      by_cases hu : u ∈ closedBall x r
      · have hdist_u : dist u x ≤ 4 * s := mem_closedBall.mp hu
        have hmul := norm_iteratedFDeriv_mul_le (f := fun v : V ↦ ψt v - c)
          (ψt.contDiff.sub contDiff_const) η.contDiff u (n := k) (by simp)
        have hterm : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v : V ↦ ψt v - c) u‖ *
              ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) u‖ ≤
              (k.choose i : ℝ) * (Kg * (s / t) * (t ^ n)⁻¹ * s ^ (-(k : ℝ))) := by
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hki : k - i ≤ N := (Nat.sub_le k i).trans hk
          have hη_bd := hD_η (k - i) hki hs x u
          have hf_bd : ‖iteratedFDeriv ℝ i (fun v : V ↦ ψt v - c) u‖ ≤
              max (4 * M_lip) M_ψ * (s / t) * (t ^ n)⁻¹ * s ^ (-(i : ℝ)) := by
            cases i with
            | zero =>
              rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
              have hlip := hM_lip ht y u x
              calc ‖ψt u - c‖
                  ≤ M_lip * (t ^ n)⁻¹ * t⁻¹ * dist u x := hlip
                _ ≤ M_lip * (t ^ n)⁻¹ * t⁻¹ * (4 * s) :=
                    mul_le_mul_of_nonneg_left hdist_u (by positivity)
                _ = (4 * M_lip) * (s / t) * (t ^ n)⁻¹ := by ring
                _ ≤ max (4 * M_lip) M_ψ * (s / t) * (t ^ n)⁻¹ := by
                    gcongr; exact le_max_left _ _
            | succ j =>
              have hsub_eq : iteratedFDeriv ℝ (j + 1) (fun v : V ↦ ψt v - c) u =
                  iteratedFDeriv ℝ (j + 1) (ψt : V → ℝ) u := by
                have hfun : (fun v : V ↦ ψt v - c) = (ψt : V → ℝ) - (fun _ : V ↦ c) := rfl
                rw [hfun, iteratedFDeriv_sub_apply (ψt.contDiff.contDiffAt.of_le (by simp))
                  contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),
                  Pi.zero_apply, sub_zero]
              rw [hsub_eq]
              have hd := hM_ψ (j + 1) (hik.trans hk) ht y u
              have ht_le : t ^ (-(j : ℝ)) ≤ s ^ (-(j : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hs hst (neg_nonpos.mpr (Nat.cast_nonneg j))
              have hpow_t : t ^ (-((j + 1 : ℕ) : ℝ)) = t⁻¹ * t ^ (-(j : ℝ)) := by
                rw [Nat.cast_succ, show -((j : ℝ) + 1) = -1 + -(j : ℝ) by ring,
                  Real.rpow_add ht, Real.rpow_neg_one]
              have hpow_s : (s / t) * s ^ (-((j + 1 : ℕ) : ℝ)) = t⁻¹ * s ^ (-(j : ℝ)) := by
                rw [Nat.cast_succ, show -((j : ℝ) + 1) = -1 + -(j : ℝ) by ring,
                  Real.rpow_add hs, Real.rpow_neg_one]
                field_simp [hs.ne', ht.ne']
              calc ‖iteratedFDeriv ℝ (j + 1) (ψt : V → ℝ) u‖
                  ≤ M_ψ * (t ^ n)⁻¹ * (t⁻¹ * t ^ (-(j : ℝ))) := by rw [← hpow_t]; exact hd
                _ ≤ M_ψ * (t ^ n)⁻¹ * (t⁻¹ * s ^ (-(j : ℝ))) := by gcongr
                _ = M_ψ * (s / t) * (t ^ n)⁻¹ * s ^ (-((j + 1 : ℕ) : ℝ)) := by
                    rw [← hpow_s]; ring
                _ ≤ max (4 * M_lip) M_ψ * (s / t) * (t ^ n)⁻¹ * s ^ (-((j + 1 : ℕ) : ℝ)) := by
                    gcongr; exact le_max_right _ _
          have hpow_add : s ^ (-(i : ℝ)) * s ^ (-((k - i : ℕ) : ℝ)) = s ^ (-(k : ℝ)) := by
            rw [← Real.rpow_add hs, Nat.cast_sub hik]
            congr 1; ring
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v : V ↦ ψt v - c) u‖ *
                ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) u‖
              ≤ (k.choose i : ℝ) *
                  (max (4 * M_lip) M_ψ * (s / t) * (t ^ n)⁻¹ * s ^ (-(i : ℝ))) *
                  (D_η * s ^ (-((k - i : ℕ) : ℝ))) := by gcongr
            _ = (k.choose i : ℝ) *
                  (Kg * (s / t) * (t ^ n)⁻¹ * (s ^ (-(i : ℝ)) * s ^ (-((k - i : ℕ) : ℝ)))) := by
                  dsimp only [Kg]; ring
            _ = (k.choose i : ℝ) * (Kg * (s / t) * (t ^ n)⁻¹ * s ^ (-(k : ℝ))) := by
                  rw [hpow_add]
        have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        have hrk : s ^ (-(k : ℝ)) = (4 : ℝ) ^ k * r ^ (-(k : ℝ)) := by
          dsimp only [r]
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
          have h4k : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          field_simp [h4k]
        have h8le : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hk
        calc ‖iteratedFDeriv ℝ k (g₁ : V → ℝ) u‖
            ≤ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v : V ↦ ψt v - c) u‖ *
                  ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) u‖ := hmul
          _ ≤ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * (Kg * (s / t) * (t ^ n)⁻¹ * s ^ (-(k : ℝ))) :=
              Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
                (Kg * (s / t) * (t ^ n)⁻¹ * s ^ (-(k : ℝ))) := (Finset.sum_mul _ _ _).symm
          _ = (2 : ℝ) ^ k * (Kg * (s / t) * (t ^ n)⁻¹ * ((4 : ℝ) ^ k * r ^ (-(k : ℝ)))) := by
              rw [hsum_choose, hrk]
          _ = (8 : ℝ) ^ k * Kg * (s / t) * (t ^ n)⁻¹ * r ^ (-(k : ℝ)) := by
              rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]; ring
          _ ≤ (8 : ℝ) ^ N * Kg * (s / t) * (t ^ n)⁻¹ * r ^ (-(k : ℝ)) := by gcongr
      · have hnot : u ∉ tsupport (iteratedFDeriv ℝ k (g₁ : V → ℝ)) :=
          fun hm ↦ hu (hg1_supp (tsupport_iteratedFDeriv_subset k hm))
        rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
        positivity
    have hwbp_g1 := bilinear_wbp_rescaled hB_smul_left hB_smul_right hwbp hr hA1 hA2
      hg1_supp hψs_supp hg1_d hψs_d
    have hst_rpow : s / t ≤ (s / t) ^ δ := by
      have h1 := Real.rpow_le_rpow_of_exponent_ge hst_pos hst_le1 (by linarith : δ ≤ 1)
      simpa only [Real.rpow_one] using h1
    have hsn : s ^ n * (s ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hs n).ne'
    calc ‖B g₁ ψs‖
        ≤ (Cw : ℝ) * r ^ n * A1 * A2 := hwbp_g1
      _ = (Cw : ℝ) * (4 : ℝ) ^ n * (32 : ℝ) ^ N * Kg * M_ψ *
            (s ^ n * (s ^ n)⁻¹) * (s / t) * (t ^ n)⁻¹ := by
          dsimp only [r, A1, A2]
          rw [mul_pow, show (32 : ℝ) = 8 * 4 by norm_num, mul_pow]; ring
      _ = (Cw : ℝ) * (4 : ℝ) ^ n * (32 : ℝ) ^ N * Kg * M_ψ * (s / t) * (t ^ n)⁻¹ := by
          rw [hsn, mul_one]
      _ ≤ (Cw : ℝ) * (4 : ℝ) ^ n * (32 : ℝ) ^ N * Kg * M_ψ * (s / t) ^ δ * (t ^ n)⁻¹ := by
          gcongr
  have hTermB : ‖(c : ℂ) * B η ψs + B g₂ ψs‖ ≤
      (∫ u : V, ‖calderonPsi u‖) * (C : ℝ) * (n : ℝ) * (volume (ball (0 : V) 1)).toReal *
        (M_lip / (1 - δ) + 2 * M_ψ / δ) * (s / t) ^ δ * (t ^ n)⁻¹ := by
    have hψs_ball : tsupport (ψs : V → ℝ) ⊆ ball x s :=
      (tsupport_calderonPsiTest_subset hs x).trans (closedBall_subset_ball (by linarith))
    have hη_one : ∀ u ∈ ball x (2 * s), η u = 1 :=
      fun _ hu ↦ scaledCutoffTest_eq_one_of_mem_ball hs x hu
    have hg2_out : tsupport (g₂ : V → ℝ) ⊆ (ball x (2 * s))ᶜ := by
      refine closure_minimal (fun v hv ↦ ?_) isOpen_ball.isClosed_compl
      intro hmem
      rw [Function.mem_support] at hv
      exact hv (by change ψt v * (1 - η v) = 0; rw [hη_one v hmem, sub_self, mul_zero])
    have hdisj_g2 : Disjoint (tsupport (g₂ : V → ℝ)) (tsupport (ψs : V → ℝ)) := by
      rw [Set.disjoint_left]
      intro v hv2 hvs
      exact hg2_out hv2 ((tsupport_calderonPsiTest_subset hs x hvs).trans_lt
        (by linarith : s / 2 < 2 * s))
    have hdist_g2 : ∀ v ∈ tsupport (g₂ : V → ℝ), 2 * s ≤ dist x v := fun v hv ↦ by
      have hnot : v ∉ ball x (2 * s) := hg2_out hv
      rw [mem_ball, dist_comm] at hnot
      exact not_lt.mp hnot
    have hB1_eq := hB1 ψs η x s hs (integral_calderonPsiTest hs x) hψs_ball hη_one
    have hBη : B η ψs =
        -∫ u : V, ∫ v : V, (K u v - K x v) * (1 - (η v : ℂ)) * (ψs u : ℂ) :=
      eq_neg_of_add_eq_zero_left hB1_eq
    have hi_g2_main := czKernel_offDiagonal_integrable hK hdisj_g2
    obtain ⟨hi_g2_const, hzero_g2_const⟩ := czKernel_const_left_cancel_integrable hK
      (by positivity : (0 : ℝ) < 2 * s) hdist_g2 (integral_calderonPsiTest hs x)
    have hi_g2_diff : Integrable (fun p : V × V ↦
        (K p.1 p.2 - K x p.2) * (g₂ p.2 : ℂ) * (ψs p.1 : ℂ))
        ((volume : Measure V).prod (volume : Measure V)) :=
      (hi_g2_main.sub hi_g2_const).congr (.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)
    have hBg2 : B g₂ ψs =
        ∫ u : V, ∫ v : V, (K u v - K x v) * (g₂ v : ℂ) * (ψs u : ℂ) := by
      rw [hrep g₂ ψs hdisj_g2, ← integral_prod _ hi_g2_main, ← sub_zero (∫ p : V × V, _ ∂_),
        ← hzero_g2_const, ← integral_sub hi_g2_main hi_g2_const, ← integral_prod _ hi_g2_diff]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [Pi.sub_apply]; ring
    have hi_η := czKernel_tail_integrable hK hs hψs_ball hη_one
    have hi_g2_slice : ∀ u : V,
        Integrable (fun v : V ↦ (K u v - K x v) * (g₂ v : ℂ) * (ψs u : ℂ)) volume := fun u ↦ by
      by_cases hu : u ∈ tsupport (ψs : V → ℝ)
      · have hux : dist u x ≤ s / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset hs x hu)
        have hmeas : StronglyMeasurable (fun v : V ↦ K u v - K x v) :=
          (hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub
            (hK.2.1.comp_measurable (measurable_const.prodMk measurable_id))
        set Mbd : ℝ := (C : ℝ) * (s / 2) ^ δ * (2 * s) ^ (-((n : ℝ) + δ)) * ‖ψs u‖
        have hdom : Integrable (fun v : V ↦ Mbd * ‖g₂ v‖) volume :=
          (g₂.continuous.integrable_of_hasCompactSupport g₂.hasCompactSupport).norm.const_mul _
        refine hdom.mono'
          ((hmeas.aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp g₂.continuous).aestronglyMeasurable).mul
            aestronglyMeasurable_const)
          (.of_forall fun v ↦ ?_)
        by_cases hv : v ∈ tsupport (g₂ : V → ℝ)
        · have hxv : 2 * s ≤ dist x v := hdist_g2 v hv
          have h2lt : 2 * dist u x < dist x v := by linarith
          have hsm := hK.2.2.2.2.2 u x v h2lt
          have h1 : dist u x ^ δ ≤ (s / 2) ^ δ := Real.rpow_le_rpow dist_nonneg hux hδ.le
          have h2 : dist x v ^ (-((n : ℝ) + δ)) ≤ (2 * s) ^ (-((n : ℝ) + δ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hxv (neg_nonpos.mpr (by positivity))
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
          calc ‖K u v - K x v‖ * ‖g₂ v‖ * ‖ψs u‖
              ≤ ((C : ℝ) * ((s / 2) ^ δ * (2 * s) ^ (-((n : ℝ) + δ)))) * ‖g₂ v‖ * ‖ψs u‖ := by
                gcongr
                exact hsm.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (Real.rpow_nonneg dist_nonneg _) (by positivity))
                  (NNReal.coe_nonneg C))
            _ = Mbd * ‖g₂ v‖ := by dsimp only [Mbd]; ring
        · rw [image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero, mul_zero, zero_mul,
            norm_zero, norm_zero, mul_zero]
      · have h0 : (fun v : V ↦ (K u v - K x v) * (g₂ v : ℂ) * (ψs u : ℂ)) = 0 := by
          ext v; rw [image_eq_zero_of_notMem_tsupport hu, Complex.ofReal_zero, mul_zero]; rfl
        rw [h0]; exact integrable_zero _ _ _
    have hcomb_eq : (c : ℂ) * B η ψs + B g₂ ψs =
        ∫ u : V, ∫ v : V,
          (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ) := by
      rw [hBη, hBg2, mul_neg, neg_add_eq_sub, ← integral_const_mul,
        ← integral_sub hi_g2_diff.integral_prod_left (hi_η.2.const_mul (c : ℂ))]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_sub (hi_g2_slice u) ((hi_η.1 u).const_mul (c : ℂ))]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      change (K u v - K x v) * ((ψt v * (1 - η v) : ℝ) : ℂ) * (ψs u : ℂ) -
          (c : ℂ) * ((K u v - K x v) * (1 - (η v : ℂ)) * (ψs u : ℂ)) =
        (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)
      push_cast; ring
    have hi_comb_outer : Integrable (fun u : V ↦ ∫ v : V,
        (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)) volume := by
      refine (hi_g2_diff.integral_prod_left.sub (hi_η.2.const_mul (c : ℂ))).congr
        (.of_forall fun u ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← integral_const_mul, ← integral_sub (hi_g2_slice u) ((hi_η.1 u).const_mul (c : ℂ))]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      change (K u v - K x v) * ((ψt v * (1 - η v) : ℝ) : ℂ) * (ψs u : ℂ) -
          (c : ℂ) * ((K u v - K x v) * (1 - (η v : ℂ)) * (ψs u : ℂ)) = _
      push_cast; ring
    set vol1 : ℝ := (volume (ball (0 : V) 1)).toReal
    set Cinner : ℝ := (C : ℝ) * (n : ℝ) * vol1 * (M_lip / (1 - δ) + 2 * M_ψ / δ) *
      (s / t) ^ δ * (t ^ n)⁻¹
    have hinner_bd : ∀ u : V,
        ‖∫ v : V, (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ ≤
          Cinner * ‖ψs u‖ := fun u ↦ by
      by_cases hu : u ∈ tsupport (ψs : V → ℝ)
      · have hux : dist u x ≤ s / 2 := mem_closedBall.mp (tsupport_calderonPsiTest_subset hs x hu)
        have hi_u : Integrable (fun v : V ↦
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)) volume := by
          refine ((hi_g2_slice u).sub ((hi_η.1 u).const_mul (c : ℂ))).congr (.of_forall fun v ↦ ?_)
          change (K u v - K x v) * ((ψt v * (1 - η v) : ℝ) : ℂ) * (ψs u : ℂ) -
              (c : ℂ) * ((K u v - K x v) * (1 - (η v : ℂ)) * (ψs u : ℂ)) = _
          push_cast; ring
        rw [← integral_add_compl (s := ball x t) measurableSet_ball hi_u]
        have hball : ‖∫ v in ball x t,
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ ≤
            ((C : ℝ) * (n : ℝ) * vol1 * (M_lip / (1 - δ)) * (s / t) ^ δ * (t ^ n)⁻¹) *
              ‖ψs u‖ := by
          set α : ℝ := (n : ℝ) + δ - 1
          have hα_lt : α < (n : ℝ) := by dsimp only [α]; linarith
          have hi_α := integrableOn_dist_rpow_neg_ball x t hα_lt
          set K1 : ℝ := (C : ℝ) * s ^ δ * M_lip * (t ^ n)⁻¹ * t⁻¹ * ‖ψs u‖
          calc ‖∫ v in ball x t,
                  (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖
              ≤ ∫ v in ball x t,
                  ‖(K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ v in ball x t, K1 * dist v x ^ (-α) := by
                refine setIntegral_mono_on hi_u.integrableOn.norm (hi_α.const_mul K1)
                  measurableSet_ball fun v _ ↦ ?_
                by_cases hvs : v ∈ ball x (2 * s)
                · rw [hη_one v hvs, Complex.ofReal_one, sub_self, mul_zero, zero_mul, norm_zero]
                  exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
                · have hxv : 2 * s ≤ dist x v := by
                    rw [mem_ball, dist_comm] at hvs; exact not_lt.mp hvs
                  have hvx_pos : 0 < dist v x := by rw [dist_comm]; linarith
                  have h2lt : 2 * dist u x < dist x v := by linarith
                  have hsm := hK.2.2.2.2.2 u x v h2lt
                  have hdu : dist u x ^ δ ≤ s ^ δ :=
                    Real.rpow_le_rpow dist_nonneg (by linarith) hδ.le
                  have hη_bd : ‖(1 : ℂ) - (η v : ℂ)‖ ≤ 1 := by
                    rw [show (1 : ℂ) - (η v : ℂ) = ((1 - η v : ℝ) : ℂ) by push_cast; rfl,
                      Complex.norm_real, Real.norm_of_nonneg
                        (sub_nonneg.mpr (scaledCutoffTest_le_one s x v))]
                    linarith [scaledCutoffTest_nonneg s x v]
                  have hlip := hM_lip ht y v x
                  have hpow : dist v x ^ (-((n : ℝ) + δ)) * dist v x = dist v x ^ (-α) := by
                    rw [show dist v x ^ (-((n : ℝ) + δ)) * dist v x =
                          dist v x ^ (-((n : ℝ) + δ)) * dist v x ^ (1 : ℝ) by rw [Real.rpow_one],
                      ← Real.rpow_add hvx_pos]
                    congr 1; dsimp only [α]; ring
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
                  calc ‖K u v - K x v‖ * ‖ψt v - c‖ * ‖(1 : ℂ) - (η v : ℂ)‖ * ‖ψs u‖
                      ≤ ((C : ℝ) * (s ^ δ * dist v x ^ (-((n : ℝ) + δ)))) *
                          (M_lip * (t ^ n)⁻¹ * t⁻¹ * dist v x) * 1 * ‖ψs u‖ := by
                        gcongr
                        rw [dist_comm v x]
                        exact hsm.trans (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hdu (Real.rpow_nonneg dist_nonneg _))
                          (NNReal.coe_nonneg C))
                    _ = K1 * (dist v x ^ (-((n : ℝ) + δ)) * dist v x) := by dsimp only [K1]; ring
                    _ = K1 * dist v x ^ (-α) := by rw [hpow]
            _ = K1 * ∫ v in ball x t, dist v x ^ (-α) := integral_const_mul _ _
            _ = ((C : ℝ) * (n : ℝ) * vol1 * (M_lip / (1 - δ)) * (s / t) ^ δ * (t ^ n)⁻¹) *
                  ‖ψs u‖ := by
                rw [integral_dist_rpow_neg_ball x ht hα_lt]
                have hna : (n : ℝ) - α = 1 - δ := by dsimp only [α]; ring
                rw [hna, Real.div_rpow hs.le ht.le]
                have ht_pow : t⁻¹ * t ^ (1 - δ) = (t ^ δ)⁻¹ := by
                  rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]
                  congr 1; ring
                dsimp only [K1, vol1]
                calc (C : ℝ) * s ^ δ * M_lip * (t ^ n)⁻¹ * t⁻¹ * ‖ψs u‖ *
                      ((n : ℝ) * (volume (ball (0 : V) 1)).toReal / (1 - δ) * t ^ (1 - δ))
                    = (C : ℝ) * (n : ℝ) * (volume (ball (0 : V) 1)).toReal *
                        (M_lip / (1 - δ)) * s ^ δ * (t⁻¹ * t ^ (1 - δ)) *
                        (t ^ n)⁻¹ * ‖ψs u‖ := by ring
                  _ = (C : ℝ) * (n : ℝ) * (volume (ball (0 : V) 1)).toReal *
                        (M_lip / (1 - δ)) * (s ^ δ / t ^ δ) * (t ^ n)⁻¹ * ‖ψs u‖ := by
                      rw [ht_pow, div_eq_mul_inv]; ring
        have hcompl : ‖∫ v in (ball x t)ᶜ,
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ ≤
            ((C : ℝ) * (n : ℝ) * vol1 * (2 * M_ψ / δ) * (s / t) ^ δ * (t ^ n)⁻¹) *
              ‖ψs u‖ := by
          have hi_c := integrableOn_dist_rpow_neg_compl_ball x ht hδ
          set K2 : ℝ := (C : ℝ) * s ^ δ * (2 * M_ψ * (t ^ n)⁻¹) * ‖ψs u‖
          calc ‖∫ v in (ball x t)ᶜ,
                  (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖
              ≤ ∫ v in (ball x t)ᶜ,
                  ‖(K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ v in (ball x t)ᶜ, K2 * dist v x ^ (-((n : ℝ) + δ)) := by
                refine setIntegral_mono_on hi_u.integrableOn.norm (hi_c.const_mul K2)
                  measurableSet_ball.compl fun v hv ↦ ?_
                by_cases hvs : v ∈ ball x (2 * s)
                · rw [hη_one v hvs, Complex.ofReal_one, sub_self, mul_zero, zero_mul, norm_zero]
                  exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
                · have hxv : 2 * s ≤ dist x v := by
                    rw [mem_ball, dist_comm] at hvs; exact not_lt.mp hvs
                  have h2lt : 2 * dist u x < dist x v := by linarith
                  have hsm := hK.2.2.2.2.2 u x v h2lt
                  have hdu : dist u x ^ δ ≤ s ^ δ :=
                    Real.rpow_le_rpow dist_nonneg (by linarith) hδ.le
                  have hη_bd : ‖(1 : ℂ) - (η v : ℂ)‖ ≤ 1 := by
                    rw [show (1 : ℂ) - (η v : ℂ) = ((1 - η v : ℝ) : ℂ) by push_cast; rfl,
                      Complex.norm_real, Real.norm_of_nonneg
                        (sub_nonneg.mpr (scaledCutoffTest_le_one s x v))]
                    linarith [scaledCutoffTest_nonneg s x v]
                  have hψ0 : ∀ z : V, ‖ψt z‖ ≤ M_ψ * (t ^ n)⁻¹ := fun z ↦ by
                    have h0 := hM_ψ 0 (Nat.zero_le N) ht y z
                    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero,
                      Real.rpow_zero, mul_one] using h0
                  have hdiff_bd : ‖ψt v - c‖ ≤ 2 * M_ψ * (t ^ n)⁻¹ := by
                    calc ‖ψt v - ψt x‖ ≤ ‖ψt v‖ + ‖ψt x‖ := norm_sub_le _ _
                      _ ≤ M_ψ * (t ^ n)⁻¹ + M_ψ * (t ^ n)⁻¹ := add_le_add (hψ0 v) (hψ0 x)
                      _ = 2 * M_ψ * (t ^ n)⁻¹ := by ring
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
                  calc ‖K u v - K x v‖ * ‖ψt v - c‖ * ‖(1 : ℂ) - (η v : ℂ)‖ * ‖ψs u‖
                      ≤ ((C : ℝ) * (s ^ δ * dist v x ^ (-((n : ℝ) + δ)))) *
                          (2 * M_ψ * (t ^ n)⁻¹) * 1 * ‖ψs u‖ := by
                        gcongr
                        rw [dist_comm v x]
                        exact hsm.trans (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hdu (Real.rpow_nonneg dist_nonneg _))
                          (NNReal.coe_nonneg C))
                    _ = K2 * dist v x ^ (-((n : ℝ) + δ)) := by dsimp only [K2]; ring
            _ = K2 * ∫ v in (ball x t)ᶜ, dist v x ^ (-((n : ℝ) + δ)) := integral_const_mul _ _
            _ = ((C : ℝ) * (n : ℝ) * vol1 * (2 * M_ψ / δ) * (s / t) ^ δ * (t ^ n)⁻¹) *
                  ‖ψs u‖ := by
                rw [integral_dist_rpow_neg_compl_ball x ht hδ, Real.div_rpow hs.le ht.le,
                  Real.rpow_neg ht.le, div_eq_mul_inv]
                dsimp only [K2, vol1]; ring
        calc ‖(∫ v in ball x t,
                (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)) +
                ∫ v in (ball x t)ᶜ,
                  (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖
            ≤ ‖∫ v in ball x t,
                (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ +
              ‖∫ v in (ball x t)ᶜ,
                (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ ((C : ℝ) * (n : ℝ) * vol1 * (M_lip / (1 - δ)) * (s / t) ^ δ * (t ^ n)⁻¹) * ‖ψs u‖ +
              ((C : ℝ) * (n : ℝ) * vol1 * (2 * M_ψ / δ) * (s / t) ^ δ * (t ^ n)⁻¹) * ‖ψs u‖ :=
              add_le_add hball hcompl
          _ = Cinner * ‖ψs u‖ := by dsimp only [Cinner]; ring
      · have h0 : ∀ v : V,
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ) = 0 := by
          intro v; rw [image_eq_zero_of_notMem_tsupport hu, Complex.ofReal_zero, mul_zero]
        simp_rw [h0]
        rw [integral_zero, norm_zero, image_eq_zero_of_notMem_tsupport hu, norm_zero, mul_zero]
    rw [hcomb_eq]
    calc ‖∫ u : V, ∫ v : V,
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖
        ≤ ∫ u : V, ‖∫ v : V,
            (K u v - K x v) * ((ψt v - c : ℝ) : ℂ) * (1 - (η v : ℂ)) * (ψs u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : V, Cinner * ‖ψs u‖ :=
          integral_mono hi_comb_outer.norm
            ((ψs.continuous.integrable_of_hasCompactSupport ψs.hasCompactSupport).norm.const_mul _)
            hinner_bd
      _ = Cinner * ∫ u : V, ‖ψs u‖ := integral_const_mul _ _
      _ = (∫ u : V, ‖calderonPsi u‖) * (C : ℝ) * (n : ℝ) * (volume (ball (0 : V) 1)).toReal *
            (M_lip / (1 - δ) + 2 * M_ψ / δ) * (s / t) ^ δ * (t ^ n)⁻¹ := by
          rw [integral_norm_calderonPsiTest hs x]; dsimp only [Cinner, vol1]; ring
  have htd : 0 < t + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  have htn_le : (t ^ n)⁻¹ ≤
      (5 : ℝ) ^ ((n : ℝ) + δ) * (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ)) := by
    have hpow : (t + dist x y) ^ ((n : ℝ) + δ) ≤ (5 * t) ^ ((n : ℝ) + δ) :=
      Real.rpow_le_rpow htd.le (by linarith) (by positivity)
    have h5t : (5 * t) ^ ((n : ℝ) + δ) = (5 : ℝ) ^ ((n : ℝ) + δ) * (t ^ n * t ^ δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) ht.le, Real.rpow_add ht, Real.rpow_natCast]
    have h5pos : 0 < (5 : ℝ) ^ ((n : ℝ) + δ) := Real.rpow_pos_of_pos (by norm_num) _
    have htd_pos : 0 < (t + dist x y) ^ ((n : ℝ) + δ) := Real.rpow_pos_of_pos htd _
    have htδ_pos : 0 < t ^ δ := Real.rpow_pos_of_pos ht δ
    have htn_pos : 0 < t ^ n := pow_pos ht n
    rw [show (5 : ℝ) ^ ((n : ℝ) + δ) * (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ)) =
      ((5 : ℝ) ^ ((n : ℝ) + δ) * t ^ δ) / (t + dist x y) ^ ((n : ℝ) + δ) by ring,
      inv_eq_one_div, div_le_div_iff₀ htn_pos htd_pos, one_mul]
    calc (t + dist x y) ^ ((n : ℝ) + δ) ≤ (5 * t) ^ ((n : ℝ) + δ) := hpow
      _ = (5 : ℝ) ^ ((n : ℝ) + δ) * t ^ δ * t ^ n := by rw [h5t]; ring
  set Anear : ℝ := (Cw : ℝ) * (4 : ℝ) ^ n * (32 : ℝ) ^ N * Kg * M_ψ +
    (∫ u : V, ‖calderonPsi u‖) * (C : ℝ) * (n : ℝ) * (volume (ball (0 : V) 1)).toReal *
      (M_lip / (1 - δ) + 2 * M_ψ / δ)
  have hAnear_nn : 0 ≤ Anear := by
    have hL1 : 0 ≤ ∫ u : V, ‖calderonPsi u‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h1δ : 0 < 1 - δ := by linarith
    have hv : 0 ≤ (volume (ball (0 : V) 1)).toReal := ENNReal.toReal_nonneg
    positivity
  rw [hB_split]
  calc ‖B g₁ ψs + ((c : ℂ) * B η ψs + B g₂ ψs)‖
      ≤ ‖B g₁ ψs‖ + ‖(c : ℂ) * B η ψs + B g₂ ψs‖ := norm_add_le _ _
    _ ≤ Anear * (s / t) ^ δ * (t ^ n)⁻¹ := by
        have hsum := add_le_add hTermA hTermB
        simpa only [Anear, add_mul] using hsum
    _ ≤ Anear * (s / t) ^ δ *
          ((5 : ℝ) ^ ((n : ℝ) + δ) * (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ))) :=
        mul_le_mul_of_nonneg_left htn_le (mul_nonneg hAnear_nn (by positivity))
    _ = (5 : ℝ) ^ ((n : ℝ) + δ) * Anear * (s / t) ^ δ *
          (t ^ δ / (t + dist x y) ^ ((n : ℝ) + δ)) := by ring

/-- Asymmetric wavelet matrix decay for any bilinear functional `B` on real test functions
associated with a standard CZ kernel (`0 < δ ≤ 1 / 2`), satisfying WBP and `B(1) = 0`. -/
theorem bilinear_wavelet_matrix_decay
    {B : 𝓓((⊤ : Opens V), ℝ) → 𝓓((⊤ : Opens V), ℝ) → ℂ}
    (hB_add : ∀ φ₁ φ₂ ψ, B (φ₁ + φ₂) ψ = B φ₁ ψ + B φ₂ ψ)
    (hB_smul_left : ∀ (c : ℝ) φ ψ, B (c • φ) ψ = (c : ℂ) * B φ ψ)
    (hB_smul_right : ∀ (c : ℝ) φ ψ, B φ (c • ψ) = (c : ℂ) * B φ ψ)
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hδ_half : δ ≤ (1 / 2 : ℝ))
    (hrep : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      B φ ψ = ∫ u : V, ∫ v : V, K u v * (φ v : ℂ) * (ψ u : ℂ))
    (hwbp : ∃ (N : ℕ) (Cw : ℝ≥0), ∀ (x : V) (r : ℝ), 0 < r → ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
      tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      ‖B φ ψ‖ ≤ Cw * r ^ finrank ℝ V)
    (hB1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      B η ψ + ∫ u : V, ∫ v : V, (K u v - K x₀ v) * (1 - (η v : ℂ)) * (ψ u : ℂ) = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {s t : ℝ}, 0 < s → s ≤ t → ∀ x y : V,
      ‖B (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
        A * (s / t) ^ δ * (t ^ δ / (t + dist x y) ^ ((finrank ℝ V : ℝ) + δ)) := by
  obtain ⟨N, Cw, hWBP⟩ := hwbp
  obtain ⟨M_ψ, hM_ψ0, hM_ψ⟩ := exists_norm_iteratedFDeriv_calderonPsiTest_le_range (V := V) N
  obtain ⟨M_lip, hM_lip0, hLip⟩ :=
    exists_dilate_lipschitz (V := V) contDiff_calderonPsi hasCompactSupport_calderonPsi
  obtain ⟨D_η, hD_η0, hD_η⟩ := exists_norm_iteratedFDeriv_scaledCutoffTest_le_range (V := V) N
  have hM_lip : ∀ {t : ℝ}, 0 < t → ∀ y u v : V,
      ‖calderonPsiTest t y u - calderonPsiTest t y v‖ ≤
        M_lip * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist u v := by
    intro t ht y u v
    have h1 := hLip ht (y - u) (y - v)
    rw [show calderonDilate calderonPsi t (y - u) = calderonPsiTest t y u by
        rw [calderonPsiTest_apply, calderonPsiT_apply, calderonDilate_apply],
      show calderonDilate calderonPsi t (y - v) = calderonPsiTest t y v by
        rw [calderonPsiTest_apply, calderonPsiT_apply, calderonDilate_apply],
      show (y - u) - (y - v) = -(u - v) by abel, norm_neg, ← dist_eq_norm u v] at h1
    exact h1
  set Afar : ℝ := (C : ℝ) * (2 : ℝ) ^ finrank ℝ V * (∫ u : V, ‖calderonPsi u‖) ^ 2
  set Anear : ℝ := (5 : ℝ) ^ ((finrank ℝ V : ℝ) + δ) *
    ((Cw : ℝ) * (4 : ℝ) ^ finrank ℝ V * (32 : ℝ) ^ N * (max (4 * M_lip) M_ψ * D_η) * M_ψ +
      (∫ u : V, ‖calderonPsi u‖) * (C : ℝ) * (finrank ℝ V : ℝ) *
        (volume (ball (0 : V) 1)).toReal * (M_lip / (1 - δ) + 2 * M_ψ / δ))
  refine ⟨max Afar Anear, le_trans (by positivity) (le_max_left Afar Anear),
    fun {s t} hs hst x y ↦ ?_⟩
  have ht : 0 < t := hs.trans_le hst
  have htd : 0 < t + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  by_cases hfar : 4 * t ≤ dist x y
  · exact (bilinear_wavelet_matrix_decay_far hK hrep hs hst hfar).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Afar Anear) (by positivity)) (by positivity))
  · exact (bilinear_wavelet_matrix_decay_near hB_add hB_smul_left hB_smul_right hK hδ_half hrep
        hWBP hB1 hM_ψ0 hM_lip0 hD_η0 hM_ψ hM_lip hD_η hs hst (not_le.mp hfar)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right Afar Anear) (by positivity)) (by positivity))

/-- Two-sided symmetric wavelet matrix decay for a reduced operator `T₀` with
`T₀(1) = T₀^t(1) = 0`, valid for all `s, t > 0` and `x, y : V`. -/
theorem zeroT1_wavelet_matrix_decay
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {K₀ : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK₀ : IsStandardCZKernel K₀ C₀ C δ) (hδ_half : δ ≤ (1 / 2 : ℝ))
    (hrep₀ : HasOffDiagonalKernelRep T₀ K₀)
    (hwbp₀ : HasWeakBoundednessProperty T₀)
    (hT0_1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ η ψ + ∫ u : V, ∫ v : V, (K₀ u v - K₀ x₀ v) * (1 - (η v : ℂ)) * (ψ u : ℂ) = 0)
    (hT0_1t : ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, φ x = 0 → tsupport (φ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ φ η + ∫ u : V, ∫ v : V, (K₀ v u - K₀ v x₀) * (1 - (η v : ℂ)) * (φ u : ℂ) = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : V,
      ‖T₀ (calderonPsiTest t y) (calderonPsiTest s x)‖ ≤
        A * (min s t / max s t) ^ δ *
          ((max s t) ^ δ / (max s t + dist x y) ^ ((finrank ℝ V : ℝ) + δ)) := by
  have hwbp_dir : ∃ (N : ℕ) (Cw : ℝ≥0), ∀ (x : V) (r : ℝ), 0 < r →
      ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
        tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
        (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
        (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
        ‖T₀ φ ψ‖ ≤ Cw * r ^ finrank ℝ V := by
    rcases (hasWeakBoundednessProperty_iff.mp hwbp₀).2 with ⟨Cw, N, hW⟩
    exact ⟨N, Cw, hW⟩
  obtain ⟨A₁, hA₁0, hA₁⟩ := bilinear_wavelet_matrix_decay
    (B := fun φ ψ ↦ T₀ φ ψ)
    (fun φ₁ φ₂ ψ ↦ by simp)
    (fun c φ ψ ↦ by simp [Complex.real_smul])
    (fun c φ ψ ↦ by simp [Complex.real_smul])
    hK₀ hδ_half (fun φ ψ hdisj ↦ hrep₀ φ ψ hdisj) hwbp_dir hT0_1
  have hrep_swap : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      T₀ ψ φ = ∫ u : V, ∫ v : V, (fun u v ↦ K₀ v u) u v * (φ v : ℂ) * (ψ u : ℂ) := by
    intro φ ψ hdisj
    rw [hrep₀ ψ φ hdisj.symm]
    have hint := czKernel_offDiagonal_integrable hK₀ hdisj.symm
    rw [integral_integral_swap hint]
    refine integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun v ↦ ?_))
    dsimp only; ring
  have hwbp_swap : ∃ (N : ℕ) (Cw : ℝ≥0), ∀ (x : V) (r : ℝ), 0 < r →
      ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
        tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
        (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
        (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
        ‖T₀ ψ φ‖ ≤ Cw * r ^ finrank ℝ V := by
    obtain ⟨N, Cw, hW⟩ := hwbp_dir
    exact ⟨N, Cw, fun x r hr φ ψ hφ hψ hdφ hdψ ↦ hW x r hr ψ φ hψ hφ hdψ hdφ⟩
  obtain ⟨A₂, hA₂0, hA₂⟩ := bilinear_wavelet_matrix_decay
    (B := fun φ ψ ↦ T₀ ψ φ)
    (fun φ₁ φ₂ ψ ↦ by simp)
    (fun c φ ψ ↦ by simp [Complex.real_smul])
    (fun c φ ψ ↦ by simp [Complex.real_smul])
    hK₀.swap hδ_half hrep_swap hwbp_swap hT0_1t
  refine ⟨max A₁ A₂, le_trans hA₁0 (le_max_left A₁ A₂), fun {s t} hs ht x y ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]
    have htd : 0 < t + dist x y := by linarith [dist_nonneg (x := x) (y := y)]
    exact (hA₁ hs hst x y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (by positivity)) (by positivity))
  · rw [min_eq_right hts, max_eq_left hts, dist_comm x y]
    have hsd : 0 < s + dist y x := by linarith [dist_nonneg (x := y) (y := x)]
    exact (hA₂ ht hts y x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (by positivity)) (by positivity))

end WaveletMatrixDecay

end MeasureTheory

end
