/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.FractionalTrace
public import PaperLib.NumericalAnalysis.PolyhedralFEM.TraceInverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Polyhedral Bramble--Hilbert Approximation in Integer and Fractional Sobolev Norms

Derives integer-order ($1 \le r \le m + 1$) and three-dimensional fractional-order ($t \in (1/2,
m + 1]$) polyhedral Bramble--Hilbert error bounds for the cellwise $L^2(K)$ orthogonal polynomial
projection `PolyhedralMesh.cellL2Proj` from `TraceInverse`, `CellProjection`, `AveragedTaylor`,
`FractionalSobolev`, and `FractionalTrace` under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.exists_cellL2Proj_integer_bound`: integer-order
  polyhedral Bramble--Hilbert $L^2(K)$, $H^1(K)$, and face trace approximation estimates.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.exists_cellL2Proj_fractional_bound`:
  three-dimensional fractional-order polyhedral Bramble--Hilbert approximation estimate across
  integer and non-integer Sobolev orders $t \in (1/2, m + 1]$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

namespace PolyhedralMesh

section BrambleHilbert

private lemma integrableOn_ball_of_continuous {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

private lemma integrable_prod_restrict_of_compact {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [MeasurableSpace β] [TopologicalSpace β] [T2Space β]
    [OpensMeasurableSpace (α × β)]
    {μ : Measure α} {ν : Measure β} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    [SFinite μ] [SFinite ν]
    {A KA : Set α} {B KB : Set β} (hKA : IsCompact KA) (hKB : IsCompact KB)
    (hA : A ⊆ KA) (hB : B ⊆ KB) {g : α × β → ℝ} (hg : Continuous g) :
    Integrable g ((μ.restrict A).prod (ν.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (hKA.prod hKB)).mono_set (Set.prod_mono hA hB)

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (MeasureTheory.integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_iteratedFDeriv_apply {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {j : ℕ} (hu : ContDiff ℝ j u) {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : Continuous f)
    {g : α → Fin j → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) :
    Continuous fun a ↦ iteratedFDeriv ℝ j u (f a) (g a) := by
  classical
  have hun : Continuous fun fx :
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℝ ×
        (Fin j → EuclideanSpace ℝ (Fin d)) ↦ fx.1 fx.2 :=
    continuous_iff_continuousAt.mpr fun fa ↦
      (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry fa).continuousAt
  exact hun.comp (((hu.continuous_iteratedFDeriv le_rfl).comp hf).prodMk hg)

private lemma integral_pair_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → β → ℝ} (hf : Integrable (fun p : α × β ↦ f p.1 p.2) (μ.prod ν)) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν :=
  MeasureTheory.integral_integral_swap (f := f) hf

private lemma exists_fderiv_ballAvgTaylorPoly_l2_le {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (M : PolyhedralMesh d Ω) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ C_dir > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (k + 1) u →
        M.cellDiam K ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly k xK (ρ * M.cellDiam K) u z) x‖ ^ 2 ≤
        C_dir * M.cellDiam K ^ (2 * (k + 1)) *
          ∫ x in M.cell K, ‖iteratedFDeriv ℝ (k + 1) u x‖ ^ 2 := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun K xK _ u hu ↦ ?_⟩
    have hfd_eq : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u z) x‖ ^ 2 =
          ‖iteratedFDeriv ℝ 1 u x‖ ^ 2 := by
      intro x
      have hdiff_p := (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (ballAvgTaylorPoly_mem_polyFunSubmodule 0 xK (ρ * M.cellDiam K)
          (hu.of_le (by exact_mod_cast Nat.zero_le 1)))).1 x
      change ‖fderiv ℝ (u - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u) x‖ ^ 2 = _
      rw [fderiv_sub (hu.differentiable one_ne_zero x) hdiff_p, fderiv_ballAvgTaylorPoly_zero,
        sub_zero, norm_iteratedFDeriv_one]
    simp_rw [hfd_eq]
    simp only [one_mul, le_refl]
  | succ k' =>
    obtain ⟨C_rem', hC_rem', hrem_bound'⟩ := M.exists_ballAvgTaylorPoly_l2_le hρ k'
    refine ⟨(d : ℝ) * C_rem' + 1, by positivity, fun K xK hball u hu ↦ ?_⟩
    let E := EuclideanSpace ℝ (Fin d)
    let hK := M.cellDiam K
    let b := (stdOrthonormalBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
    have hP_mem : ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u ∈
        Module.polyFunSubmodule E (k' + 1) :=
      ballAvgTaylorPoly_mem_polyFunSubmodule (k' + 1) xK (ρ * hK)
        (hu.of_le (by exact_mod_cast Nat.le_succ (k' + 1)))
    have hP_diff :=
      FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hP_mem
    have hu_diff : Differentiable ℝ u :=
      hu.differentiable (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have h_op_le : ∀ x : E,
        ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2 ≤
          ∑ i : Fin d,
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
      intro x
      let L := fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x
      have hL_apply : ∀ i : Fin d,
          L (b i) = fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x := by
        intro i
        change fderiv ℝ (u - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u) x (b i) = _
        rw [fderiv_sub (hu_diff x) (hP_diff.1 x), sub_apply,
          fderiv_ballAvgTaylorPoly_succ k' xK (ρ * hK)
            (hu.of_le (by exact_mod_cast Nat.le_succ (k' + 1))) x (b i)]
      have hL_norm : ‖L‖ ≤ Real.sqrt (∑ i : Fin d, (L (b i)) ^ 2) := by
        rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
        intro v
        have hLv : L v = ∑ i : Fin d, ⟪b i, v⟫ * L (b i) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, b.repr_apply_apply]
        rw [hLv, Real.norm_eq_abs]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
          (fun i ↦ ⟪b i, v⟫) (fun i ↦ L (b i))
        have hv_sq : ∑ i : Fin d, ⟪b i, v⟫ ^ 2 = ‖v‖ ^ 2 := by
          simp_rw [← b.repr_apply_apply]
          have h1 := b.repr.norm_map v
          rw [EuclideanSpace.norm_eq] at h1
          have h2 := congrArg (fun t ↦ t ^ 2) h1
          dsimp only at h2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
          simpa [Real.norm_eq_abs, sq_abs] using h2
        rw [hv_sq] at hcs
        have habs_sq : |∑ i : Fin d, ⟪b i, v⟫ * L (b i)| ^ 2 ≤
            (Real.sqrt (∑ i : Fin d, (L (b i)) ^ 2) * ‖v‖) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
          exact hcs
        nlinarith [abs_nonneg (∑ i : Fin d, ⟪b i, v⟫ * L (b i)),
          mul_nonneg (Real.sqrt_nonneg (∑ i : Fin d, (L (b i)) ^ 2)) (norm_nonneg v)]
      calc ‖L‖ ^ 2
          ≤ (Real.sqrt (∑ i : Fin d, (L (b i)) ^ 2)) ^ 2 := by gcongr
        _ = ∑ i : Fin d, (L (b i)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ i : Fin d,
              (fderiv ℝ u x (b i) -
                ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
            simp_rw [hL_apply]
    have hvi_cd : ∀ i : Fin d, ContDiff ℝ (k' + 1) (fun z : E ↦ fderiv ℝ u z (b i)) := fun i ↦
      (hu.fderiv_right le_rfl).clm_apply contDiff_const
    have hsum_int : ∀ i : Fin d,
        IntegrableOn
          (fun x : E ↦
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2)
          (M.cell K) := fun i ↦
      M.integrableOn_cell_of_continuous K
        (((hvi_cd i).continuous.sub
          (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (ballAvgTaylorPoly_mem_polyFunSubmodule k' xK (ρ * hK)
              ((hvi_cd i).of_le (by exact_mod_cast Nat.le_succ k')))).1.continuous).pow 2)
    have hlhs_int : IntegrableOn
        (fun x : E ↦ ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2)
        (M.cell K) := by
      have hfd_eq : ∀ x : E,
          fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x =
            fderiv ℝ u x - fderiv ℝ (ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u) x := fun x ↦
        fderiv_sub (hu_diff x) (hP_diff.1 x)
      simp_rw [hfd_eq]
      exact M.integrableOn_cell_of_continuous K
        (((hu.fderiv_right le_rfl).continuous.sub hP_diff.2).norm.pow 2)
    have hmin : minSmoothness ℝ (k' + 1 + 1) ≤ (k' + 1 + 1 : ℕ) := by
      simp [minSmoothness_of_isRCLikeNormedField]
    have hterm_le : ∀ i : Fin d,
        ∫ x in M.cell K,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 ≤
          C_rem' * hK ^ (2 * (k' + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
      intro i
      have h1 := hrem_bound' K xK hball (fun z : E ↦ fderiv ℝ u z (b i)) (hvi_cd i)
      have h2 : ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1) (fun w ↦ fderiv ℝ u w (b i)) z‖ ^ 2 ≤
          ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
        refine setIntegral_mono_on
          (M.integrableOn_cell_of_continuous K
            (((hvi_cd i).continuous_iteratedFDeriv le_rfl).norm.pow 2))
          (M.integrableOn_cell_of_continuous K ((hu.continuous_iteratedFDeriv le_rfl).norm.pow 2))
          (M.measurableSet_cell K) fun z _ ↦ ?_
        have hnorm_le := hu.norm_iteratedFDeriv_fderiv_apply_le hmin (b i) z
        rw [b.orthonormal.1 i, mul_one] at hnorm_le
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (mul_nonneg hC_rem'.le (pow_nonneg (M.cellDiam_pos K).le _)))
    have hpow_eq : hK ^ 2 * hK ^ (2 * (k' + 1)) = hK ^ (2 * (k' + 1 + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hsum_all : IntegrableOn
        (fun x : E ↦ ∑ i : Fin d,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2)
        (M.cell K) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ hsum_int i
    calc hK ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u z) x‖ ^ 2
        ≤ hK ^ 2 *
            ∫ x in M.cell K,
              ∑ i : Fin d,
                (fderiv ℝ u x (b i) -
                  ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hlhs_int hsum_all (M.measurableSet_cell K) fun x _ ↦ h_op_le x)
            (sq_nonneg hK)
      _ = hK ^ 2 *
            ∑ i : Fin d,
              ∫ x in M.cell K,
                (fderiv ℝ u x (b i) -
                  ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
          rw [integral_finset_sum_real _ _ fun i _ ↦ hsum_int i]
      _ ≤ hK ^ 2 *
            ∑ _i : Fin d,
              (C_rem' * hK ^ (2 * (k' + 1)) *
                ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2) := by
          gcongr with i _; exact hterm_le i
      _ = ((d : ℝ) * C_rem') * hK ^ (2 * (k' + 1 + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc hK ^ 2 * ((d : ℝ) * (C_rem' * hK ^ (2 * (k' + 1)) *
                ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2))
              = ((d : ℝ) * C_rem') * (hK ^ 2 * hK ^ (2 * (k' + 1))) *
                  ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by ring
            _ = ((d : ℝ) * C_rem') * hK ^ (2 * (k' + 1 + 1)) *
                  ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by rw [hpow_eq]
      _ ≤ ((d : ℝ) * C_rem' + 1) * hK ^ (2 * (k' + 1 + 1)) *
            ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 := by
          have hJ_nn : 0 ≤ ∫ z in M.cell K, ‖iteratedFDeriv ℝ (k' + 1 + 1) u z‖ ^ 2 :=
            setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
          nlinarith [pow_nonneg (M.cellDiam_pos K).le (2 * (k' + 1 + 1))]

private lemma cellL2Proj_h1_trace_of_poly_bounds {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_proj > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ (u P : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 u →
        P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m →
        ∀ {B_tot : ℝ}, 0 ≤ B_tot →
          (∫ x in M.cell K, (u x - P x) ^ 2) +
            M.cellDiam K ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤ B_tot →
          ((∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
            M.cellDiam K ^ 2 *
              ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2 ≤
            C_proj * B_tot) ∧
          (∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[d - 1] ≤
            C_proj * (M.cellDiam K)⁻¹ * B_tot) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨C_grad, hC_grad, hgrad_bound⟩ :=
    PolyhedralMesh.setIntegral_cell_fderiv_norm_sq_le_of_mem_polyFunSubmodule d hd_pos hρ m
  let C_h1 : ℝ := 3 + 8 * C_grad
  let C_proj : ℝ := max C_h1 ((((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1)
  refine ⟨C_proj, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun K xK hball e he u P hu hP_mem {B_tot} hB_nn hB_tot ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let Q := (M.cellL2Proj m K u).1
  let q := Q - P
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
    Submodule.sub_mem _ (M.cellL2Proj m K u).2 hP_mem
  have hmeas_K_lt : volume (M.cell K) < ⊤ :=
    (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
  have hfin_K : IsFiniteMeasure (volume.restrict (M.cell K)) := ⟨by simpa using hmeas_K_lt⟩
  have hu_memLp : MemLp u 2 (volume.restrict (M.cell K)) := by
    obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    exact MemLp.of_bound (μ := volume.restrict (M.cell K))
      hu.continuous.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem (μ := volume) (M.measurableSet_cell K)).mono fun x hx ↦
        (hC x (subset_closure hx)).trans (le_max_left _ _))
  have hl2_best : ∫ x in M.cell K, (u x - Q x) ^ 2 ≤ ∫ x in M.cell K, (u x - P x) ^ 2 :=
    M.setIntegral_sub_cellL2Proj_sq_le_of_mem m K hu_memLp hP_mem
  have hP_diff := FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hP_mem
  have hQ_diff :=
    FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2
  have hq_diff := FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq_mem
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hl2_nn : 0 ≤ ∫ x in M.cell K, (u x - P x) ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hgd_nn : 0 ≤ hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 :=
    mul_nonneg (sq_nonneg hK) (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _)
  have hP_l2 : ∫ x in M.cell K, (u x - P x) ^ 2 ≤ B_tot := by linarith
  have hP_h1 : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤ B_tot := by linarith
  have hq_l2 : ∫ x in M.cell K, (q x) ^ 2 ≤ 4 * ∫ x in M.cell K, (u x - P x) ^ 2 := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (q x) ^ 2 ≤ 2 * (u x - Q x) ^ 2 + 2 * (u x - P x) ^ 2 := fun x ↦ by
      dsimp [q]; nlinarith [sq_nonneg ((u x - Q x) + (u x - P x))]
    have hint_q : IntegrableOn (fun x ↦ (q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_diff.1.continuous.pow 2)
    have hint_uQ : IntegrableOn (fun x ↦ (u x - Q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hQ_diff.1.continuous).pow 2)
    have hint_uP : IntegrableOn (fun x ↦ (u x - P x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hP_diff.1.continuous).pow 2)
    calc ∫ x in M.cell K, (q x) ^ 2
        ≤ ∫ x in M.cell K, (2 * (u x - Q x) ^ 2 + 2 * (u x - P x) ^ 2) :=
          setIntegral_mono_on hint_q
            (((hint_uQ.const_mul 2).add (hint_uP.const_mul 2)).congr
              (Filter.Eventually.of_forall fun _ ↦ rfl))
            (M.measurableSet_cell K) fun x _ ↦ hpt x
      _ = 2 * (∫ x in M.cell K, (u x - Q x) ^ 2) + 2 * ∫ x in M.cell K, (u x - P x) ^ 2 := by
          rw [integral_add (hint_uQ.const_mul 2) (hint_uP.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * ∫ x in M.cell K, (u x - P x) ^ 2 := by linarith
  have hQ_grad : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      (2 + 8 * C_grad) * B_tot := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
          2 * ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 + 2 * ‖fderiv ℝ q x‖ ^ 2 := by
      intro x
      have hfd_eq : fderiv ℝ (fun z ↦ u z - Q z) x =
          fderiv ℝ (fun z ↦ u z - P z) x - fderiv ℝ q x := by
        change fderiv ℝ (u - Q) x = fderiv ℝ (u - P) x - fderiv ℝ (Q - P) x
        rw [fderiv_sub (hu_diff x) (hQ_diff.1 x), fderiv_sub (hu_diff x) (hP_diff.1 x),
          fderiv_sub (hQ_diff.1 x) (hP_diff.1 x)]
        abel
      rw [hfd_eq]
      have htri := norm_sub_le (fderiv ℝ (fun z ↦ u z - P z) x) (fderiv ℝ q x)
      nlinarith [sq_nonneg (‖fderiv ℝ (fun z ↦ u z - P z) x‖ - ‖fderiv ℝ q x‖),
        norm_nonneg (fderiv ℝ (fun z ↦ u z - P z) x - fderiv ℝ q x)]
    have hu_fderiv_cont : Continuous (fderiv ℝ u) :=
      (hu.fderiv_right (n := 1) (m := 0) (by simp)).continuous
    have hint1 : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2) (M.cell K) := by
      have hfn : (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2) =
          fun x ↦ ‖fderiv ℝ u x - fderiv ℝ Q x‖ ^ 2 := by
        ext x; exact congrArg (‖·‖ ^ 2) (fderiv_sub (hu_diff x) (hQ_diff.1 x))
      rw [hfn]
      exact M.integrableOn_cell_of_continuous K ((hu_fderiv_cont.sub hQ_diff.2).norm.pow 2)
    have hint2 : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) (M.cell K) := by
      have hfn : (fun x ↦ ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) =
          fun x ↦ ‖fderiv ℝ u x - fderiv ℝ P x‖ ^ 2 := by
        ext x; exact congrArg (‖·‖ ^ 2) (fderiv_sub (hu_diff x) (hP_diff.1 x))
      rw [hfn]
      exact M.integrableOn_cell_of_continuous K ((hu_fderiv_cont.sub hP_diff.2).norm.pow 2)
    have hint3 : IntegrableOn (fun x ↦ ‖fderiv ℝ q x‖ ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_diff.2.norm.pow 2)
    have hgrad_q := mul_le_mul_of_nonneg_left (hgrad_bound M K xK hball q hq_mem) (sq_nonneg hK)
    have hgrad_q' : hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2 ≤
        C_grad * ∫ x in M.cell K, (q x) ^ 2 := by
      have hc : hK ^ 2 * (C_grad * hK⁻¹ ^ 2 * ∫ x in M.cell K, (q x) ^ 2) =
          C_grad * ∫ x in M.cell K, (q x) ^ 2 := by
        field_simp [hhK.ne']
      exact hgrad_q.trans_eq hc
    calc hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2
        ≤ hK ^ 2 * ∫ x in M.cell K,
            (2 * ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 + 2 * ‖fderiv ℝ q x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint1
              (((hint2.const_mul 2).add (hint3.const_mul 2)).congr
                (Filter.Eventually.of_forall fun _ ↦ rfl))
              (M.measurableSet_cell K) fun x _ ↦ hpt x) (sq_nonneg hK)
      _ = 2 * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2) +
            2 * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ q x‖ ^ 2) := by
          rw [integral_add (hint2.const_mul 2) (hint3.const_mul 2),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ 2 * B_tot + 2 * (C_grad * (4 * B_tot)) := by
          refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          exact hgrad_q'.trans (mul_le_mul_of_nonneg_left (by linarith) hC_grad.le)
      _ = (2 + 8 * C_grad) * B_tot := by ring
  have hh1_bound : (∫ x in M.cell K, (u x - Q x) ^ 2) +
      hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤ C_h1 * B_tot := by
    dsimp [C_h1]; linarith [hl2_best.trans hP_l2]
  have hw_c1 : ContDiff ℝ 1 (fun z ↦ u z - Q z) :=
    hu.sub ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2).contDiff.of_le le_top)
  have htr := M.setIntegral_face_sq_le_of_contDiff K hρ hball he hw_c1
  have hl2_Q_nn : 0 ≤ ∫ x in M.cell K, (u x - Q x) ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hgd_Q_nn : 0 ≤ hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 :=
    mul_nonneg (sq_nonneg hK) (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _)
  have hgd_div : ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      hK⁻¹ ^ 2 * (C_h1 * B_tot) := by
    have hmul := mul_le_mul_of_nonneg_left (show hK ^ 2 *
        ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤ C_h1 * B_tot by linarith)
      (inv_nonneg.mpr (sq_nonneg hK))
    have hcancel : (hK ^ 2)⁻¹ * (hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2) =
        ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 := by field_simp [hhK.ne']
    rw [inv_pow]; linarith
  have htr1 : (((d : ℝ) + 1) / ρ) * hK⁻¹ * (∫ x in M.cell K, (u x - Q x) ^ 2) +
      (1 / ρ) * hK * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2 ≤
      C_proj * hK⁻¹ * B_tot := by
    calc (((d : ℝ) + 1) / ρ) * hK⁻¹ * (∫ x in M.cell K, (u x - Q x) ^ 2) +
          (1 / ρ) * hK * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - Q z) x‖ ^ 2
        ≤ (((d : ℝ) + 1) / ρ) * hK⁻¹ * (C_h1 * B_tot) +
          (1 / ρ) * hK * (hK⁻¹ ^ 2 * (C_h1 * B_tot)) := by gcongr; linarith
      _ = ((((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1) * hK⁻¹ * B_tot := by
          field_simp [hρ.ne', hhK.ne']
      _ ≤ C_proj * hK⁻¹ * B_tot := by
          have hle_max : (((d : ℝ) + 1) / ρ + 1 / ρ) * C_h1 ≤ C_proj := le_max_right _ _
          gcongr
  exact ⟨hh1_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn), htr.trans htr1⟩

/-- **Integer-order polyhedral Bramble--Hilbert error bound** (`1 ≤ r ≤ m + 1`):
for a conforming polyhedral mesh `M` and `ρ > 0`, there exists a constant `C_int > 0`
(uniform over cells `K`, ball centers `xK`, faces `e`, and functions `u`) such that for every
cell `K` containing `Metric.ball xK (ρ * M.cellDiam K)`, face `e ∈ M.cellFaces K`, and
`u ∈ C^r(ℝ^d)`, the cellwise `L^2(K)` polynomial projection `Q_{m,K} u = M.cellL2Proj m K u`
satisfies the `L^2(K)` and `H^1(K)` seminorm error estimate at rate `h_K^{2r}` and the face
`L^2(e)` trace error estimate at rate `h_K^{2r - 1}`. -/
theorem exists_cellL2Proj_integer_bound {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (m r : ℕ) (hr_lo : 1 ≤ r) (hr_hi : r ≤ m + 1) :
    ∃ C_int > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ r u →
        ((∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          M.cellDiam K ^ 2 *
            ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2 ≤
          C_int * M.cellDiam K ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2) ∧
        (∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[d - 1] ≤
          C_int * M.cellDiam K ^ (2 * r - 1) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2) := by
  obtain ⟨C_proj, hC_proj, hproj⟩ := M.cellL2Proj_h1_trace_of_poly_bounds hρ m
  let k := r - 1
  have hk_succ : k + 1 = r := Nat.sub_add_cancel hr_lo
  have hk_le_m : k ≤ m := by omega
  obtain ⟨C_rem, hC_rem, hrem_bound⟩ := M.exists_ballAvgTaylorPoly_l2_le hρ k
  obtain ⟨C_dir, hC_dir, hdir_bound⟩ := M.exists_fderiv_ballAvgTaylorPoly_l2_le hρ k
  refine ⟨C_proj * (C_rem + C_dir), by positivity, fun K xK hball e he u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let P := ballAvgTaylorPoly k xK (ρ * hK) u
  have hP_mem : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m :=
    Module.polyFunSubmodule_mono hk_le_m
      (ballAvgTaylorPoly_mem_polyFunSubmodule k xK (ρ * hK) (hu.of_le (by norm_cast; omega)))
  have hu_k : ContDiff ℝ (k + 1) u := by convert hu using 2; exact_mod_cast hk_succ
  have hP_l2 := hrem_bound K xK hball u hu_k
  have hP_h1 := hdir_bound K xK hball u hu_k
  rw [hk_succ] at hP_l2 hP_h1
  have hJ_nn : 0 ≤ ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
  have hB_tot : (∫ x in M.cell K, (u x - P x) ^ 2) +
      hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤
      (C_rem + C_dir) * hK ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by
    nlinarith [add_le_add hP_l2 hP_h1]
  obtain ⟨hh1, htr⟩ := hproj K xK hball e he u P (hu.of_le (by exact_mod_cast hr_lo)) hP_mem
    (by positivity) hB_tot
  have hpow_tr : hK⁻¹ * hK ^ (2 * r) = hK ^ (2 * r - 1) := by
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [h2r, pow_succ]
    field_simp [hhK.ne']
  refine ⟨by convert hh1 using 1; ring, htr.trans_eq ?_⟩
  calc C_proj * hK⁻¹ *
        ((C_rem + C_dir) * hK ^ (2 * r) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2)
      = C_proj * (C_rem + C_dir) * (hK⁻¹ * hK ^ (2 * r)) *
          ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by ring
    _ = C_proj * (C_rem + C_dir) * hK ^ (2 * r - 1) *
          ∫ x in M.cell K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by rw [hpow_tr]

@[local irreducible]
private def fracTaylorRemKernel (r₀ : ℕ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  (iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) - iteratedFDeriv ℝ r₀ u y) (fun _ : Fin r₀ ↦ x - y)

private lemma exists_ballAvgTaylorPoly_pos_frac_l2_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C_rem > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (r₀ + 1) u →
        ∫ x in M.cell K, (u x - ballAvgTaylorPoly r₀ xK (ρ * M.cellDiam K) u x) ^ 2 ≤
          C_rem * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ω₃ := volume.real (Metric.ball (0 : E) 1)
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let k := r₀ - 1
  have hk_succ : k + 1 = r₀ := Nat.sub_add_cancel hr₀
  let C_unif : ℝ := max (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) 8
  let C_rem : ℝ := ((k.factorial : ℝ)⁻¹) ^ 2 * ω₃⁻¹ * ρ⁻¹ ^ 3 * C_unif
  refine ⟨C_rem, by positivity, fun K xK hball u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let B := Metric.ball xK rB
  have hu_r₀ : ContDiff ℝ r₀ u := hu.of_le (by exact_mod_cast Nat.le_succ r₀)
  let R : E → E → ℝ → ℝ := fracTaylorRemKernel r₀ u
  have hR_cont : Continuous fun p : E × E × ℝ ↦ R p.1 p.2.1 p.2.2 := by
    have h_eq : (fun p : E × E × ℝ ↦ R p.1 p.2.1 p.2.2) = fun p ↦
        iteratedFDeriv ℝ r₀ u (p.2.1 + p.2.2 • (p.1 - p.2.1)) (fun _ : Fin r₀ ↦ p.1 - p.2.1) -
          iteratedFDeriv ℝ r₀ u p.2.1 (fun _ : Fin r₀ ↦ p.1 - p.2.1) := by
      ext p; simp [R, fracTaylorRemKernel]
    rw [h_eq]
    have hp1 : Continuous fun p : E × E × ℝ ↦ p.2.1 + p.2.2 • (p.1 - p.2.1) :=
      (continuous_fst.comp continuous_snd).add
        ((continuous_snd.comp continuous_snd).smul
          (continuous_fst.sub (continuous_fst.comp continuous_snd)))
    have hp2 : Continuous fun p : E × E × ℝ ↦ p.2.1 := continuous_fst.comp continuous_snd
    have hv : Continuous fun p : E × E × ℝ ↦ (fun _ : Fin r₀ ↦ p.1 - p.2.1) :=
      continuous_pi fun _ ↦ continuous_fst.sub (continuous_fst.comp continuous_snd)
    exact (continuous_iteratedFDeriv_apply hu_r₀ hp1 hv).sub
      (continuous_iteratedFDeriv_apply hu_r₀ hp2 hv)
  have hrep : ∀ x : E, u x - ballAvgTaylorPoly r₀ xK rB u x =
      (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
        ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ := by
    intro x
    have hsub_k := sub_ballAvgTaylorPoly_eq_integral (k := k) (xK := xK) hrB
      (by convert hu_r₀ using 2; exact_mod_cast hk_succ) x
    have hsplit_P : ballAvgTaylorPoly r₀ xK rB u x = ballAvgTaylorPoly k xK rB u x +
        (r₀.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
          ∫ y in B, iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
      rw [← hk_succ]
      simp only [ballAvgTaylorPoly_def, Finset.sum_range_succ, B]
      have hint1 : IntegrableOn (fun y : E ↦ ∑ j ∈ Finset.range k,
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y))
          (Metric.ball xK rB) :=
        MeasureTheory.integrable_finsetSum _ fun j hj ↦ integrableOn_ball_of_continuous xK rB
          (continuous_const.mul (continuous_iteratedFDeriv_apply
            (hu_r₀.of_le (by exact_mod_cast (show j ≤ r₀ by
              have := Finset.mem_range.mp hj; omega)))
            continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id)))
      have hint2 : IntegrableOn (fun y : E ↦
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u y (fun _ : Fin k ↦ x - y))
          (Metric.ball xK rB) :=
        integrableOn_ball_of_continuous xK rB
          (continuous_const.mul (continuous_iteratedFDeriv_apply
            (hu_r₀.of_le (by exact_mod_cast (show k ≤ r₀ by omega)))
            continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id)))
      have hint3 : IntegrableOn (fun y : E ↦
          ((k + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y))
          (Metric.ball xK rB) :=
        integrableOn_ball_of_continuous xK rB
          (continuous_const.mul (continuous_iteratedFDeriv_apply
            (by convert hu_r₀ using 2)
            continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id)))
      have hint12 : IntegrableOn (fun y : E ↦ (∑ j ∈ Finset.range k,
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) +
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u y (fun _ : Fin k ↦ x - y))
          (Metric.ball xK rB) := hint1.add hint2
      have hcomm : (fun y : E ↦ (∑ j ∈ Finset.range k,
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y)) +
          (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u y (fun _ : Fin k ↦ x - y)) =
          fun y : E ↦ (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k u y (fun _ : Fin k ↦ x - y) +
            ∑ j ∈ Finset.range k,
              (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j u y (fun _ : Fin j ↦ x - y) :=
        funext fun y ↦ add_comm _ _
      rw [integral_add hint12 hint3, hcomm, integral_const_mul, mul_add]; ring
    have h_int_tau : ∀ y : E,
        ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
          (iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y)) =
          (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := fun y ↦ by
      rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ -(((k + 1 : ℕ) : ℝ)⁻¹ * (1 - s) ^ (k + 1)))
              ((1 - τ) ^ k) τ := fun τ _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
            have h := (hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)
            rwa [zero_sub] at h
          have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
              ((k + 1 : ℕ) * (1 - τ) ^ k * (-1)) τ :=
            HasDerivAt.pow hlin (k + 1)
          convert hd1.const_mul (-(((k + 1 : ℕ) : ℝ)⁻¹)) using 1
          · ext s; ring
          · have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            calc (1 - τ) ^ k
                = (((k + 1 : ℕ) : ℝ)⁻¹ * (k + 1 : ℕ)) * (1 - τ) ^ k := by
                    rw [inv_mul_cancel₀ hk1_ne, one_mul]
              _ = -(((k + 1 : ℕ) : ℝ)⁻¹) * ((k + 1 : ℕ) * (1 - τ) ^ k * (-1)) := by ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop : Continuous fun τ : ℝ ↦ (1 - τ) ^ k) 0 1)]
        simp
      rw [h1, hk_succ]
    have h_int_y : ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ =
        (∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
          iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) -
        (r₀ : ℝ)⁻¹ * ∫ y in B, iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
      have hpt_y : ∀ y : E,
          ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ =
            (∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
              iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) -
            (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := fun y ↦ by
        have heq : (fun τ : ℝ ↦ (1 - τ) ^ k * R x y τ) = fun τ ↦
            (1 - τ) ^ k * iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) -
            (1 - τ) ^ k * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by
          ext τ; simp [R, fracTaylorRemKernel, mul_sub]
        have hc1 : Continuous fun τ : ℝ ↦ (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) :=
          (by fun_prop : Continuous fun τ : ℝ ↦ (1 - τ) ^ k).mul
            (continuous_iteratedFDeriv_apply hu_r₀ (by fun_prop) continuous_const)
        have hc2 : Continuous fun τ : ℝ ↦ (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y) := by fun_prop
        rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
          (hc2.intervalIntegrable 0 1), h_int_tau]
      simp_rw [hpt_y]
      have hcont_yτ : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k *
          iteratedFDeriv ℝ r₀ u (q.1 + q.2 • (x - q.1)) (fun _ : Fin r₀ ↦ x - q.1) :=
        (by fun_prop : Continuous fun q : E × ℝ ↦ (1 - q.2) ^ k).mul
          (continuous_iteratedFDeriv_apply hu_r₀
            (continuous_fst.add (continuous_snd.smul (continuous_const.sub continuous_fst)))
            (continuous_pi fun _ ↦ continuous_const.sub continuous_fst))
      have hint_y1 : IntegrableOn
          (fun y : E ↦ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) B := by
        have h_eq_ioc : (fun y : E ↦ ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
            iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y)) =
            fun y : E ↦ ∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) ^ k *
              iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) :=
          funext fun y ↦ intervalIntegral.integral_of_le zero_le_one
        rw [h_eq_ioc]
        exact (integrable_prod_restrict_of_compact (isCompact_closedBall xK rB) isCompact_Icc
          ball_subset_closedBall Set.Ioc_subset_Icc_self hcont_yτ).integral_prod_left
      have hint_y2 : IntegrableOn
          (fun y : E ↦ (r₀ : ℝ)⁻¹ * iteratedFDeriv ℝ r₀ u y (fun _ : Fin r₀ ↦ x - y)) B :=
        (integrableOn_ball_of_continuous xK rB (continuous_iteratedFDeriv_apply hu_r₀
          continuous_id (continuous_pi fun _ ↦ continuous_const.sub continuous_id))).const_mul _
      rw [integral_sub hint_y1 hint_y2, integral_const_mul]
      congr 2; ext y; congr 1; ext τ; congr 1
      have h_id_eq : ∀ (m : ℕ) (_ : m = r₀),
          iteratedFDeriv ℝ r₀ u (y + τ • (x - y)) (fun _ : Fin r₀ ↦ x - y) =
            iteratedFDeriv ℝ m u (y + τ • (x - y)) (fun _ : Fin m ↦ x - y) := by
        rintro m rfl; rfl
      exact h_id_eq (k + 1) hk_succ
    rw [hsplit_P, h_int_y, ← hk_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    calc u x - (ballAvgTaylorPoly k xK rB u x +
          ((k + 1 : ℕ) : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
            ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y))
        = (u x - ballAvgTaylorPoly k xK rB u x) -
            (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
              (((k + 1 : ℕ) : ℝ)⁻¹ *
                ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y)) := by ring
      _ = (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
            ((∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k *
              iteratedFDeriv ℝ (k + 1) u (y + τ • (x - y)) (fun _ : Fin (k + 1) ↦ x - y)) -
              ((k + 1 : ℕ) : ℝ)⁻¹ *
                ∫ y in B, iteratedFDeriv ℝ (k + 1) u y (fun _ : Fin (k + 1) ↦ x - y)) := by
          rw [hsub_k]; ring
  have hfl_r₀ : Nat.floor ((r₀ : ℝ) + σ) = r₀ :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
  let F : E → E → ℝ := fun a b ↦
    ‖iteratedFDeriv ℝ r₀ u a - iteratedFDeriv ℝ r₀ u b‖ ^ 2 / ‖a - b‖ ^ (3 + 2 * σ)
  have hF_nn : ∀ a b, 0 ≤ F a b := fun _ _ ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_F := M.integrable_seminorm_prod K r₀ hσ0 hσ1 hu
  have hsem_eq : ∫ x in M.cell K, ∫ y in M.cell K, F x y =
      sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    rw [sobolevSeminormSq_def]
    dsimp only [F]
    have hσ_eq : (r₀ : ℝ) + σ - (⌊(r₀ : ℝ) + σ⌋₊ : ℝ) = σ := by
      rw [hfl_r₀]; ring
    rw [hσ_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hσ0.ne' h)]
    have h_f_eq : ∀ (m : ℕ) (_ : m = r₀) (x y : E),
        ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) =
          ‖iteratedFDeriv ℝ m u x - iteratedFDeriv ℝ m u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) := by
      rintro m rfl _ _; rfl
    congr 1; ext x; congr 1; ext y; exact h_f_eq _ hfl_r₀ x y
  have hsem_nn : 0 ≤ sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    rw [← hsem_eq]
    exact setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
      setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ hF_nn _ _
  have hswap_F : ∫ x in M.cell K, ∫ z in M.cell K, F z x =
      sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u :=
    (integral_pair_swap (f := fun x z ↦ F z x) hint_F.swap).trans hsem_eq
  let H_pow : ℝ := hK ^ (2 * (r₀ : ℝ) + 3 + 2 * σ)
  have hH_pow_pos : 0 < H_pow := Real.rpow_pos_of_pos hhK _
  have hR_pt : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x in M.cell K, ∫ y in B, (R x y τ) ^ 2 ≤
        C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    intro τ hτ
    have hcont_xy : Continuous fun q : E × E ↦ (R q.1 q.2 τ) ^ 2 :=
      ((hR_cont.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (continuous_const (y := τ))))).pow 2)
    have hint_R_prod : Integrable (fun q : E × E ↦ (R q.1 q.2 τ) ^ 2)
        ((volume.restrict (M.cell K)).prod (volume.restrict B)) :=
      integrable_prod_restrict_of_compact (M.isCompact_closure_cell K) (isCompact_closedBall xK rB)
        subset_closure ball_subset_closedBall hcont_xy
    have hF_swap_int : Integrable (fun q : E × E ↦ F q.2 q.1)
        ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) :=
      hint_F.swap
    by_cases hτ_half : τ < 1 / 2
    · have hpt_xy : ∀ x ∈ M.cell K, ∀ y ∈ B,
          (R x y τ) ^ 2 ≤
            (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * F (y + τ • (x - y)) x +
              (2 * H_pow) * F x y := by
        intro x hx y hy
        by_cases hxy : x = y
        · simp [R, fracTaylorRemKernel, hxy, F]
        · have hpos_xy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
          have hle_xy : ‖x - y‖ ≤ hK := by
            simpa [dist_eq_norm] using
              M.dist_le_cellDiam_of_mem_closure (subset_closure hx) (subset_closure (hball hy))
          let z := y + τ • (x - y)
          have hxz_eq : x - z = (1 - τ) • (x - y) := by dsimp [z]; module
          have h1τ_pos : 0 < 1 - τ := by linarith
          have hpos_zx : 0 < ‖z - x‖ := by
            rw [norm_sub_rev, hxz_eq, norm_smul, Real.norm_of_nonneg h1τ_pos.le]
            exact mul_pos h1τ_pos hpos_xy
          have hxy_le_zx : ‖x - y‖ ≤ 2 * ‖z - x‖ := by
            rw [norm_sub_rev z x, hxz_eq, norm_smul, Real.norm_of_nonneg h1τ_pos.le]
            nlinarith
          have hR_op : (R x y τ) ^ 2 ≤
              ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀) := by
            have h1 : |R x y τ| ≤
                ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀ := by
              calc |R x y τ|
                  ≤ ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ *
                      ∏ _ : Fin r₀, ‖x - y‖ := by
                    simpa only [R, fracTaylorRemKernel, Real.norm_eq_abs] using
                      ContinuousMultilinearMap.le_opNorm
                        (iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y)
                        (fun _ : Fin r₀ ↦ x - y)
                _ = ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀ := by
                    simp [Finset.prod_const, Fintype.card_fin]
            calc (R x y τ) ^ 2 = |R x y τ| ^ 2 := (sq_abs _).symm
              _ ≤ (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀) ^ 2 := by
                  gcongr
              _ = ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀) := by
                  rw [mul_pow, ← pow_mul, mul_comm r₀ 2]
          have hD_tri : ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 ≤
              2 * ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 +
                2 * ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 := by
            have h1 : ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ≤
                ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ +
                  ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
            have h1_sq : ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 ≤
                (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ +
                  ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ -
              ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖)]
          have ht1 : 2 * ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 *
              ‖x - y‖ ^ (2 * r₀) ≤ (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * F z x := by
            have hrpow1 : ‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ) ≤
                (2 : ℝ) ^ (3 + 2 * σ) * H_pow := by
              calc ‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ)
                  ≤ ‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ) := by
                    gcongr
                    calc ‖z - x‖ ≤ 1 * ‖x - y‖ := by
                          rw [norm_sub_rev, hxz_eq, norm_smul, Real.norm_of_nonneg h1τ_pos.le]
                          nlinarith [hτ.1]
                      _ = ‖x - y‖ := one_mul _
                _ = ‖x - y‖ ^ (2 * (r₀ : ℝ) + 3 + 2 * σ) := by
                    rw [← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
                    push_cast; ring_nf
                _ ≤ H_pow := Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
                _ ≤ (2 : ℝ) ^ (3 + 2 * σ) * H_pow :=
                    le_mul_of_one_le_left hH_pow_pos.le
                      (Real.one_le_rpow (by norm_num) (by linarith))
            dsimp [F]
            calc 2 * ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 * ‖x - y‖ ^ (2 * r₀)
                = (2 * ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 *
                    ‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ)) / ‖z - x‖ ^ (3 + 2 * σ) :=
                  (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos_zx _).ne').symm
              _ = 2 * (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 /
                    ‖z - x‖ ^ (3 + 2 * σ)) * (‖x - y‖ ^ (2 * r₀) * ‖z - x‖ ^ (3 + 2 * σ)) := by
                  ring
              _ ≤ 2 * (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 /
                    ‖z - x‖ ^ (3 + 2 * σ)) * ((2 : ℝ) ^ (3 + 2 * σ) * H_pow) := by
                  gcongr
              _ = (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) *
                    (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u x‖ ^ 2 /
                      ‖z - x‖ ^ (3 + 2 * σ)) := by ring
          have ht2 : 2 * ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 *
              ‖x - y‖ ^ (2 * r₀) ≤ (2 * H_pow) * F x y := by
            have hrpow2 : ‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ) ≤ H_pow := by
              rw [← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
              have hexp : ((2 * r₀ : ℕ) : ℝ) + (3 + 2 * σ) = 2 * (r₀ : ℝ) + 3 + 2 * σ := by
                push_cast; ring
              rw [hexp]
              exact Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
            dsimp [F]
            calc 2 * ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀)
                = (2 * ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 *
                    ‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ)) / ‖x - y‖ ^ (3 + 2 * σ) :=
                  (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos_xy _).ne').symm
              _ = 2 * (‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                    ‖x - y‖ ^ (3 + 2 * σ)) * (‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ)) := by
                  ring
              _ ≤ 2 * (‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                    ‖x - y‖ ^ (3 + 2 * σ)) * H_pow := by gcongr
              _ = (2 * H_pow) * (‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                    ‖x - y‖ ^ (3 + 2 * σ)) := by ring
          exact hR_op.trans
            ((mul_le_mul_of_nonneg_right hD_tri (pow_nonneg (norm_nonneg _) _)).trans
              (by rw [add_mul]; exact add_le_add ht1 ht2))
      have hint_x_ae : ∀ᵐ x ∂(volume.restrict (M.cell K)),
          ∫ y in B, (R x y τ) ^ 2 ≤
            (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x) +
              (2 * H_pow) * ∫ y in M.cell K, F x y := by
        filter_upwards [ae_restrict_mem (M.measurableSet_cell K), hint_F.prod_right_ae,
          hF_swap_int.prod_right_ae] with x hx hint_xy hint_yx
        have h1m_pos : 0 < 1 - τ := by linarith
        have himg_B : (fun y : E ↦ (1 - τ) • y + τ • x) '' B ⊆ M.cell K := by
          rintro _ ⟨y, hy, rfl⟩
          have hvec : (1 - τ) • y + τ • x = y + τ • (x - y) := by module
          dsimp only; rw [hvec]
          exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ.1.le, by linarith⟩
        have hint_shift_y : IntegrableOn (fun y : E ↦ F (y + τ • (x - y)) x) B := by
          let φ : E → E := fun y ↦ (1 - τ) • y + τ • x
          have hφ_inj : Set.InjOn φ B := fun y₁ _ y₂ _ h ↦
            smul_right_injective E h1m_pos.ne' (add_right_cancel h)
          have hφ_deriv : ∀ y ∈ B,
              HasFDerivWithinAt φ ((1 - τ) • ContinuousLinearMap.id ℝ E) B y := fun y _ ↦
            (((hasFDerivAt_id y).const_smul (1 - τ)).add_const (τ • x)).hasFDerivWithinAt
          have hdet : |LinearMap.det
              (((1 - τ) • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| =
              (1 - τ) ^ 3 := by
            rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
              ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
              abs_of_pos (pow_pos h1m_pos 3)]
          have hdet' : |((1 - τ) • ContinuousLinearMap.id ℝ E).det| = (1 - τ) ^ 3 := hdet
          have hint_yx_on : IntegrableOn (fun z : E ↦ F z x) (M.cell K) := hint_yx
          have h1 := ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
            (μ := volume) measurableSet_ball hφ_deriv hφ_inj (fun z ↦ F z x)).mp
            (hint_yx_on.mono_set himg_B)).const_mul ((1 - τ)⁻¹ ^ 3)
          exact IntegrableOn.congr_fun h1 (fun y _ ↦ by
            dsimp [φ]
            rw [show (1 - τ) • y + τ • x = y + τ • (x - y) by module, hdet',
              inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 h1m_pos.ne'), one_mul])
            measurableSet_ball
        have hint_xy_on : IntegrableOn (fun y : E ↦ F x y) (M.cell K) := hint_xy
        have hint_y_le : ∫ y in B, (R x y τ) ^ 2 ≤
            ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ∫ y in B, F (y + τ • (x - y)) x) +
              ((2 * H_pow) * ∫ y in B, F x y) := by
          rw [← integral_const_mul (2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow),
            ← integral_const_mul (2 * H_pow),
            ← integral_add (hint_shift_y.const_mul _) ((hint_xy_on.mono_set hball).const_mul _)]
          refine setIntegral_mono_on
            (integrableOn_ball_of_continuous xK rB
              ((hR_cont.comp (continuous_const.prodMk
                (continuous_id.prodMk continuous_const))).pow 2))
            ((hint_shift_y.const_mul _).add ((hint_xy_on.mono_set hball).const_mul _))
            measurableSet_ball (hpt_xy x hx)
        have h1_le := M.setIntegral_ball_comp_affine_le hball hx hτ.1 hτ_half
          (fun z ↦ hF_nn z x) (hint_yx : IntegrableOn (fun z ↦ F z x) (M.cell K) volume)
        have h2_le : ∫ y in B, F x y ≤ ∫ y in M.cell K, F x y :=
          setIntegral_mono_set hint_xy_on (Filter.Eventually.of_forall (hF_nn x))
            hball.eventuallySubset
        dsimp only [B, rB, hK] at hint_y_le h1_le h2_le ⊢
        calc ∫ y in ball xK (ρ * M.cellDiam K), (R x y τ) ^ 2
            ≤ ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) *
                  ∫ y in ball xK (ρ * M.cellDiam K), F (y + τ • (x - y)) x) +
                ((2 * H_pow) * ∫ y in ball xK (ρ * M.cellDiam K), F x y) := hint_y_le
          _ ≤ ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x)) +
                ((2 * H_pow) * ∫ y in M.cell K, F x y) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (a := 2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) h1_le
                  (by positivity))
                (mul_le_mul_of_nonneg_left (a := 2 * H_pow) h2_le (by positivity))
      calc ∫ x in M.cell K, ∫ y in B, (R x y τ) ^ 2
          ≤ ∫ x in M.cell K,
              (((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) * ((2 : ℝ) ^ 3 * ∫ z in M.cell K, F z x)) +
                ((2 * H_pow) * ∫ y in M.cell K, F x y)) :=
            integral_mono_ae hint_R_prod.integral_prod_left
              ((hF_swap_int.integral_prod_left.const_mul _).const_mul _ |>.add
                (hint_F.integral_prod_left.const_mul _)) hint_x_ae
        _ = ((2 * (2 : ℝ) ^ (3 + 2 * σ) * H_pow) *
                ((2 : ℝ) ^ 3 * ∫ x in M.cell K, ∫ z in M.cell K, F z x)) +
              ((2 * H_pow) * ∫ x in M.cell K, ∫ y in M.cell K, F x y) := by
            rw [integral_add ((hF_swap_int.integral_prod_left.const_mul _).const_mul _)
              (hint_F.integral_prod_left.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ = (2 * (2 : ℝ) ^ (3 + 2 * σ) * 8 + 2) * H_pow *
              sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
            rw [hswap_F, hsem_eq]; norm_num; ring
        _ ≤ C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
            gcongr; exact le_max_left _ _
    · have hτ_ge : 1 / 2 ≤ τ := not_lt.mp hτ_half
      have hpt_yx : ∀ y ∈ B, ∀ x ∈ M.cell K,
          (R x y τ) ^ 2 ≤
            (τ ^ (3 + 2 * σ) * H_pow) * F (y + τ • (x - y)) y := by
        intro y hy x hx
        by_cases hxy : x = y
        · simp [R, fracTaylorRemKernel, hxy, F]
        · have hpos_xy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
          have hle_xy : ‖x - y‖ ≤ hK := by
            simpa [dist_eq_norm] using
              M.dist_le_cellDiam_of_mem_closure (subset_closure hx) (subset_closure (hball hy))
          let z := y + τ • (x - y)
          have hzy_eq : z - y = τ • (x - y) := by dsimp [z]; module
          have hpos_zy : 0 < ‖z - y‖ := by
            rw [hzy_eq, norm_smul, Real.norm_of_nonneg hτ.1.le]
            exact mul_pos hτ.1 hpos_xy
          have hR_op : (R x y τ) ^ 2 ≤
              ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀) := by
            have h1 : |R x y τ| ≤
                ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀ := by
              calc |R x y τ|
                  ≤ ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ *
                      ∏ _ : Fin r₀, ‖x - y‖ := by
                    simpa only [R, fracTaylorRemKernel, Real.norm_eq_abs] using
                      ContinuousMultilinearMap.le_opNorm
                        (iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y)
                        (fun _ : Fin r₀ ↦ x - y)
                _ = ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀ := by
                    simp [Finset.prod_const, Fintype.card_fin]
            calc (R x y τ) ^ 2 = |R x y τ| ^ 2 := (sq_abs _).symm
              _ ≤ (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ * ‖x - y‖ ^ r₀) ^ 2 := by
                  gcongr
              _ = ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀) := by
                  rw [mul_pow, ← pow_mul, mul_comm r₀ 2]
          have hrpow_zy : ‖x - y‖ ^ (2 * r₀) * ‖z - y‖ ^ (3 + 2 * σ) ≤
              τ ^ (3 + 2 * σ) * H_pow := by
            have hzy_norm : ‖z - y‖ ^ (3 + 2 * σ) =
                τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (3 + 2 * σ) := by
              rw [hzy_eq, norm_smul, Real.norm_of_nonneg hτ.1.le,
                Real.mul_rpow hτ.1.le hpos_xy.le]
            rw [hzy_norm]
            calc ‖x - y‖ ^ (2 * r₀) * (τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (3 + 2 * σ))
                = τ ^ (3 + 2 * σ) * (‖x - y‖ ^ (2 * r₀) * ‖x - y‖ ^ (3 + 2 * σ)) := by ring
              _ = τ ^ (3 + 2 * σ) * ‖x - y‖ ^ (2 * (r₀ : ℝ) + 3 + 2 * σ) := by
                  rw [← Real.rpow_natCast ‖x - y‖ (2 * r₀), ← Real.rpow_add hpos_xy]
                  congr 2; push_cast; ring
              _ ≤ τ ^ (3 + 2 * σ) * H_pow := by
                  gcongr
                  exact Real.rpow_le_rpow hpos_xy.le hle_xy (by positivity)
          dsimp [F]
          calc (R x y τ) ^ 2
              ≤ ‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 * ‖x - y‖ ^ (2 * r₀) :=
                hR_op
            _ = (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 *
                  ‖x - y‖ ^ (2 * r₀) * ‖z - y‖ ^ (3 + 2 * σ)) / ‖z - y‖ ^ (3 + 2 * σ) :=
                (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos_zy _).ne').symm
            _ = (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                  ‖z - y‖ ^ (3 + 2 * σ)) * (‖x - y‖ ^ (2 * r₀) * ‖z - y‖ ^ (3 + 2 * σ)) := by
                ring
            _ ≤ (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                  ‖z - y‖ ^ (3 + 2 * σ)) * (τ ^ (3 + 2 * σ) * H_pow) := by gcongr
            _ = (τ ^ (3 + 2 * σ) * H_pow) *
                  (‖iteratedFDeriv ℝ r₀ u z - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
                    ‖z - y‖ ^ (3 + 2 * σ)) := by ring
      have hint_y_ae : ∀ᵐ y ∂(volume.restrict B),
          ∫ x in M.cell K, (R x y τ) ^ 2 ≤
            (τ ^ (3 + 2 * σ) * H_pow) * (τ⁻¹ ^ 3 * ∫ z in M.cell K, F z y) := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae_restrict_of_subset hball hF_swap_int.prod_right_ae] with y hy hint_zy
        have himg_K : (fun x : E ↦ τ • x + (1 - τ) • y) '' M.cell K ⊆ M.cell K := by
          rintro _ ⟨x, hx, rfl⟩
          have hvec : τ • x + (1 - τ) • y = y + τ • (x - y) := by module
          dsimp only; rw [hvec]
          exact (M.convex_cell K).add_smul_sub_mem (hball hy) hx ⟨hτ.1.le, hτ.2.le⟩
        have hint_xy_on : IntegrableOn (fun z : E ↦ F z y) (M.cell K) := hint_zy
        have hint_shift_x : IntegrableOn (fun x : E ↦ F (y + τ • (x - y)) y) (M.cell K) := by
          let φ : E → E := fun x ↦ τ • x + (1 - τ) • y
          have hφ_inj : Set.InjOn φ (M.cell K) := fun x₁ _ x₂ _ h ↦
            smul_right_injective E hτ.1.ne' (add_right_cancel h)
          have hφ_deriv : ∀ x ∈ M.cell K,
              HasFDerivWithinAt φ (τ • ContinuousLinearMap.id ℝ E) (M.cell K) x := fun x _ ↦
            (((hasFDerivAt_id x).const_smul τ).add_const ((1 - τ) • y)).hasFDerivWithinAt
          have hdet : |LinearMap.det
              ((τ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)| = τ ^ 3 := by
            rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
              ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
              abs_of_pos (pow_pos hτ.1 3)]
          have hdet' : |(τ • ContinuousLinearMap.id ℝ E).det| = τ ^ 3 := hdet
          have h1 := ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
            (μ := volume) (M.measurableSet_cell K) hφ_deriv hφ_inj (fun z ↦ F z y)).mp
            (hint_xy_on.mono_set himg_K)).const_mul (τ⁻¹ ^ 3)
          exact IntegrableOn.congr_fun h1 (fun x _ ↦ by
            dsimp [φ]
            rw [show τ • x + (1 - τ) • y = y + τ • (x - y) by module, hdet',
              inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hτ.1.ne'), one_mul])
            (M.measurableSet_cell K)
        have hint_x_le : ∫ x in M.cell K, (R x y τ) ^ 2 ≤
            (τ ^ (3 + 2 * σ) * H_pow) * ∫ x in M.cell K, F (y + τ • (x - y)) y := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on
            (M.integrableOn_cell_of_continuous K
              ((hR_cont.comp (continuous_id.prodMk
                (continuous_const.prodMk continuous_const))).pow 2))
            (hint_shift_x.const_mul _) (M.measurableSet_cell K) (hpt_yx y hy)
        have hch := M.setIntegral_cell_comp_affine_le hball hy hτ.1 hτ.2 (hF_nn · y) hint_xy_on
        exact hint_x_le.trans (mul_le_mul_of_nonneg_left hch (by positivity))
      have hτ_coeff : (τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3 ≤ 8 * H_pow := by
        have h1 : τ ^ (3 + 2 * σ) ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le (by linarith)
        have h2 : τ⁻¹ ^ 3 ≤ 8 := by
          have hinv : τ⁻¹ ≤ 2 := (inv_le_comm₀ hτ.1 zero_lt_two).mpr (by linarith)
          calc τ⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hτ.1.le) hinv 3
            _ = 8 := by norm_num
        calc (τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3
            = (τ ^ (3 + 2 * σ) * τ⁻¹ ^ 3) * H_pow := by ring
          _ ≤ (1 * 8) * H_pow := by gcongr
          _ = 8 * H_pow := by ring
      rw [integral_pair_swap (f := fun x y ↦ (R x y τ) ^ 2) hint_R_prod]
      have hF_swap_int_on : IntegrableOn (fun y : E ↦ ∫ z in M.cell K, F z y) (M.cell K) :=
        hF_swap_int.integral_prod_left
      calc ∫ y in B, ∫ x in M.cell K, (R x y τ) ^ 2
          ≤ ∫ y in B, ((τ ^ (3 + 2 * σ) * H_pow) * (τ⁻¹ ^ 3 * ∫ z in M.cell K, F z y)) :=
            integral_mono_ae hint_R_prod.integral_prod_right
              (((hF_swap_int_on.mono_set hball).const_mul _).const_mul _)
              hint_y_ae
        _ = ((τ ^ (3 + 2 * σ) * H_pow) * τ⁻¹ ^ 3) * ∫ y in B, ∫ z in M.cell K, F z y := by
            simp_rw [← mul_assoc]; exact integral_const_mul _ _
        _ ≤ (8 * H_pow) * ∫ y in M.cell K, ∫ z in M.cell K, F z y := by
            refine mul_le_mul hτ_coeff
              (setIntegral_mono_set hF_swap_int_on
                (Filter.Eventually.of_forall fun y ↦
                  setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ hF_nn _ y)
                hball.eventuallySubset)
              (setIntegral_nonneg measurableSet_ball fun _ _ ↦
                setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ hF_nn _ _)
              (by positivity)
        _ = 8 * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by rw [hswap_F]
        _ ≤ C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
            gcongr; exact le_max_right _ _
  have hrep_k : ∀ x : E, u x - ballAvgTaylorPoly r₀ xK rB u x =
      (k.factorial : ℝ)⁻¹ * (volume.real B)⁻¹ *
        ∫ y in B, ∫ τ in (0 : ℝ)..1, (1 - τ) ^ k * R x y τ := hrep
  have hmain := M.ballAvgTaylorPoly_rem_l2_le_of_kernel_bound r₀ k K xK hrB hu R hR_cont hrep_k
    (integrableOn_const (hs := by simp)) hR_pt
  rw [setIntegral_const, smul_eq_mul] at hmain
  simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0)]
    at hmain
  have hB_eq : volume.real B = ω₃ * ρ ^ 3 * hK ^ 3 := by
    dsimp only [B, ω₃, rB]
    rw [Measure.real, Measure.addHaar_ball volume xK hrB.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hrB.le 3), Measure.real, mul_comm]
    ring
  have hcoeff_fin : ((k.factorial : ℝ)⁻¹) ^ 2 * (volume.real B)⁻¹ *
      ((1 - 0 : ℝ) * (C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u)) =
      C_rem * hK ^ (2 * ((r₀ : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    have hpow_div : hK⁻¹ ^ 3 * H_pow = hK ^ (2 * ((r₀ : ℝ) + σ)) := by
      dsimp [H_pow]
      rw [inv_pow, ← Real.rpow_natCast hK 3, ← div_eq_inv_mul, ← Real.rpow_sub hhK]
      congr 1; ring
    rw [hB_eq]
    calc ((k.factorial : ℝ)⁻¹) ^ 2 * (ω₃ * ρ ^ 3 * hK ^ 3)⁻¹ *
          ((1 - 0 : ℝ) * (C_unif * H_pow * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u))
        = (((k.factorial : ℝ)⁻¹) ^ 2 * ω₃⁻¹ * ρ⁻¹ ^ 3 * C_unif) *
            (hK⁻¹ ^ 3 * H_pow) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
          ring
      _ = C_rem * hK ^ (2 * ((r₀ : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
          rw [hpow_div]
  exact hmain.trans_eq hcoeff_fin

private lemma exists_fderiv_ballAvgTaylorPoly_pos_frac_l2_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C_dir > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (r₀ + 1) u →
        M.cellDiam K ^ 2 *
          ∫ x in M.cell K,
            ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * M.cellDiam K) u z) x‖ ^ 2 ≤
        C_dir * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
          sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let k' := r₀ - 1
  have hk'_succ : k' + 1 = r₀ := Nat.sub_add_cancel hr₀
  have hex_k' : ∃ C' > 0, ∀ (K : M.Cell) (xK : E),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ v : E → ℝ, ContDiff ℝ (k' + 1) v →
        ∫ x in M.cell K, (v x - ballAvgTaylorPoly k' xK (ρ * M.cellDiam K) v x) ^ 2 ≤
          C' * M.cellDiam K ^ (2 * ((k' : ℝ) + σ)) *
            sobolevSeminormSq ((k' : ℝ) + σ) (M.cell K) v := by
    rcases Nat.eq_zero_or_pos k' with hk0 | hk_pos
    · refine ⟨(volume.real (Metric.ball (0 : E) 1))⁻¹ * ρ⁻¹ ^ 3, by
        have hvol_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
          ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
        positivity, fun K xK hball v hv ↦ ?_⟩
      rw [hk0, Nat.cast_zero, zero_add, sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one hσ0 hσ1]
      exact M.ballAvgTaylorPoly_zero_l2_le hρ K xK hball hσ0 hσ1 (by simpa [hk0] using hv)
    · exact M.exists_ballAvgTaylorPoly_pos_frac_l2_le hρ k' hk_pos hσ0 hσ1
  obtain ⟨C', hC', hbound'⟩ := hex_k'
  refine ⟨3 * C', by positivity, fun K xK hball u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let b : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  have hu_r₀ : ContDiff ℝ r₀ u := hu.of_le (by exact_mod_cast Nat.le_succ r₀)
  have hu_k'1 : ContDiff ℝ (k' + 1) u := by
    have hcast : (k' : WithTop ℕ∞) + 1 = (r₀ : WithTop ℕ∞) := by exact_mod_cast hk'_succ
    rw [hcast]; exact hu_r₀
  have hP_diff := FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (ballAvgTaylorPoly_mem_polyFunSubmodule r₀ xK (ρ * hK) hu_r₀)
  have h_op_le : ∀ x : E,
      ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2 ≤
        ∑ i : Fin 3,
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
    intro x
    let L := fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x
    have hL_apply : ∀ v : E, L v =
        fderiv ℝ u x v - ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z v) x := by
      intro v
      change fderiv ℝ (u - ballAvgTaylorPoly r₀ xK (ρ * hK) u) x v = _
      rw [fderiv_sub (hu.differentiable (by norm_num) x) (hP_diff.1 x), sub_apply]
      have hball_eq : ballAvgTaylorPoly r₀ xK (ρ * hK) u =
          ballAvgTaylorPoly (k' + 1) xK (ρ * hK) u := by rw [hk'_succ]
      rw [hball_eq, fderiv_ballAvgTaylorPoly_succ k' xK (ρ * hK) hu_k'1 x v]
    have hL_norm : ‖L‖ ≤ Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2) := by
      rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
      intro v
      have hLv : L v = ∑ i : Fin 3, ⟪b i, v⟫ * L (b i) := by
        conv_lhs => rw [← b.sum_repr v]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, b.repr_apply_apply]
      rw [hLv, Real.norm_eq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun i ↦ ⟪b i, v⟫) (fun i ↦ L (b i))
      have hv_sq : ∑ i : Fin 3, ⟪b i, v⟫ ^ 2 = ‖v‖ ^ 2 := by
        simp_rw [← b.repr_apply_apply]
        have h1 := b.repr.norm_map v
        rw [EuclideanSpace.norm_eq] at h1
        have h2 := congrArg (fun t ↦ t ^ 2) h1
        dsimp only at h2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
        simpa [Real.norm_eq_abs, sq_abs] using h2
      rw [hv_sq] at hcs
      have habs_sq : |∑ i : Fin 3, ⟪b i, v⟫ * L (b i)| ^ 2 ≤
          (Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2) * ‖v‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
        exact hcs
      nlinarith [abs_nonneg (∑ i : Fin 3, ⟪b i, v⟫ * L (b i)),
        mul_nonneg (Real.sqrt_nonneg (∑ i : Fin 3, (L (b i)) ^ 2)) (norm_nonneg v)]
    calc ‖L‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin 3, (L (b i)) ^ 2)) ^ 2 := by gcongr
      _ = ∑ i : Fin 3, (L (b i)) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ i : Fin 3,
            (fderiv ℝ u x (b i) -
              ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
          simp_rw [hL_apply]
  have hk'_le : (k' : WithTop ℕ∞) + 1 + 1 ≤ (r₀ : WithTop ℕ∞) + 1 := by
    exact_mod_cast show k' + 1 + 1 ≤ r₀ + 1 by omega
  have hvi_cd : ∀ i : Fin 3, ContDiff ℝ (k' + 1) (fun z : E ↦ fderiv ℝ u z (b i)) := fun i ↦
    (hu.fderiv_right hk'_le).clm_apply contDiff_const
  have hsum_int : ∀ i : Fin 3,
      IntegrableOn
        (fun x : E ↦
          (fderiv ℝ u x (b i) -
            ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2)
        (M.cell K) := fun i ↦
    M.integrableOn_cell_of_continuous K
      (((hvi_cd i).continuous.sub
        (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (ballAvgTaylorPoly_mem_polyFunSubmodule k' xK (ρ * hK)
            ((hvi_cd i).of_le (by exact_mod_cast Nat.le_succ k')))).1.continuous).pow 2)
  have hlhs_int : IntegrableOn
      (fun x : E ↦ ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2)
      (M.cell K) := by
    have hfd_eq : ∀ x : E,
        fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x =
          fderiv ℝ u x - fderiv ℝ (ballAvgTaylorPoly r₀ xK (ρ * hK) u) x := fun x ↦
      fderiv_sub (hu.differentiable (by norm_num) x) (hP_diff.1 x)
    simp_rw [hfd_eq]
    have h1_le : (1 : WithTop ℕ∞) + 1 ≤ (r₀ : WithTop ℕ∞) + 1 := by
      exact_mod_cast show 1 + 1 ≤ r₀ + 1 by omega
    exact M.integrableOn_cell_of_continuous K
      (((hu.fderiv_right h1_le).continuous.sub hP_diff.2).norm.pow 2)
  have hterm_le : ∀ i : Fin 3,
      ∫ x in M.cell K,
        (fderiv ℝ u x (b i) -
          ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 ≤
        C' * hK ^ (2 * ((k' : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
    intro i
    have h1 := hbound' K xK hball (fun z : E ↦ fderiv ℝ u z (b i)) (hvi_cd i)
    have hu_k'2 : ContDiff ℝ (k' + 2) u := by
      have hc : (k' : WithTop ℕ∞) + 2 = (r₀ : WithTop ℕ∞) + 1 := by
        exact_mod_cast show k' + 2 = r₀ + 1 by omega
      rw [hc]; exact hu
    have h2 := M.sobolevSeminormSq_fderiv_apply_le K k' hσ0 hσ1 hu_k'2 (b.orthonormal.1 i)
    have hk'_cast : ((k' + 1 : ℕ) : ℝ) + σ = (r₀ : ℝ) + σ := by
      exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) + σ) hk'_succ
    rw [hk'_cast] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC'.le (Real.rpow_nonneg hhK.le _)))
  have hpow_eq : hK ^ 2 * hK ^ (2 * ((k' : ℝ) + σ)) = hK ^ (2 * ((r₀ : ℝ) + σ)) := by
    have hk'_r : (k' : ℝ) + 1 = (r₀ : ℝ) := by exact_mod_cast hk'_succ
    rw [← Real.rpow_natCast hK 2, ← Real.rpow_add hhK]
    congr 1; push_cast; linarith
  calc hK ^ 2 *
        ∫ x in M.cell K,
          ‖fderiv ℝ (fun z ↦ u z - ballAvgTaylorPoly r₀ xK (ρ * hK) u z) x‖ ^ 2
      ≤ hK ^ 2 *
          ∫ x in M.cell K,
            ∑ i : Fin 3,
              (fderiv ℝ u x (b i) -
                ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hlhs_int
            (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hsum_int i)
            (M.measurableSet_cell K) fun x _ ↦ h_op_le x) (sq_nonneg hK)
    _ = hK ^ 2 *
          ∑ i : Fin 3,
            ∫ x in M.cell K,
              (fderiv ℝ u x (b i) -
                ballAvgTaylorPoly k' xK (ρ * hK) (fun z ↦ fderiv ℝ u z (b i)) x) ^ 2 := by
        rw [integral_finset_sum_real _ _ fun i _ ↦ hsum_int i]
    _ ≤ hK ^ 2 *
          ∑ _i : Fin 3,
            (C' * hK ^ (2 * ((k' : ℝ) + σ)) * sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u) := by
        gcongr with i _; exact hterm_le i
    _ = (3 * C') * (hK ^ 2 * hK ^ (2 * ((k' : ℝ) + σ))) *
          sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        simp [Finset.sum_const, Fintype.card_fin]; ring
    _ = (3 * C') * hK ^ (2 * ((r₀ : ℝ) + σ)) *
          sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by rw [hpow_eq]

/-- **Three-dimensional fractional-order polyhedral Bramble--Hilbert approximation**: for a
conforming polyhedral mesh `M` in `d = 3`, `ρ > 0`, `m ∈ ℕ`, and `1 / 2 < t ≤ m + 1` with
`r₀ = ⌊t⌋₊`, there exists a constant `C_real > 0` (uniform over cells `K`, ball centers `xK`,
faces `e`, and functions `u`) such that for every cell `K` containing
`Metric.ball xK (ρ * M.cellDiam K)`, face `e ∈ M.cellFaces K`, and `u ∈ C^{r₀ + 1}(ℝ^3)`, the
cellwise `L^2(K)` projection `Q_{m,K} u` satisfies the combined cell and face error estimate at
rate `h_K^{2t}` in terms of `sobolevSeminormSq t (M.cell K) u`. -/
theorem exists_cellL2Proj_fractional_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t ≤ (m : ℝ) + 1) :
    ∃ C_real > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (Nat.floor t + 1) u →
        (∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          (if (1 : ℝ) ≤ t then
            M.cellDiam K ^ 2 *
              ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - (M.cellL2Proj m K u).1 z) x‖ ^ 2
          else 0) +
          M.cellDiam K *
            ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_real * M.cellDiam K ^ (2 * t) * sobolevSeminormSq t (M.cell K) u := by
  let r₀ := Nat.floor t
  let σ := t - (r₀ : ℝ)
  have ht_nn : 0 ≤ t := by linarith
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr (Nat.floor_le ht_nn)
  have hσ_lt1 : σ < 1 := sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Nat.lt_floor_add_one t)
  have ht_eq : t = (r₀ : ℝ) + σ := by dsimp [σ]; ring
  rcases eq_or_lt_of_le hσ_nn with hσ_zero | hσ_pos
  · have ht_nat : t = (r₀ : ℝ) := by linarith
    have hr₀_lo : 1 ≤ r₀ := by
      by_contra h0
      simp only [not_le, Nat.lt_one_iff] at h0
      rw [h0, Nat.cast_zero] at ht_nat
      linarith
    have hr₀_hi : r₀ ≤ m + 1 := by
      have : (r₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨C_int, hC_int, hint⟩ := M.exists_cellL2Proj_integer_bound hρ m r₀ hr₀_lo hr₀_hi
    refine ⟨2 * C_int, by positivity, fun K xK hball e he u hu ↦ ?_⟩
    let hK := M.cellDiam K
    have hhK : 0 < hK := M.cellDiam_pos K
    have ht_ge1 : (1 : ℝ) ≤ t := by
      have h1_le_r₀ : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_lo
      linarith
    obtain ⟨hh1, htr⟩ := hint K xK hball e he u (hu.of_le (by exact_mod_cast Nat.le_succ r₀))
    have hsem : sobolevSeminormSq t (M.cell K) u =
        ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
      rw [ht_nat]; exact sobolevSeminormSq_of_nat r₀ (M.cell K) u
    have hpow1 : hK ^ (2 * t) = hK ^ (2 * r₀) := by
      rw [ht_nat, ← Real.rpow_natCast hK (2 * r₀)]; congr 1; push_cast; ring
    have hpow2 : hK * hK ^ (2 * r₀ - 1) = hK ^ (2 * r₀) := by
      have h2r : 2 * r₀ = (2 * r₀ - 1) + 1 := by omega
      conv_rhs => rw [h2r, pow_succ, mul_comm]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_ge1 h), hsem, hpow1]
    have htr' := mul_le_mul_of_nonneg_left htr hhK.le
    have htr'' : hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_int * hK ^ (2 * r₀) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
      calc hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
          ≤ hK * (C_int * hK ^ (2 * r₀ - 1) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2) :=
            htr'
        _ = C_int * (hK * hK ^ (2 * r₀ - 1)) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by
            ring
        _ = C_int * hK ^ (2 * r₀) * ∫ x in M.cell K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2 := by rw [hpow2]
    dsimp only [hK] at hh1 htr''
    exact (add_le_add hh1 htr'').trans_eq (by ring)
  · rcases Nat.eq_zero_or_pos r₀ with hr0 | hr_pos
    · have ht_lt1 : t < 1 := by dsimp [r₀] at hr0; exact (Nat.floor_eq_zero).mp hr0
      have hσ_gt_half : 1 / 2 < σ := by dsimp [σ]; rw [hr0, Nat.cast_zero, sub_zero]; exact ht0
      have hσ_eq_t : σ = t := by dsimp [σ]; rw [hr0, Nat.cast_zero, sub_zero]
      obtain ⟨C_zero, hC_zero, hzero⟩ := M.exists_cellL2Proj_zero_frac_bound hρ m hσ_gt_half hσ_lt1
      refine ⟨C_zero, hC_zero, fun K xK hball e he u hu ↦ ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_lt1)), add_zero,
        sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one (by linarith) ht_lt1]
      have h1 := hzero K xK hball e he u (by simpa [r₀, hr0] using hu)
      simpa only [hσ_eq_t] using h1
    · have ht_ge1 : (1 : ℝ) ≤ t := by
        have : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_pos
        linarith
      have hr₀_le_m : r₀ ≤ m := by
        have : (r₀ : ℝ) < (m : ℝ) + 1 := by linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      obtain ⟨C_proj, hC_proj, hproj⟩ := M.cellL2Proj_h1_trace_of_poly_bounds hρ m
      obtain ⟨C_rem, hC_rem, hrem⟩ := M.exists_ballAvgTaylorPoly_pos_frac_l2_le hρ r₀ hr_pos
        hσ_pos hσ_lt1
      obtain ⟨C_dir, hC_dir, hdir⟩ := M.exists_fderiv_ballAvgTaylorPoly_pos_frac_l2_le hρ r₀ hr_pos
        hσ_pos hσ_lt1
      refine ⟨2 * C_proj * (C_rem + C_dir), by positivity, fun K xK hball e he u hu ↦ ?_⟩
      let hK := M.cellDiam K
      have hhK : 0 < hK := M.cellDiam_pos K
      let P := ballAvgTaylorPoly r₀ xK (ρ * hK) u
      have hP_mem : P ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) m :=
        Module.polyFunSubmodule_mono hr₀_le_m
          (ballAvgTaylorPoly_mem_polyFunSubmodule r₀ xK (ρ * hK)
            (hu.of_le (by exact_mod_cast Nat.le_succ r₀)))
      have hfl_r₀ : Nat.floor ((r₀ : ℝ) + σ) = r₀ :=
        Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
      have hσ_ne : ((r₀ : ℝ) + σ) - (r₀ : ℝ) ≠ 0 := by linarith
      have hsem_nn : 0 ≤ sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        rw [sobolevSeminormSq_def]
        dsimp only
        have hσ_eq : (r₀ : ℝ) + σ - (⌊(r₀ : ℝ) + σ⌋₊ : ℝ) = σ := by
          rw [hfl_r₀]; ring
        rw [hσ_eq, ite_eq_right_iff.mpr fun h ↦ False.elim (hσ_pos.ne' h)]
        exact setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
          setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hB_tot : (∫ x in M.cell K, (u x - P x) ^ 2) +
          hK ^ 2 * ∫ x in M.cell K, ‖fderiv ℝ (fun z ↦ u z - P z) x‖ ^ 2 ≤
          (C_rem + C_dir) * hK ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        nlinarith [add_le_add (hrem K xK hball u hu) (hdir K xK hball u hu)]
      obtain ⟨hh1, htr⟩ := hproj K xK hball e he u P
        (hu.of_le (by exact_mod_cast Nat.le_add_left 1 r₀)) hP_mem (by positivity) hB_tot
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_ge1 h), ht_eq]
      have htr' := mul_le_mul_of_nonneg_left htr hhK.le
      have htr'' : M.cellDiam K *
          ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
          C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
            sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
        dsimp only [hK] at htr' hhK
        calc M.cellDiam K * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
            ≤ M.cellDiam K * (C_proj * (M.cellDiam K)⁻¹ *
                ((C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                  sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u)) := htr'
          _ = (M.cellDiam K * (M.cellDiam K)⁻¹) *
                (C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                  sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u) := by ring
          _ = C_proj * (C_rem + C_dir) * M.cellDiam K ^ (2 * ((r₀ : ℝ) + σ)) *
                sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) u := by
              rw [mul_inv_cancel₀ hhK.ne', one_mul]
      dsimp only [hK] at hh1
      rw [← mul_assoc, ← mul_assoc] at hh1
      exact (add_le_add hh1 htr'').trans_eq (by ring)

end BrambleHilbert

end PolyhedralMesh

end NumericalAnalysis.PolyhedralFEM

end
