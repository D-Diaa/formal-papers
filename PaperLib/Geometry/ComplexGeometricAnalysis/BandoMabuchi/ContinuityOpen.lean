/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.AubinVariation
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.EllipticInvert
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.MongeAmpereOp

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.Geometry.Riemannian.EllipticRegularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Continuity-Path Openness, Local Uniqueness, and Aubin Functional Monotonicity

standard Lean axioms Banach-space infrastructure for Step C of the Bando–Mabuchi uniqueness
proof:
1. Openness and smooth characterization of the Kähler candidate cone `kahlerCandidateSet` in
   `ManifoldC2Alpha A α`.
2. Local branch existence, strict differentiability, and local uniqueness for the nonlinear
   continuity operator `contOp` at any smooth solution `(t₀, φ₀)` with `0 < t₀ < 1`.
3. Specialization of local uniqueness to the trivial branch `φ₀ = 0`.
4. Nonnegative derivative of `archimedeanAubinJ` along any smooth family coinciding near `t₀ ≤ 1`
   with a `HasDerivAt` curve in `ManifoldC2Alpha A α`.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix NNReal Real RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Compact Positive-Definite Lower Bounds and `kahlerCandidateSet` -/

section KahlerCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem dotProduct_mulVec_eq_sum {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    star v ⬝ᵥ G.mulVec v = ∑ a : Fin d, ∑ c : Fin d, v a * G a c * v c := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A continuous family of real positive-definite matrices on a compact space admits a uniform
positive quadratic-form lower bound. -/
private theorem exists_pos_lower_bound_of_posDef_compact {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {d : ℕ} (G : K → Matrix (Fin d) (Fin d) ℝ)
    (hcont : ∀ a c : Fin d, Continuous (fun y : K ↦ G y a c))
    (hpd : ∀ y : K, (G y).PosDef) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (y : K) (v : Fin d → ℝ),
      c₀ * (∑ a : Fin d, (v a) ^ 2) ≤ ∑ a : Fin d, ∑ c : Fin d, v a * G y a c * v c := by
  by_cases hK : IsEmpty K
  · exact ⟨1, one_pos, fun y ↦ hK.elim y⟩
  rw [not_isEmpty_iff] at hK
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, one_pos, fun _ _ ↦ by simp⟩
  let S : Set (Fin d → ℝ) := {v | ∑ a : Fin d, (v a) ^ 2 = 1}
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage
      (continuous_finset_sum_real _ _ fun a _ ↦ (continuous_apply a).pow 2)
  have hS_sub : S ⊆ closedBall (0 : Fin d → ℝ) 1 := fun v hv ↦ by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    have hsq : (v a) ^ 2 ≤ 1 := by
      rw [← hv]
      exact Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg (v k))
        (Finset.mem_univ a)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v a), abs_nonneg (v a)]
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset
    hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    let a₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    refine ⟨Pi.single a₀ (1 : ℝ), ?_⟩
    simp [S, Pi.single_apply]
  let q : K × (Fin d → ℝ) → ℝ := fun p ↦ ∑ a : Fin d, ∑ c : Fin d, p.2 a * G p.1 a c * p.2 c
  have hq_cont : Continuous q :=
    continuous_finset_sum_real _ _ fun a _ ↦ continuous_finset_sum_real _ _ fun c _ ↦
      (((continuous_apply a).comp continuous_snd).mul ((hcont a c).comp continuous_fst)).mul
        ((continuous_apply c).comp continuous_snd)
  obtain ⟨⟨y₀, v₀⟩, hp₀_mem, hp₀_min⟩ :=
    (isCompact_univ.prod hS_compact).exists_isMinOn
      (univ_nonempty.prod hS_nonempty) hq_cont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hsum : ∑ a : Fin d, (v₀ a) ^ 2 = 1 := hp₀_mem.2
    simp [h0] at hsum
  have hc₀_pos : 0 < q (y₀, v₀) := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.1 (hpd y₀)).2 hv₀_ne
    rwa [dotProduct_mulVec_eq_sum] at h
  refine ⟨q (y₀, v₀), hc₀_pos, fun y v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  have hsum_pos : 0 < ∑ a : Fin d, (v a) ^ 2 := by
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
      (Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg (v k))
        (Finset.mem_univ a))
  let r : ℝ := Real.sqrt (∑ a : Fin d, (v a) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hsum_pos
  have hr_sq : r ^ 2 = ∑ a : Fin d, (v a) ^ 2 := Real.sq_sqrt hsum_pos.le
  let w : Fin d → ℝ := r⁻¹ • v
  have hw_mem : w ∈ S := by
    change ∑ a : Fin d, (r⁻¹ * v a) ^ 2 = 1
    simp_rw [mul_pow, ← Finset.mul_sum, ← hr_sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
  have hmin : q (y₀, v₀) ≤ q (y, w) := hp₀_min ⟨mem_univ y, hw_mem⟩
  have hscale : ∑ a : Fin d, ∑ c : Fin d, v a * G y a c * v c = r ^ 2 * q (y, w) := by
    dsimp only [q, w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hr_pos.ne']
  rw [hscale, ← hr_sq, mul_comm]
  exact mul_le_mul_of_nonneg_left hmin (sq_nonneg r)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem holderSpace_norm_apply_le {K Y : Type*} [MetricSpace K]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ≥0}
    (f : HolderSpace α K Y) (y : K) : ‖f y‖ ≤ ‖f‖ := by
  have h1 : ‖f y‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
    rw [← HolderSpace.toBoundedContinuousFunction_apply]
    exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction y
  rw [HolderSpace.norm_def]
  exact h1.trans (le_add_of_nonneg_right (NNReal.coe_nonneg _))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem holderSpace_abs_apply_le_norm {K : Type*} [MetricSpace K] {α : ℝ≥0}
    (f : HolderSpace α K ℝ) (y : K) : |f y| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using holderSpace_norm_apply_le f y

private theorem chartPerturbedGramAt_entry {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i))
    (a c : Fin (Module.finrank ℝ E)) :
    chartPerturbedGramAt hσ A hα1 i u y a c =
      chartKahlerGramHolder hσ A hα1 i a c y + chartLeviEntryCLM A α i a c u y := by
  change (chartKahlerGramHolder hσ A hα1 i a c + chartLeviEntryCLM A α i a c u) y = _
  exact HolderSpace.add_apply _ _ y

private theorem chartPerturbedGramAt_isHermitian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i)) :
    (chartPerturbedGramAt hσ A hα1 i u y).IsHermitian := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  rw [Matrix.IsHermitian]
  ext a c
  rw [Matrix.conjTranspose_apply, star_trivial, chartPerturbedGramAt_entry,
    chartPerturbedGramAt_entry, chartKahlerGramHolder_apply, chartKahlerGramHolder_apply,
    Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartGramMatrix_apply,
    real_inner_comm, chartLeviEntryCLM_apply, chartLeviEntryCLM_apply]
  congr 1
  have hcd2 : ContDiffAt ℝ 2 (u ∘ (A.chart i).symm) y.1 :=
    (u.contDiffOn_chart i).contDiffAt
      ((isOpen_extChartAt_target (A.pt i)).mem_nhds (A.innerClosedBall_subset_target i y.2))
  have hsym := hcd2.isSymmSndFDerivAt (by simp)
  rw [u.chartSecondFDeriv_apply i y, hsym.eq (Module.finBasis ℝ E c) (Module.finBasis ℝ E a),
    hsym.eq (Complex.I • Module.finBasis ℝ E c) (Complex.I • Module.finBasis ℝ E a)]

/-- Open cone of `C^{2,α}` functions whose chartwise perturbed Gram matrices `G_σ + δG_u` are
everywhere positive definite. -/
def kahlerCandidateSet {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) : Set (ManifoldC2Alpha A α) :=
  {u | ∀ (i : Fin A.N) (y : ↥(A.innerClosedBall i)),
    (chartPerturbedGramAt hσ A hα1 i u y).PosDef}

@[simp]
theorem mem_kahlerCandidateSet_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (u : ManifoldC2Alpha A α) :
    u ∈ kahlerCandidateSet hσ A hα1 ↔
      ∀ (i : Fin A.N) (y : ↥(A.innerClosedBall i)),
        (chartPerturbedGramAt hσ A hα1 i u y).PosDef := Iff.rfl

/-- `kahlerCandidateSet` is open in `ManifoldC2Alpha A α`. -/
theorem isOpen_kahlerCandidateSet {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    IsOpen (kahlerCandidateSet hσ A hα1) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hrew : kahlerCandidateSet hσ A hα1 =
      ⋂ i : Fin A.N, {u | ∀ y : ↥(A.innerClosedBall i),
        (chartPerturbedGramAt hσ A hα1 i u y).PosDef} := by
    ext u; simp [kahlerCandidateSet]
  rw [hrew]
  refine isOpen_iInter_of_finite fun i ↦ Metric.isOpen_iff.2 fun u₀ hu₀ ↦ ?_
  let K := ↥(A.innerClosedBall i)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let d := Module.finrank ℝ E
  have hcont (a c : Fin d) : Continuous (fun y : K ↦ chartPerturbedGramAt hσ A hα1 i u₀ y a c) := by
    have heq : (fun y : K ↦ chartPerturbedGramAt hσ A hα1 i u₀ y a c) =
        fun y : K ↦ chartKahlerGramHolder hσ A hα1 i a c y +
          chartLeviEntryCLM A α i a c u₀ y :=
      funext fun y ↦ chartPerturbedGramAt_entry hσ A hα1 i u₀ y a c
    rw [heq]
    exact (chartKahlerGramHolder hσ A hα1 i a c).continuous.add
      (chartLeviEntryCLM A α i a c u₀).continuous
  obtain ⟨c₀, hc₀_pos, hlb⟩ :=
    exists_pos_lower_bound_of_posDef_compact (fun y : K ↦ chartPerturbedGramAt hσ A hα1 i u₀ y)
      hcont hu₀
  let M_norm : ℝ := ∑ a : Fin d, ∑ c : Fin d, ‖chartLeviEntryCLM A α i a c‖
  have hM_nn : 0 ≤ M_norm :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ norm_nonneg _
  refine ⟨c₀ / (2 * (M_norm + 1)), by positivity, fun u hu y ↦ ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨chartPerturbedGramAt_isHermitian hσ A hα1 i u y, fun v hv ↦ ?_⟩
  rw [dotProduct_mulVec_eq_sum]
  have hsum_pos : 0 < ∑ a : Fin d, (v a) ^ 2 := by
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (sq_pos_of_ne_zero ha)
      (Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg (v k))
        (Finset.mem_univ a))
  have hdiff_entry (a c : Fin d) :
      chartPerturbedGramAt hσ A hα1 i u y a c - chartPerturbedGramAt hσ A hα1 i u₀ y a c =
        chartLeviEntryCLM A α i a c (u - u₀) y := by
    rw [chartPerturbedGramAt_entry, chartPerturbedGramAt_entry, map_sub, HolderSpace.sub_apply]
    ring
  have hdiff_abs (a c : Fin d) :
      |v a * (chartPerturbedGramAt hσ A hα1 i u y a c -
        chartPerturbedGramAt hσ A hα1 i u₀ y a c) * v c| ≤
        ‖chartLeviEntryCLM A α i a c‖ * ‖u - u₀‖ * (∑ k : Fin d, (v k) ^ 2) := by
    have hva : (v a) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hvc : (v c) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ c)
    have hvv : |v a| * |v c| ≤ ∑ k : Fin d, (v k) ^ 2 := by
      have h1 : |v a| * |v c| ≤ ((v a) ^ 2 + (v c) ^ 2) / 2 := by
        nlinarith [sq_nonneg (|v a| - |v c|), sq_abs (v a), sq_abs (v c)]
      linarith
    have hL : |chartLeviEntryCLM A α i a c (u - u₀) y| ≤
        ‖chartLeviEntryCLM A α i a c‖ * ‖u - u₀‖ :=
      (holderSpace_abs_apply_le_norm _ y).trans ((chartLeviEntryCLM A α i a c).le_opNorm (u - u₀))
    rw [hdiff_entry a c, abs_mul, abs_mul]
    calc |v a| * |chartLeviEntryCLM A α i a c (u - u₀) y| * |v c|
        = |chartLeviEntryCLM A α i a c (u - u₀) y| * (|v a| * |v c|) := by ring
      _ ≤ (‖chartLeviEntryCLM A α i a c‖ * ‖u - u₀‖) * (∑ k : Fin d, (v k) ^ 2) :=
          mul_le_mul hL hvv (by positivity) (by positivity)
  have hdiff_sum :
      |(∑ a : Fin d, ∑ c : Fin d, v a * chartPerturbedGramAt hσ A hα1 i u y a c * v c) -
        (∑ a : Fin d, ∑ c : Fin d, v a * chartPerturbedGramAt hσ A hα1 i u₀ y a c * v c)| ≤
        M_norm * ‖u - u₀‖ * (∑ k : Fin d, (v k) ^ 2) := by
    have hrew_sub :
        (∑ a : Fin d, ∑ c : Fin d, v a * chartPerturbedGramAt hσ A hα1 i u y a c * v c) -
        (∑ a : Fin d, ∑ c : Fin d, v a * chartPerturbedGramAt hσ A hα1 i u₀ y a c * v c) =
        ∑ a : Fin d, ∑ c : Fin d,
          v a * (chartPerturbedGramAt hσ A hα1 i u y a c -
            chartPerturbedGramAt hσ A hα1 i u₀ y a c) * v c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hrew_sub]
    calc |∑ a : Fin d, ∑ c : Fin d,
            v a * (chartPerturbedGramAt hσ A hα1 i u y a c -
              chartPerturbedGramAt hσ A hα1 i u₀ y a c) * v c|
        ≤ ∑ a : Fin d, |∑ c : Fin d,
            v a * (chartPerturbedGramAt hσ A hα1 i u y a c -
              chartPerturbedGramAt hσ A hα1 i u₀ y a c) * v c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ c : Fin d,
            |v a * (chartPerturbedGramAt hσ A hα1 i u y a c -
              chartPerturbedGramAt hσ A hα1 i u₀ y a c) * v c| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d, ∑ c : Fin d,
            ‖chartLeviEntryCLM A α i a c‖ * ‖u - u₀‖ * (∑ k : Fin d, (v k) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hdiff_abs a c
      _ = M_norm * ‖u - u₀‖ * (∑ k : Fin d, (v k) ^ 2) := by
          dsimp only [M_norm]
          simp_rw [Finset.sum_mul]
  have hdist : ‖u - u₀‖ < c₀ / (2 * (M_norm + 1)) := by
    simpa only [mem_ball, dist_eq_norm] using hu
  have hsmall : M_norm * ‖u - u₀‖ < c₀ / 2 := by
    have hM_le : M_norm * (c₀ / (2 * (M_norm + 1))) ≤ c₀ / 2 := by
      have hdiv : M_norm / (M_norm + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      calc M_norm * (c₀ / (2 * (M_norm + 1))) = (M_norm / (M_norm + 1)) * (c₀ / 2) := by
            field_simp
        _ ≤ 1 * (c₀ / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = c₀ / 2 := one_mul _
    by_cases hM0 : M_norm = 0
    · rw [hM0, zero_mul]; exact half_pos hc₀_pos
    · exact (mul_lt_mul_of_pos_left hdist (lt_of_le_of_ne hM_nn (Ne.symm hM0))).trans_le hM_le
  have hlower := hlb y v
  have habs := (abs_le.1 hdiff_sum).1
  have hmul_lt : M_norm * ‖u - u₀‖ * (∑ k : Fin d, (v k) ^ 2) <
      (c₀ / 2) * (∑ k : Fin d, (v k) ^ 2) :=
    mul_lt_mul_of_pos_right hsmall hsum_pos
  have hhalf_pos : 0 < (c₀ / 2) * (∑ k : Fin d, (v k) ^ 2) := mul_pos (half_pos hc₀_pos) hsum_pos
  have hsplit : c₀ * (∑ a : Fin d, (v a) ^ 2) =
      (c₀ / 2) * (∑ k : Fin d, (v k) ^ 2) + (c₀ / 2) * (∑ k : Fin d, (v k) ^ 2) := by ring
  linarith

/-- Every smooth Kähler potential `φ` for `σ` embeds into `kahlerCandidateSet`. -/
theorem ofSmooth_mem_kahlerCandidateSet {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ : (σ.perturbedForm φ).IsKahler E) :
    ManifoldC2Alpha.ofSmooth A α hα1 φ ∈ kahlerCandidateSet hσ A hα1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hτ
  intro i y
  rw [chartPerturbedGramAt_ofSmooth hσ A hα1 hτ i y]
  exact Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
    (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))

/-- Conversely, a smooth function `φ` whose `C^{2,α}` embedding lies in `kahlerCandidateSet`
defines a Kähler metric `σ.perturbedForm φ`. -/
theorem isKahler_perturbedForm_of_mem_kahlerCandidateSet
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hmem : ManifoldC2Alpha.ofSmooth A α hα1 φ ∈ kahlerCandidateSet hσ A hα1) :
    (σ.perturbedForm φ).IsKahler E := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [hσ.isKahler_perturbedForm_iff φ, SmoothTwoForm.mem_kahlerPotentials_iff,
    SmoothTwoForm.tames_iff]
  intro x v hv
  let i := A.chartIndex x
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  have hx : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
  have hx_src : x ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using A.mem_source_chartIndex x
  have hx_base : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
  let b := Module.finBasis ℝ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let X (a : Fin (Module.finrank ℝ E)) : TangentSpace 𝓘(ℝ, E) x :=
    Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x
  let ξ : Fin (Module.finrank ℝ E) → ℝ := fun a ↦ b.repr (tr.continuousLinearMapAt ℝ x v) a
  have hv_eq : v = ∑ a : Fin (Module.finrank ℝ E), ξ a • X a := by
    have hsumE : tr.continuousLinearMapAt ℝ x v = ∑ a, ξ a • b a := (b.sum_repr _).symm
    calc v = tr.symmL ℝ x (tr.continuousLinearMapAt ℝ x v) :=
          (tr.symmL_continuousLinearMapAt hx_base v).symm
      _ = tr.symmL ℝ x (∑ a, ξ a • b a) := congrArg (tr.symmL ℝ x) hsumE
      _ = ∑ a, ξ a • tr.symmL ℝ x (b a) := by rw [map_sum]; simp_rw [map_smul]
      _ = ∑ a, ξ a • X a := Finset.sum_congr rfl fun a _ ↦ by
          dsimp only [X]; rw [Riemannian.Tensor.chartLocalFrame_eq_symmL]
  have hξ_ne : ξ ≠ 0 := by
    intro h0; apply hv; rw [hv_eq]
    simp [h0]
  have hentry (a c : Fin (Module.finrank ℝ E)) :
      (σ.perturbedForm φ).eval₂ x (X a) (J x (X c)) =
        chartPerturbedGramAt hσ A hα1 i (ManifoldC2Alpha.ofSmooth A α hα1 φ) y a c := by
    rw [chartPerturbedGramAt_entry, chartKahlerGramHolder_apply, chartLeviEntryCLM_apply]
    have h2 := (ManifoldC2Alpha.ofSmooth A α hα1 φ).chartSecondFDeriv_apply i y
    have hfun : ((ManifoldC2Alpha.ofSmooth A α hα1 φ : M → ℝ) ∘ (A.chart i).symm) =
        (φ ∘ (A.chart i).symm) :=
      funext fun w ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 φ _
    rw [h2, hfun, hx]
    have hLevi := realIDelDelBar_eval₂_chartLocalFrame_J (A.pt i) φ hx_src a c
    dsimp only at hLevi
    have hGσ : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hσ) (A.pt i) x) a c = σ.eval₂ x (X a) (J x (X c)) := by
      let _ := kahlerRiemannianBundle hσ
      rw [Riemannian.Tensor.chartGramMatrix_apply]
      exact hσ.toContMDiffRiemannianMetric_inner x (X a) (X c)
    rw [hGσ, show y.1 = extChartAt 𝓘(ℝ, E) (A.pt i) x from rfl, ← hLevi,
      SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]
  have heval_sum_left : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (w : TangentSpace 𝓘(ℝ, E) x),
      (σ.perturbedForm φ).eval₂ x (∑ a ∈ s, ξ a • X a) w =
        ∑ a ∈ s, ξ a * (σ.perturbedForm φ).eval₂ x (X a) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, SmoothBundleForm.eval₂_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothBundleForm.eval₂_add_left,
        SmoothBundleForm.eval₂_smul_left, smul_eq_mul, ih]
  have heval_sum_right : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (w : TangentSpace 𝓘(ℝ, E) x),
      (σ.perturbedForm φ).eval₂ x w (∑ c ∈ s, ξ c • J.toEndomorphism x (X c)) =
        ∑ c ∈ s, ξ c * (σ.perturbedForm φ).eval₂ x w (J.toEndomorphism x (X c)) := by
    intro s w
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, SmoothBundleForm.eval₂_zero_right]
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc, SmoothBundleForm.eval₂_add_right,
        SmoothBundleForm.eval₂_smul_right, smul_eq_mul, ih]
  have heval : (σ.perturbedForm φ).eval₂ x v (J x v) =
      star ξ ⬝ᵥ (chartPerturbedGramAt hσ A hα1 i
        (ManifoldC2Alpha.ofSmooth A α hα1 φ) y).mulVec ξ := by
    rw [dotProduct_mulVec_eq_sum]
    conv_lhs => rw [hv_eq]
    dsimp only
    rw [map_sum (J.toEndomorphism x)]
    simp_rw [map_smul]
    rw [heval_sum_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [heval_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ξ a * (ξ c * (σ.perturbedForm φ).eval₂ x (X a) (J x (X c))) = _
    rw [hentry a c]; ring
  rw [heval]
  exact (Matrix.posDef_iff_dotProduct_mulVec.1 (hmem i y)).2 hξ_ne

end KahlerCone

/-! ### Part 2: Local Branch Existence and Uniqueness for `contOp` -/

section ContinuityLocalBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication by `c • exp w` (`c ≠ 0`) is a continuous linear equivalence on
`ManifoldC0Alpha A α`. -/
private def mulExpEquiv {A : PrecompactAtlas E M} {α : ℝ≥0} (c : ℝ) (hc : c ≠ 0)
    (w : ManifoldC0Alpha A α) : ManifoldC0Alpha A α ≃L[ℝ] ManifoldC0Alpha A α where
  toLinearMap := (ManifoldC0Alpha.mulCLM (c • ManifoldC0Alpha.exp w)).toLinearMap
  invFun := ManifoldC0Alpha.mulCLM (c⁻¹ • ManifoldC0Alpha.exp (-w))
  left_inv f := ManifoldC0Alpha.ext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe, ManifoldC0Alpha.mulCLM_apply,
      ManifoldC0Alpha.mul_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.exp_apply,
      ManifoldC0Alpha.neg_apply]
    calc c⁻¹ * Real.exp (-w x) * (c * Real.exp (w x) * f x)
        = (c⁻¹ * c) * (Real.exp (-w x) * Real.exp (w x)) * f x := by ring
      _ = 1 * 1 * f x := by rw [inv_mul_cancel₀ hc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = f x := by ring
  right_inv f := ManifoldC0Alpha.ext fun x ↦ by
    simp only [LinearMap.toFun_eq_coe, ContinuousLinearMap.coe_coe, ManifoldC0Alpha.mulCLM_apply,
      ManifoldC0Alpha.mul_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.exp_apply,
      ManifoldC0Alpha.neg_apply]
    calc c * Real.exp (w x) * (c⁻¹ * Real.exp (-w x) * f x)
        = (c * c⁻¹) * (Real.exp (w x) * Real.exp (-w x)) * f x := by ring
      _ = 1 * 1 * f x := by rw [mul_inv_cancel₀ hc, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = f x := by ring
  continuous_toFun := (ManifoldC0Alpha.mulCLM (c • ManifoldC0Alpha.exp w)).continuous
  continuous_invFun := (ManifoldC0Alpha.mulCLM (c⁻¹ • ManifoldC0Alpha.exp (-w))).continuous

private theorem half_kahlerLaplaceCLM_add_smul_toC0Alpha_eq {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (t : ℝ) :
    (2⁻¹ : ℝ) • kahlerLaplaceCLM hσ A hα1 + t • ManifoldC2Alpha.toC0Alpha A α hα1 =
      kahlerLinearOp hσ A α hα1 t := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  ext1 u
  refine ManifoldC0Alpha.ext fun x ↦ ?_
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  change ((2⁻¹ : ℝ) • kahlerLaplaceCLM hσ A hα1 u + t • ManifoldC2Alpha.toC0Alpha A α hα1 u) x =
    ((2⁻¹ : ℝ) • laplaceBeltramiCLM (E := E) A α hα1 u +
      t • ManifoldC2Alpha.toC0Alpha A α hα1 u) x
  rfl

/-- **Banach-space local branch and local uniqueness for `contOp`**: at any smooth Kähler solution
`(t₀, φ₀)` with `0 < t₀ < 1`, there is a strictly differentiable `C^{2,α}` branch `u` solving
`contOp (t, u t) = 0` inside `kahlerCandidateSet` near `t₀`, unique in a `C^{2,α}` ball around
`u t₀`. -/
theorem exists_contOp_local_branch [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : PaperLib.Geometry.Complex.IsKahlerEinstein hσ₁ 1)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ₀ : (σ₁.perturbedForm φ₀).IsKahler E)
    (hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x)) :
    ∃ (δ r : ℝ) (u : ℝ → ManifoldC2Alpha A α) (u' : ManifoldC2Alpha A α),
      0 < δ ∧ 0 < r ∧
      u t₀ = ManifoldC2Alpha.ofSmooth A α hα1.le φ₀ ∧
      HasStrictDerivAt u u' t₀ ∧
      ContinuousOn u (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), u t ∈ kahlerCandidateSet hσ₁ A hα1.le) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), contOp hσ₁ A hα1.le (t, u t) = 0) ∧
      (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ v : ManifoldC2Alpha A α,
        ‖v - u t₀‖ < r → contOp hσ₁ A hα1.le (t, v) = 0 → v = u t) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let u₀ : ManifoldC2Alpha A α := ManifoldC2Alpha.ofSmooth A α hα1.le φ₀
  have hφ₀ : φ₀ ∈ σ₁.kahlerPotentials := (hσ₁.isKahler_perturbedForm_iff φ₀).mp hτ₀
  have hsol : contOp hσ₁ A hα1.le (t₀, u₀) = 0 :=
    (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1.le t₀ hτ₀).2 hMA₀
  let G : ℝ × ManifoldC2Alpha A α → ℝ × ManifoldC0Alpha A α :=
    fun p ↦ (p.1, contOp hσ₁ A hα1.le p)
  have hGp₀ : G (t₀, u₀) = (t₀, 0) := Prod.ext rfl hsol
  have hG_cd : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_contOp hσ₁ A hα1.le)
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (t₀, u₀)) (t₀, u₀) :=
    (hG_cd.contDiffAt (x := (t₀, u₀))).hasStrictFDerivAt_fderiv (by simp)
  let eLin : ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
    kahlerLinearOpEquivOfContinuityEq hσ₁ hn hKE₁ ht₀0 ht₀1 hφ₀ hMA₀ A α hα0 hα1
  let eMul : ManifoldC0Alpha A α ≃L[ℝ] ManifoldC0Alpha A α :=
    mulExpEquiv (2 : ℝ) two_ne_zero ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1.le u₀)
  let Eu : ManifoldC2Alpha A α ≃L[ℝ] ManifoldC0Alpha A α := eLin.trans eMul
  let Lt : ℝ →L[ℝ] ManifoldC0Alpha A α :=
    (ContinuousLinearMap.snd ℝ ℝ (ManifoldC0Alpha A α)).comp
      ((fderiv ℝ G (t₀, u₀)).comp (ContinuousLinearMap.inl ℝ ℝ (ManifoldC2Alpha A α)))
  have hG_fst : (ContinuousLinearMap.fst ℝ ℝ (ManifoldC0Alpha A α)).comp (fderiv ℝ G (t₀, u₀)) =
      ContinuousLinearMap.fst ℝ ℝ (ManifoldC2Alpha A α) :=
    ((ContinuousLinearMap.fst ℝ ℝ (ManifoldC0Alpha A α)).hasFDerivAt.comp (t₀, u₀)
      hG_strict.hasFDerivAt).unique
      (ContinuousLinearMap.fst ℝ ℝ (ManifoldC2Alpha A α)).hasFDerivAt
  have hG_snd : (ContinuousLinearMap.snd ℝ ℝ (ManifoldC0Alpha A α)).comp
      ((fderiv ℝ G (t₀, u₀)).comp (ContinuousLinearMap.inr ℝ ℝ (ManifoldC2Alpha A α))) =
      (Eu : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α) := by
    have hinj : HasFDerivAt (fun v : ManifoldC2Alpha A α ↦ (t₀, v))
        (ContinuousLinearMap.inr ℝ ℝ (ManifoldC2Alpha A α)) u₀ :=
      (hasFDerivAt_const t₀ u₀).prodMk (hasFDerivAt_id u₀)
    have hslice := (ContinuousLinearMap.snd ℝ ℝ (ManifoldC0Alpha A α)).hasFDerivAt.comp u₀
      (hG_strict.hasFDerivAt.comp u₀ hinj)
    have hcont := (hasStrictFDerivAt_contOp_snd hσ₁ A hα1.le t₀ hτ₀ hsol).hasFDerivAt
    have heq := hslice.unique hcont
    rw [heq]
    ext v x
    have hlin := congrArg (fun L : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α ↦ L v)
      (half_kahlerLaplaceCLM_add_smul_toC0Alpha_eq hτ₀ A hα1.le t₀)
    change ((ManifoldC0Alpha.mulCLM ((2 : ℝ) •
      ManifoldC0Alpha.exp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1.le u₀)))
      (((2⁻¹ : ℝ) • kahlerLaplaceCLM hτ₀ A hα1.le +
        t₀ • ManifoldC2Alpha.toC0Alpha A α hα1.le) v)) x = Eu v x
    rw [hlin]
    rfl
  let eDG : (ℝ × ManifoldC2Alpha A α) ≃L[ℝ] (ℝ × ManifoldC0Alpha A α) :=
    { toFun := fun p ↦ (p.1, Lt p.1 + Eu p.2)
      invFun := fun y ↦ (y.1, Eu.symm (y.2 - Lt y.1))
      map_add' := fun _ _ ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply])
      left_inv := fun _ ↦ Prod.ext rfl (by simp)
      right_inv := fun _ ↦ Prod.ext rfl (by simp)
      continuous_toFun := continuous_fst.prodMk
        ((Lt.continuous.comp continuous_fst).add (Eu.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (Eu.symm.continuous.comp (continuous_snd.sub (Lt.continuous.comp continuous_fst))) }
  have heDG_eq : (eDG : (ℝ × ManifoldC2Alpha A α) →L[ℝ] (ℝ × ManifoldC0Alpha A α)) =
      fderiv ℝ G (t₀, u₀) := by
    apply ContinuousLinearMap.ext; rintro ⟨δt, δu⟩
    refine Prod.ext (congrArg (fun L : _ →L[ℝ] ℝ ↦ L (δt, δu)) hG_fst).symm ?_
    have hsplit : (δt, δu) = (δt, 0) + (0, δu) := by ext <;> simp
    change Lt δt + Eu δu = (fderiv ℝ G (t₀, u₀) (δt, δu)).2
    rw [hsplit, map_add, Prod.snd_add]
    exact congrArg (Lt δt + ·) (congrArg (fun L : _ →L[ℝ] ManifoldC0Alpha A α ↦ L δu) hG_snd).symm
  have hG_strict' : HasStrictFDerivAt G (eDG : _ →L[ℝ] _) (t₀, u₀) := by rwa [heDG_eq]
  let H := hG_strict'.toOpenPartialHomeomorph G
  let u : ℝ → ManifoldC2Alpha A α := fun t ↦ (H.symm (t, 0)).2
  let u' : ManifoldC2Alpha A α := (eDG.symm (1, 0)).2
  have hp₀_src : (t₀, u₀) ∈ H.source := hG_strict'.mem_toOpenPartialHomeomorph_source
  have h10_tgt : (t₀, (0 : ManifoldC0Alpha A α)) ∈ H.target := by
    have hmem : H (t₀, u₀) ∈ H.target := H.map_source hp₀_src
    rwa [hG_strict'.toOpenPartialHomeomorph_coe, hGp₀] at hmem
  have hu_t₀ : u t₀ = u₀ := by
    have hleft : H.symm (t₀, 0) = (t₀, u₀) := by
      rw [← hGp₀, ← hG_strict'.toOpenPartialHomeomorph_coe]
      exact H.left_inv hp₀_src
    change (H.symm (t₀, 0)).2 = u₀
    rw [hleft]
  have hu_strict : HasStrictDerivAt u u' t₀ := by
    have hinv := hG_strict'.to_localInverse
    rw [hGp₀] at hinv
    have hline : HasStrictFDerivAt (fun t : ℝ ↦ (t, (0 : ManifoldC0Alpha A α)))
        (ContinuousLinearMap.inl ℝ ℝ (ManifoldC0Alpha A α)) t₀ :=
      (hasStrictFDerivAt_id t₀).prodMk (hasStrictFDerivAt_const (0 : ManifoldC0Alpha A α) t₀)
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ (ManifoldC2Alpha A α)).hasStrictFDerivAt.comp t₀
      (hinv.comp t₀ hline)
    exact hcomp.hasStrictDerivAt
  obtain ⟨r₁, hr₁, hball_src⟩ := Metric.isOpen_iff.1 H.open_source (t₀, u₀) hp₀_src
  obtain ⟨δ₁, hδ₁, hball_tgt⟩ := Metric.isOpen_iff.1 H.open_target (t₀, 0) h10_tgt
  have hu₀_kahler : u t₀ ∈ kahlerCandidateSet hσ₁ A hα1.le := by
    rw [hu_t₀]; exact ofSmooth_mem_kahlerCandidateSet hσ₁ A hα1.le hτ₀
  obtain ⟨δ₂, hδ₂, hball_kah⟩ := Metric.mem_nhds_iff.1
    (hu_strict.hasDerivAt.continuousAt.preimage_mem_nhds
      ((isOpen_kahlerCandidateSet hσ₁ A hα1.le).mem_nhds hu₀_kahler))
  let δ : ℝ := min (min δ₁ δ₂) r₁
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr₁
  have hmem_tgt : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (t, (0 : ManifoldC0Alpha A α)) ∈ H.target :=
    fun t ht ↦ hball_tgt <| by
      rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
      have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
      constructor <;> linarith [ht.1, ht.2]
  have hcont_u : ContinuousOn u (Ioo (t₀ - δ) (t₀ + δ)) :=
    continuous_snd.comp_continuousOn
      (H.continuousOn_invFun.comp (continuous_id.prodMk continuous_const).continuousOn hmem_tgt)
  refine ⟨δ, r₁, u, u', hδ_pos, hr₁, hu_t₀, hu_strict, hcont_u, ?_, ?_, ?_⟩
  · intro t ht
    refine hball_kah ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  · intro t ht
    have hright : G (H.symm (t, 0)) = (t, 0) := by
      rw [← hG_strict'.toOpenPartialHomeomorph_coe]
      exact H.right_inv (hmem_tgt t ht)
    have h0_eq : contOp hσ₁ A hα1.le ((H.symm (t, 0)).1, u t) = 0 := congrArg Prod.snd hright
    rwa [congrArg Prod.fst hright] at h0_eq
  · intro t ht v hv_lt hv_sol
    have htv_src : (t, v) ∈ H.source := hball_src <| by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff, abs_lt]
      have hδr : δ ≤ r₁ := min_le_right _ _
      rw [hu_t₀] at hv_lt
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hv_lt⟩
    have hsymm_src : H.symm (t, 0) ∈ H.source := H.map_target (hmem_tgt t ht)
    have hH_eq : H (t, v) = H (H.symm (t, 0)) := by
      rw [H.right_inv (hmem_tgt t ht), hG_strict'.toOpenPartialHomeomorph_coe]
      exact Prod.ext rfl hv_sol
    exact congrArg Prod.snd (H.injOn htv_src hsymm_src hH_eq)

/-- **Local uniqueness of the zero solution**: near `(t₀, 0)` (`0 < t₀ < 1`), the only small
solution of `contOp (t, v) = 0` in `ManifoldC2Alpha A α` is `v = 0`. -/
theorem exists_local_unique_zero_contOp [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : PaperLib.Geometry.Complex.IsKahlerEinstein hσ₁ 1)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) :
    ∃ (δ r : ℝ), 0 < δ ∧ 0 < r ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ v : ManifoldC2Alpha A α,
        ‖v‖ < r → contOp hσ₁ A hα1.le (t, v) = 0 → v = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := 0
  have hτ₀ : (σ₁.perturbedForm φ₀).IsKahler E := by
    simpa only [φ₀, SmoothTwoForm.perturbedForm_zero] using hσ₁
  have hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm φ₀) hn x = Real.exp (-t₀ * φ₀ x) := by
    intro x
    have h0 : φ₀ x = 0 := rfl
    rw [h0, mul_zero, Real.exp_zero, show σ₁.perturbedForm φ₀ = σ₁ from
      SmoothTwoForm.perturbedForm_zero σ₁]
    have hsmul := volumeForm_eq_volumeRatioFun_smul hσ₁ hn (τ := σ₁) x
    have hne : (σ₁.volumeForm n).1 x ≠ 0 :=
      hσ₁.isNondegenerate.volumeForm_apply_ne_zero
        ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x
    have hsub : (volumeRatioFun σ₁ σ₁ hn x - 1) • (σ₁.volumeForm n).1 x = 0 := by
      rw [sub_smul, one_smul, ← hsmul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hne)
  obtain ⟨δ, r, u, _, hδ, hr, hu₀, _, _, _, _, huniq⟩ :=
    exists_contOp_local_branch hσ₁ hn hKE₁ A hα0 hα1 ht₀0 ht₀1 hτ₀ hMA₀
  have hu₀_zero : u t₀ = 0 := by
    rw [hu₀]
    exact ManifoldC2Alpha.ext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1.le φ₀ x
  have hcont_zero (t : ℝ) : contOp hσ₁ A hα1.le (t, 0) = 0 := by
    change volRatioSqOp hσ₁ A hα1.le 0 -
      ManifoldC0Alpha.exp ((-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1.le 0) = 0
    rw [volRatioSqOp_zero, map_zero, smul_zero]
    refine ManifoldC0Alpha.ext fun x ↦ ?_
    rw [ManifoldC0Alpha.sub_apply, ManifoldC0Alpha.one_apply, ManifoldC0Alpha.exp_apply,
      ManifoldC0Alpha.zero_apply, Real.exp_zero, sub_self]
  refine ⟨δ, r, hδ, hr, fun t ht v hv_lt hv_sol ↦ ?_⟩
  have hut : (0 : ManifoldC2Alpha A α) = u t :=
    huniq t ht 0 (by rw [hu₀_zero, sub_self, norm_zero]; exact hr) (hcont_zero t)
  have hvt : v = u t := huniq t ht v (by rwa [hu₀_zero, sub_zero]) hv_sol
  exact hvt.trans hut.symm

end ContinuityLocalBranch

/-! ### Part 3: Smoothness of `u'` and Nonnegative Derivative of `archimedeanAubinJ` -/

section AubinPathDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private def leviMultilinear (H : E →L[ℝ] E →L[ℝ] ℝ) : (Fin 2 → E) →ₘₗ[ℝ] ℝ where
  toFun v := (4⁻¹ : ℝ) *
    (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
      H (v 0) (Complex.I • v 1) + H (v 1) (Complex.I • v 0))
  map_update_add' := fun v i x y ↦ by
    fin_cases i <;> simp [smul_add, map_add] <;> ring
  map_update_smul' := fun v i c x ↦ by
    have hIc : Complex.I • (c • x) = c • (Complex.I • x) := smul_comm Complex.I c x
    fin_cases i <;> simp [hIc, map_smul, smul_eq_mul] <;> ring

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem norm_leviMultilinear_le (H : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) :
    ‖leviMultilinear H v‖ ≤ ‖H‖ * ∏ k : Fin 2, ‖v k‖ := by
  have hI (w : E) : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hterm (a b : E) : |H a b| ≤ ‖H‖ * ‖a‖ * ‖b‖ := by
    have h1 : ‖H a b‖ ≤ ‖H a‖ * ‖b‖ := (H a).le_opNorm b
    have h2 : ‖H a‖ ≤ ‖H‖ * ‖a‖ := H.le_opNorm a
    simpa only [Real.norm_eq_abs] using h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))
  have h1 := hterm (Complex.I • v 0) (v 1); rw [hI] at h1
  have h2 := hterm (Complex.I • v 1) (v 0); rw [hI] at h2
  have h3 := hterm (v 0) (Complex.I • v 1); rw [hI] at h3
  have h4 := hterm (v 1) (Complex.I • v 0); rw [hI] at h4
  change |(4⁻¹ : ℝ) * (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
    H (v 0) (Complex.I • v 1) + H (v 1) (Complex.I • v 0))| ≤ ‖H‖ * ∏ k : Fin 2, ‖v k‖
  rw [Fin.prod_univ_two, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹)]
  have htri : |H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
      H (v 0) (Complex.I • v 1) + H (v 1) (Complex.I • v 0)| ≤
      |H (Complex.I • v 0) (v 1)| + |H (Complex.I • v 1) (v 0)| +
      |H (v 0) (Complex.I • v 1)| + |H (v 1) (Complex.I • v 0)| := by
    linarith [abs_add_le (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
        H (v 0) (Complex.I • v 1)) (H (v 1) (Complex.I • v 0)),
      abs_sub (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0)) (H (v 0) (Complex.I • v 1)),
      abs_sub (H (Complex.I • v 0) (v 1)) (H (Complex.I • v 1) (v 0))]
  linarith

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private def leviAltForm (H : E →L[ℝ] E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.mk
    ((leviMultilinear H).mkContinuous ‖H‖ (norm_leviMultilinear_le H))
    fun v i j hij hne ↦ by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · have hij' : v 0 = v 1 := hij
        change (4⁻¹ : ℝ) * (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
          H (v 0) (Complex.I • v 1) + H (v 1) (Complex.I • v 0)) = 0
        rw [hij']; ring
      · have hij' : v 1 = v 0 := hij
        change (4⁻¹ : ℝ) * (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0) -
          H (v 0) (Complex.I • v 1) + H (v 1) (Complex.I • v 0)) = 0
        rw [hij']; ring
      · exact (hne rfl).elim

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private def leviAltFormCLM : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := leviAltForm
      map_add' := fun H₁ H₂ ↦ by
        ext v; change (4⁻¹ : ℝ) * _ = (4⁻¹ : ℝ) * _ + (4⁻¹ : ℝ) * _
        simp only [add_apply]; ring
      map_smul' := fun c H ↦ by
        ext v; change (4⁻¹ : ℝ) * _ = c * ((4⁻¹ : ℝ) * _)
        simp only [smul_apply, smul_eq_mul]; ring }
    1 fun H ↦ by
      rw [one_mul]
      exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg H) (norm_leviMultilinear_le H)

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem leviAltFormCLM_apply (H : E →L[ℝ] E →L[ℝ] ℝ) (v : Fin 2 → E) :
    leviAltFormCLM H v = leviMultilinear H v := rfl

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private def compAltCLM (L : E →L[ℝ] E) : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ η.compContinuousLinearMap L
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
    (‖L‖ ^ 2) fun η ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖(η.compContinuousLinearMap L) v‖ ≤ ‖L‖ ^ 2 * ‖η‖ * ∏ k : Fin 2, ‖v k‖
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      calc ‖η (L ∘ v)‖ ≤ ‖η‖ * ∏ k : Fin 2, ‖L (v k)‖ := η.le_opNorm (L ∘ v)
        _ = ‖η‖ * (‖L (v 0)‖ * ‖L (v 1)‖) := by simp only [Fin.prod_univ_two]
        _ ≤ ‖η‖ * ((‖L‖ * ‖v 0‖) * (‖L‖ * ‖v 1‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (L.le_opNorm (v 0)) (L.le_opNorm (v 1)) (norm_nonneg _) (by positivity))
              (norm_nonneg η)
        _ = ‖L‖ ^ 2 * ‖η‖ * ∏ k : Fin 2, ‖v k‖ := by
            simp only [Fin.prod_univ_two]; ring

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem compAltCLM_apply (L : E →L[ℝ] E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → E) :
    compAltCLM L η v = η (L ∘ v) := rfl

/-- Chartwise continuous linear map realizing `(realIDelDelBar E ψ).1 x` from `ofSmooth ψ`. -/
private def chartRealIDelDelBarCLM (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) :
    ManifoldC2Alpha A α →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
  let x : M := (A.chart i).symm y
  let L : E →L[ℝ] E :=
    { toLinearMap := tr.linearMapAt ℝ x
      cont := (tr.continuousLinearMapAt ℝ x).continuous }
  (compAltCLM L).comp
    (leviAltFormCLM.comp
      ((HolderSpace.evalCLM y).comp (ManifoldC2Alpha.chartSecondFDerivCLM A α i)))

omit [FiniteDimensional ℂ E] in
private theorem chartRealIDelDelBarCLM_apply (A : PrecompactAtlas E M) (α : ℝ≥0) (i : Fin A.N)
    (y : ↥(A.innerClosedBall i)) (u : ManifoldC2Alpha A α) (v : Fin 2 → E) :
    chartRealIDelDelBarCLM A α i y u v =
      leviMultilinear (u.chartSecondFDeriv i y)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).continuousLinearMapAt ℝ
          ((A.chart i).symm y) ∘ v) := by
  rw [chartRealIDelDelBarCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ManifoldC2Alpha.chartSecondFDerivCLM_apply,
    HolderSpace.evalCLM_apply, compAltCLM_apply, leviAltFormCLM_apply]
  congr 1

private theorem chartRealIDelDelBarCLM_ofSmooth (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (i : Fin A.N) (y : ↥(A.innerClosedBall i)) (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    chartRealIDelDelBarCLM A α i y (ManifoldC2Alpha.ofSmooth A α hα1 ψ) =
      (realIDelDelBar E ψ).1 ((A.chart i).symm y) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let x : M := (A.chart i).symm y
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
  have hx_src : x ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using
      (A.chart i).map_target (A.innerClosedBall_subset_target i y.2)
  have hx_base : x ∈ tr.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  have hy_eq : extChartAt 𝓘(ℝ, E) (A.pt i) x = y.1 :=
    (A.chart i).right_inv (A.innerClosedBall_subset_target i y.2)
  have hcd2 : ContDiffAt ℝ 2 (ψ ∘ (A.chart i).symm) y.1 :=
    (contMDiffOn_iff_contDiffOn.mp ((ψ.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (A.pt i))).of_le (by simp))).contDiffAt
      ((isOpen_extChartAt_target (A.pt i)).mem_nhds (A.innerClosedBall_subset_target i y.2))
  have hsym := hcd2.isSymmSndFDerivAt (by simp)
  ext v
  let v₀ : E := tr.continuousLinearMapAt ℝ x (v 0)
  let v₁ : E := tr.continuousLinearMapAt ℝ x (v 1)
  have hv0 : v 0 = tr.symm x v₀ := by
    have h1 := (tr.symmL_continuousLinearMapAt (R := ℝ) hx_base (v 0)).symm
    rwa [tr.symmL_apply (R := ℝ) hx_base] at h1
  have hv1 : v 1 = tr.symm x v₁ := by
    have h1 := (tr.symmL_continuousLinearMapAt (R := ℝ) hx_base (v 1)).symm
    rwa [tr.symmL_apply (R := ℝ) hx_base] at h1
  have hv_vec : v = ![tr.symm x v₀, tr.symm x v₁] := by
    ext k; fin_cases k
    · exact hv0
    · exact hv1
  have hJ1 : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
      (tr.symm x (-(Complex.I • v₁))) = tr.symm x v₁ := by
    have h := ofComplexManifold_symm_trivializationAt (A.pt i) hx_src (-(Complex.I • v₁))
    dsimp only at h
    rw [h, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hreal := realIDelDelBar_eval₂_symm_trivializationAt (A.pt i) ψ hx_src v₀ (-(Complex.I • v₁))
  dsimp only at hreal
  rw [hJ1, hy_eq, SmoothBundleForm.eval₂_apply] at hreal
  have hlhs_eval : chartRealIDelDelBarCLM A α i y (ManifoldC2Alpha.ofSmooth A α hα1 ψ) v =
      (4⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 (Complex.I • v₀) v₁ -
         fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 (Complex.I • v₁) v₀ -
         fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 v₀ (Complex.I • v₁) +
         fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 v₁ (Complex.I • v₀)) := by
    rw [chartRealIDelDelBarCLM_apply]
    have h2 := (ManifoldC2Alpha.ofSmooth A α hα1 ψ).chartSecondFDeriv_apply i y
    have hfun : ((ManifoldC2Alpha.ofSmooth A α hα1 ψ : M → ℝ) ∘ (A.chart i).symm) =
        (ψ ∘ (A.chart i).symm) :=
      funext fun w ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 ψ _
    rw [h2, hfun]
    rfl
  have hrhs_eval : ((realIDelDelBar E ψ).1 ((A.chart i).symm y)) v =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 v₀ (-(Complex.I • v₁)) +
         fderiv ℝ (fderiv ℝ (ψ ∘ (A.chart i).symm)) y.1 (Complex.I • v₀)
           (Complex.I • -(Complex.I • v₁))) := by
    change (realIDelDelBar E ψ).1 x v = _
    rw [hv_vec]
    exact hreal
  rw [hlhs_eval]
  refine Eq.trans ?_ hrhs_eval.symm
  have hII : Complex.I • (-(Complex.I • v₁)) = v₁ := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [hII, map_neg, hsym.eq (Complex.I • v₁) v₀, hsym.eq v₁ (Complex.I • v₀)]
  ring

/-- Uniform bound comparing the chart trivialization coordinate norm to the Kähler tangent norm
on `KahlerSpace hσ₁`. -/
private theorem exists_triv_norm_le_kahlerNorm {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : KahlerSpace hσ₁) (v : TangentSpace 𝓘(ℝ, E) x),
      let i := A.chartIndex x.ofWithMetric
      let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
      ‖tr.continuousLinearMapAt ℝ x.ofWithMetric
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v)‖ ≤ C * ‖v‖ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let B_basis : ℝ := ∑ a : Fin d, ‖b a‖
  have hchart (i : Fin A.N) : ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ (x : KahlerSpace hσ₁), A.chartIndex x.ofWithMetric = i →
      ∀ (v : TangentSpace 𝓘(ℝ, E) x),
        ‖(trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)).continuousLinearMapAt ℝ
          x.ofWithMetric (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v)‖ ≤ Ci * ‖v‖ := by
    let K := ↥(A.innerClosedBall i)
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let _ := kahlerRiemannianBundle hσ₁
    have hcont (a c : Fin d) :
        Continuous (fun y : K ↦ chartKahlerGramHolder hσ₁ A hα1 i a c y) :=
      (chartKahlerGramHolder hσ₁ A hα1 i a c).continuous
    have hpd (y : K) : (Matrix.of fun a c ↦ chartKahlerGramHolder hσ₁ A hα1 i a c y).PosDef := by
      have hM : (Matrix.of fun a c ↦ chartKahlerGramHolder hσ₁ A hα1 i a c y) =
          Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) := by
        ext a c; exact chartKahlerGramHolder_apply hσ₁ A hα1 i a c y
      rw [hM]
      exact Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        (map_target_mem_baseSet (A.pt i) (A.innerClosedBall_subset_target i y.2))
    obtain ⟨c₀, hc₀_pos, hlb⟩ :=
      exists_pos_lower_bound_of_posDef_compact
        (fun y : K ↦ Matrix.of fun a c ↦ chartKahlerGramHolder hσ₁ A hα1 i a c y) hcont hpd
    refine ⟨B_basis / Real.sqrt c₀, by positivity, fun x hix v ↦ ?_⟩
    let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
    let w : TangentSpace 𝓘(ℝ, E) x.ofWithMetric :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v
    have hx_mem : x.ofWithMetric ∈ (A.chart i).source :=
      hix ▸ A.mem_source_chartIndex x.ofWithMetric
    have hy_mem : A.chart i x.ofWithMetric ∈ A.innerClosedBall i :=
      hix ▸ A.mem_innerClosedBall_chartIndex x.ofWithMetric
    let y : K := ⟨A.chart i x.ofWithMetric, hy_mem⟩
    have hy_symm : (A.chart i).symm y = x.ofWithMetric := (A.chart i).left_inv hx_mem
    have hx_base : x.ofWithMetric ∈ tr.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using hx_mem
    let ξ : Fin d → ℝ := fun a ↦ b.repr (tr.continuousLinearMapAt ℝ x.ofWithMetric w) a
    have htr_eq : tr.continuousLinearMapAt ℝ x.ofWithMetric w = ∑ a : Fin d, ξ a • b a :=
      (b.sum_repr _).symm
    have hw_eq : w = ∑ a : Fin d, ξ a •
        Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x.ofWithMetric := by
      calc w = tr.symmL ℝ x.ofWithMetric (tr.continuousLinearMapAt ℝ x.ofWithMetric w) :=
            (tr.symmL_continuousLinearMapAt hx_base w).symm
        _ = tr.symmL ℝ x.ofWithMetric (∑ a : Fin d, ξ a • b a) :=
            congrArg (tr.symmL ℝ x.ofWithMetric) htr_eq
        _ = ∑ a : Fin d, ξ a • tr.symmL ℝ x.ofWithMetric (b a) := by
            rw [map_sum]; simp_rw [map_smul]
        _ = _ := Finset.sum_congr rfl fun a _ ↦ by rw [Riemannian.Tensor.chartLocalFrame_eq_symmL]
    have hnorm_sq : ‖v‖ ^ 2 = ∑ a : Fin d, ∑ c : Fin d,
        ξ a * chartKahlerGramHolder hσ₁ A hα1 i a c y * ξ c := by
      have h1 : ‖v‖ ^ 2 = (hσ₁.toContMDiffRiemannianMetric.inner x.ofWithMetric) w w := by
        rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
      rw [h1, hw_eq]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [chartKahlerGramHolder_apply, hy_symm, Riemannian.Tensor.chartGramMatrix_apply]
      change ξ c * (ξ a * inner ℝ
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x.ofWithMetric)
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) c x.ofWithMetric)) =
        ξ a * inner ℝ
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) a x.ofWithMetric)
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) c x.ofWithMetric) * ξ c
      ring
    have hξ_sq : c₀ * (∑ a : Fin d, (ξ a) ^ 2) ≤ ‖v‖ ^ 2 := by
      rw [hnorm_sq]; exact hlb y ξ
    have hξ_le (a : Fin d) : |ξ a| ≤ ‖v‖ / Real.sqrt c₀ := by
      have hsq : (ξ a) ^ 2 ≤ ‖v‖ ^ 2 / c₀ := by
        rw [le_div_iff₀ hc₀_pos]
        calc (ξ a) ^ 2 * c₀ = c₀ * (ξ a) ^ 2 := mul_comm _ _
          _ ≤ c₀ * (∑ k : Fin d, (ξ k) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun k ↦ (ξ k) ^ 2) (fun k _ ↦ sq_nonneg _)
                  (Finset.mem_univ a)) hc₀_pos.le
          _ ≤ ‖v‖ ^ 2 := hξ_sq
      have hsq' : |ξ a| ^ 2 ≤ (‖v‖ / Real.sqrt c₀) ^ 2 := by
        rwa [sq_abs, div_pow, Real.sq_sqrt hc₀_pos.le]
      nlinarith [abs_nonneg (ξ a), div_nonneg (norm_nonneg v) (Real.sqrt_nonneg c₀)]
    calc ‖tr.continuousLinearMapAt ℝ x.ofWithMetric w‖
        = ‖∑ a : Fin d, ξ a • b a‖ := congrArg (‖·‖) htr_eq
      _ ≤ ∑ a : Fin d, ‖ξ a • b a‖ := norm_sum_le _ _
      _ = ∑ a : Fin d, |ξ a| * ‖b a‖ :=
          Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin d, (‖v‖ / Real.sqrt c₀) * ‖b a‖ :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hξ_le a) (norm_nonneg _)
      _ = (B_basis / Real.sqrt c₀) * ‖v‖ := by
          rw [← Finset.mul_sum]; dsimp only [B_basis]; ring
  choose Ci hCi_nn hCi using hchart
  let C : ℝ := ∑ i : Fin A.N, Ci i
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ hCi_nn i, fun x v ↦ ?_⟩
  exact (hCi (A.chartIndex x.ofWithMetric) x rfl v).trans <|
    mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ hCi_nn i) (Finset.mem_univ _)) (norm_nonneg v)

/-- **Nonnegative derivative of `archimedeanAubinJ` along a `C^{2,α}` continuity-path curve**:
if `u` is differentiable at `t₀ ≤ 1` in `ManifoldC2Alpha A α` and agrees near `t₀` with smooth
solutions `φ t` of the continuity equation `(σ_{φ t})^n = exp(-t φ t) σ₁^n`, then
`t ↦ σ₁.archimedeanAubinJ hn 0 (φ t)` has a nonnegative derivative at `t₀`. -/
theorem hasDerivAt_archimedeanAubinJ_of_c2Alpha_curve
    [CompactSpace M] [T2Space M]
    {σ₁ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₁ : σ₁.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hKE₁ : PaperLib.Geometry.Complex.IsKahlerEinstein hσ₁ 1)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {t₀ : ℝ} (ht₀1 : t₀ ≤ 1)
    {u : ℝ → ManifoldC2Alpha A α} {u' : ManifoldC2Alpha A α}
    (hu_deriv : HasDerivAt u u' t₀)
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ_eq : ∀ᶠ t in 𝓝 t₀, ManifoldC2Alpha.ofSmooth A α hα1 (φ t) = u t)
    (hτ₀ : (σ₁.perturbedForm (φ t₀)).IsKahler E)
    (hMA : ∀ᶠ t in 𝓝 t₀, ∀ x,
      volumeRatioFun σ₁ (σ₁.perturbedForm (φ t)) hn x = Real.exp (-t * φ t x)) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun t ↦ σ₁.archimedeanAubinJ hn 0 (φ t)) d t₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hφ₀_eq : ManifoldC2Alpha.ofSmooth A α hα1 (φ t₀) = u t₀ := hφ_eq.self_of_nhds
  have hφ₀_pot : φ t₀ ∈ σ₁.kahlerPotentials := (hσ₁.isKahler_perturbedForm_iff (φ t₀)).mp hτ₀
  have hMA₀ : ∀ x, volumeRatioFun σ₁ (σ₁.perturbedForm (φ t₀)) hn x =
      Real.exp (-t₀ * φ t₀ x) := hMA.self_of_nhds
  have hsol₀ : contOp hσ₁ A hα1 (t₀, ManifoldC2Alpha.ofSmooth A α hα1 (φ t₀)) = 0 :=
    (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1 t₀ hτ₀).2 hMA₀
  have hu_kah_ev : ∀ᶠ t in 𝓝 t₀, u t ∈ kahlerCandidateSet hσ₁ A hα1 :=
    hu_deriv.continuousAt.preimage_mem_nhds
      ((isOpen_kahlerCandidateSet hσ₁ A hα1).mem_nhds
        (hφ₀_eq ▸ ofSmooth_mem_kahlerCandidateSet hσ₁ A hα1 hτ₀))
  have hcont_ev : ∀ᶠ t in 𝓝 t₀, contOp hσ₁ A hα1 (t, u t) = 0 := by
    filter_upwards [hφ_eq, hu_kah_ev, hMA] with t ht_eq ht_kah ht_MA
    have hτt : (σ₁.perturbedForm (φ t)).IsKahler E :=
      isKahler_perturbedForm_of_mem_kahlerCandidateSet hσ₁ A hα1 (ht_eq.symm ▸ ht_kah)
    rw [← ht_eq]
    exact (contOp_ofSmooth_eq_zero_iff hσ₁ hn A hα1 t hτt).2 ht_MA
  -- Step 1: Differentiate `t ↦ contOp (t, u t) = 0` at `t₀` to prove `u'` is smooth.
  have hu'_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u' : M → ℝ) := by
    let u₀ := u t₀
    let e₀ := ManifoldC0Alpha.exp ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)
    have hF_fd : HasFDerivAt (contOp hσ₁ A hα1) (fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀)) (t₀, u₀) :=
      (((contDiff_contOp hσ₁ A hα1).contDiffAt (x := (t₀, u₀))).differentiableAt
        (by simp)).hasFDerivAt
    have hcurve : HasDerivAt (fun t : ℝ ↦ (t, u t)) (1, u') t₀ := (hasDerivAt_id t₀).prodMk hu_deriv
    have hcomp_deriv : HasDerivAt (fun t : ℝ ↦ contOp hσ₁ A hα1 (t, u t))
        (fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀) (1, u')) t₀ := by
      simpa only [Function.comp_def] using hF_fd.comp_hasDerivAt t₀ hcurve
    have hzero_deriv : HasDerivAt (fun t : ℝ ↦ contOp hσ₁ A hα1 (t, u t)) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ManifoldC0Alpha A α)).congr_of_eventuallyEq hcont_ev
    have hD_zero : fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀) (1, u') = 0 :=
      hcomp_deriv.unique hzero_deriv
    have hDt : fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀) (1, 0) =
        ((2 : ℝ) • e₀) * ManifoldC2Alpha.toC0Alpha A α hα1 u₀ := by
      have hconst_curve : HasDerivAt (fun t : ℝ ↦ (t, u₀)) (1, (0 : ManifoldC2Alpha A α)) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ u₀)
      have h1 : HasDerivAt (fun t : ℝ ↦ contOp hσ₁ A hα1 (t, u₀))
          (fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀) (1, 0)) t₀ := by
        simpa only [Function.comp_def] using hF_fd.comp_hasDerivAt t₀ hconst_curve
      have h2 : HasDerivAt (fun t : ℝ ↦ contOp hσ₁ A hα1 (t, u₀))
          (((2 : ℝ) • e₀) * ManifoldC2Alpha.toC0Alpha A α hα1 u₀) t₀ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)
            ((-2 : ℝ) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀) t₀ := by
          have hd : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2 : ℝ) t₀ := by
            simpa only [mul_one] using (hasDerivAt_id' t₀).const_mul (-2 : ℝ)
          exact hd.smul_const (ManifoldC2Alpha.toC0Alpha A α hα1 u₀)
        have hexp : HasDerivAt
            (fun t : ℝ ↦ ManifoldC0Alpha.exp ((-2 * t) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀))
            (e₀ * ((-2 : ℝ) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)) t₀ := by
          simpa only [Function.comp_def, ManifoldC0Alpha.mulCLM_apply] using
            (ManifoldC0Alpha.hasStrictFDerivAt_exp
              ((-2 * t₀) • ManifoldC2Alpha.toC0Alpha A α hα1 u₀)).hasFDerivAt.comp_hasDerivAt
              t₀ hlin
        have hsub := (hasDerivAt_const t₀ (volRatioSqOp hσ₁ A hα1 u₀)).sub hexp
        refine hsub.congr_deriv ?_
        refine ManifoldC0Alpha.ext fun x ↦ ?_
        simp only [zero_sub, ManifoldC0Alpha.neg_apply, ManifoldC0Alpha.mul_apply,
          ManifoldC0Alpha.smul_apply]
        ring
      exact h1.unique h2
    have hDu : fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀) (0, u') =
        ((2 : ℝ) • e₀) * ((2⁻¹ : ℝ) • kahlerLaplaceCLM hτ₀ A hα1 u' +
          t₀ • ManifoldC2Alpha.toC0Alpha A α hα1 u') := by
      have h1 : HasFDerivAt (fun v : ManifoldC2Alpha A α ↦ contOp hσ₁ A hα1 (t₀, v))
          ((fderiv ℝ (contOp hσ₁ A hα1) (t₀, u₀)).comp
            (ContinuousLinearMap.inr ℝ ℝ (ManifoldC2Alpha A α))) u₀ :=
        hF_fd.comp u₀ ((hasFDerivAt_const t₀ u₀).prodMk (hasFDerivAt_id u₀))
      have h2 := (hasStrictFDerivAt_contOp_snd hσ₁ A hα1 t₀ hτ₀ hsol₀).hasFDerivAt
      rw [hφ₀_eq] at h2
      exact congrArg (fun L : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α ↦ L u') (h1.unique h2)
    have hsum_zero : ((2 : ℝ) • e₀) * ((2⁻¹ : ℝ) • kahlerLaplaceCLM hτ₀ A hα1 u' +
        t₀ • ManifoldC2Alpha.toC0Alpha A α hα1 u' + ManifoldC2Alpha.toC0Alpha A α hα1 u₀) = 0 := by
      have hsplit : (1, u') = ((1 : ℝ), (0 : ManifoldC2Alpha A α)) + (0, u') := by ext <;> simp
      rw [hsplit, map_add, hDt, hDu] at hD_zero
      refine ManifoldC0Alpha.ext fun x ↦ ?_
      have hx := congrArg (fun f : ManifoldC0Alpha A α ↦ f x) hD_zero
      simp only [ManifoldC0Alpha.add_apply, ManifoldC0Alpha.mul_apply,
        ManifoldC0Alpha.zero_apply] at hx ⊢
      linarith
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    let _ := kahlerRiemannianBundle hτ₀
    let _ := kahlerContMDiffRiemannianBundle hτ₀
    have hpde : ∀ x : M, -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u' : M → ℝ) x +
        (-2 * t₀) * u' x = ((2 : ℝ) • φ t₀) x := fun x ↦ by
      have hx : (((2 : ℝ) • e₀) * ((2⁻¹ : ℝ) • laplaceBeltramiCLM A α hα1 u' +
          t₀ • ManifoldC2Alpha.toC0Alpha A α hα1 u' + ManifoldC2Alpha.toC0Alpha A α hα1 u₀)) x =
          0 := congrArg (fun f : ManifoldC0Alpha A α ↦ f x) hsum_zero
      dsimp only [e₀] at hx
      simp only [ManifoldC0Alpha.mul_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.add_apply,
        ManifoldC0Alpha.exp_apply, ManifoldC2Alpha.toC0Alpha_apply, laplaceBeltramiCLM_apply] at hx
      have hpos : 0 < 2 * Real.exp (-2 * t₀ * u₀ x) := by positivity
      have hfac0 : (2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u' : M → ℝ) x +
          t₀ * u' x + u₀ x = 0 := (mul_eq_zero.1 hx).resolve_left hpos.ne'
      have hu₀_val : u₀ x = φ t₀ x := by
        change (u t₀) x = φ t₀ x
        rw [← hφ₀_eq]
        exact ManifoldC2Alpha.ofSmooth_apply A α hα1 (φ t₀) x
      rw [hu₀_val] at hfac0
      change _ = 2 * φ t₀ x
      linarith
    exact PaperLib.Geometry.Riemannian.contMDiff_of_c2_laplace_add_eq_smooth
      (-2 * t₀) ((2 : ℝ) • φ t₀) u'.contMDiff_two hpde
  let φ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨(u' : M → ℝ), hu'_smooth⟩
  have hφ'_apply (x : M) : φ' x = u' x := rfl
  -- Step 2: Verify the path hypotheses of `hasDerivAt_archimedeanAubinJ_continuity_path_nonneg`.
  have hφ_deriv (x : M) : HasDerivAt (fun t ↦ φ t x) (φ' x) t₀ := by
    let ev : ManifoldC2Alpha A α →L[ℝ] ℝ :=
      (ManifoldC0Alpha.evalCLM x).comp (ManifoldC2Alpha.toC0Alpha A α hα1)
    have h1 : HasDerivAt (fun t ↦ u t x) (u' x) t₀ := by
      simpa only [Function.comp_def, ev, ContinuousLinearMap.comp_apply,
        ManifoldC0Alpha.evalCLM_apply, ManifoldC2Alpha.toC0Alpha_apply] using
        ev.hasFDerivAt.comp_hasDerivAt t₀ hu_deriv
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hφ_eq] with t ht
    change φ t x = (u t) x
    rw [← ht]
    exact (ManifoldC2Alpha.ofSmooth_apply A α hα1 (φ t) x).symm
  have hform_deriv (x : M) : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun t ↦ (σ₁.perturbedForm (φ t)).1 x) ((realIDelDelBar E φ').1 x) t₀ := by
    let i := A.chartIndex x
    let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
    have hx : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
    let L := chartRealIDelDelBarCLM A α i y
    let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ₁.1 x
    have h1 : HasDerivAt (fun t ↦ σx + L (u t)) (L u') t₀ :=
      ((L.hasFDerivAt.comp_hasDerivAt t₀ hu_deriv).const_add σx)
    have hLφ' : L u' = (realIDelDelBar E φ').1 x := by
      have hu'_eq : ManifoldC2Alpha.ofSmooth A α hα1 φ' = u' :=
        ManifoldC2Alpha.ext fun z ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 φ' z
      rw [← hu'_eq, chartRealIDelDelBarCLM_ofSmooth A hα1 i y φ', hx]
    rw [hLφ'] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hφ_eq] with t ht
    rw [SmoothTwoForm.perturbedForm_def, ← ht, chartRealIDelDelBarCLM_ofSmooth A hα1 i y (φ t), hx]
    rfl
  obtain ⟨Cu, hCu_ev⟩ := hu_deriv.isBigO_sub.bound
  have hu_lip_ev : ∀ᶠ t in 𝓝 t₀,
      ManifoldC2Alpha.ofSmooth A α hα1 (φ t) = u t ∧ ‖u t - u t₀‖ ≤ Cu * |t - t₀| := by
    filter_upwards [hφ_eq, hCu_ev] with t ht_eq ht_bd
    exact ⟨ht_eq, by simpa only [Real.norm_eq_abs] using ht_bd⟩
  obtain ⟨δ, hδ, hball_lip⟩ := Metric.mem_nhds_iff.1 hu_lip_ev
  have hφ_lip : ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ Metric.ball t₀ δ, ∀ x,
      |φ t x - φ t₀ x| ≤ C * |t - t₀| :=
    ⟨δ, hδ, Cu, fun t ht x ↦ by
      have h := hball_lip ht
      have hdiff : φ t x - φ t₀ x = (u t - u t₀) x := by
        rw [ManifoldC2Alpha.sub_apply, ← h.1, ← hφ₀_eq,
          ManifoldC2Alpha.ofSmooth_apply, ManifoldC2Alpha.ofSmooth_apply]
      rw [hdiff]
      exact (ManifoldC2Alpha.abs_apply_le_norm (u t - u t₀) x).trans h.2⟩
  obtain ⟨Ctr, hCtr_nn, hCtr⟩ := exists_triv_norm_le_kahlerNorm hσ₁ A hα1
  have hform_lip : ∃ δ > 0, ∃ C : ℝ, ∀ t ∈ Metric.ball t₀ δ,
      ∀ (x : KahlerSpace hσ₁) (v₁ v₂ : TangentSpace 𝓘(ℝ, E) x),
        |((σ₁.perturbedForm (φ t)).1 x.ofWithMetric -
            (σ₁.perturbedForm (φ t₀)).1 x.ofWithMetric)
          ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v₁,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v₂]| ≤
          C * |t - t₀| * ‖v₁‖ * ‖v₂‖ := by
    refine ⟨δ, hδ, max Cu 0 * Ctr ^ 2, fun t ht x v₁ v₂ ↦ ?_⟩
    have h := hball_lip ht
    let i := A.chartIndex x.ofWithMetric
    let y : ↥(A.innerClosedBall i) :=
      ⟨A.chart i x.ofWithMetric, A.mem_innerClosedBall_chartIndex x.ofWithMetric⟩
    have hx : (A.chart i).symm y = x.ofWithMetric :=
      (A.chart i).left_inv (A.mem_source_chartIndex x.ofWithMetric)
    let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
    let w₁ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v₁
    let w₂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v₂
    have hsub_eq : (σ₁.perturbedForm (φ t)).1 x.ofWithMetric -
        (σ₁.perturbedForm (φ t₀)).1 x.ofWithMetric =
        chartRealIDelDelBarCLM A α i y (u t - u t₀) := by
      rw [map_sub, ← h.1, ← hφ₀_eq, chartRealIDelDelBarCLM_ofSmooth A hα1 i y (φ t),
        chartRealIDelDelBarCLM_ofSmooth A hα1 i y (φ t₀), hx,
        SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def]
      ext w
      change (σ₁.1 x.ofWithMetric w + (realIDelDelBar E (φ t)).1 x.ofWithMetric w) -
        (σ₁.1 x.ofWithMetric w + (realIDelDelBar E (φ t₀)).1 x.ofWithMetric w) =
        (realIDelDelBar E (φ t)).1 x.ofWithMetric w - (realIDelDelBar E (φ t₀)).1 x.ofWithMetric w
      ring
    rw [hsub_eq]
    have hH_le : ‖(u t - u t₀).chartSecondFDeriv i y‖ ≤ ‖u t - u t₀‖ :=
      (holderSpace_norm_apply_le ((u t - u t₀).chartSecondFDeriv i) y).trans
        (ManifoldC2Alpha.norm_chartSecondFDeriv_le (u t - u t₀) i)
    have hbd := norm_leviMultilinear_le ((u t - u t₀).chartSecondFDeriv i y)
      (tr.continuousLinearMapAt ℝ x.ofWithMetric ∘ ![w₁, w₂])
    rw [Fin.prod_univ_two, Real.norm_eq_abs] at hbd
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hbd
    have hbd' : |chartRealIDelDelBarCLM A α i y (u t - u t₀) ![w₁, w₂]| ≤
        ‖u t - u t₀‖ * (Ctr * ‖v₁‖) * (Ctr * ‖v₂‖) := by
      have h1 : |chartRealIDelDelBarCLM A α i y (u t - u t₀) ![w₁, w₂]| ≤
          ‖(u t - u t₀).chartSecondFDeriv i y‖ *
            (‖tr.continuousLinearMapAt ℝ x.ofWithMetric w₁‖ *
             ‖tr.continuousLinearMapAt ℝ x.ofWithMetric w₂‖) := by
        rw [chartRealIDelDelBarCLM_apply, hx]
        exact hbd
      have h2 := mul_le_mul (hCtr x v₁) (hCtr x v₂) (norm_nonneg _) (by positivity)
      calc |chartRealIDelDelBarCLM A α i y (u t - u t₀) ![w₁, w₂]|
          ≤ ‖(u t - u t₀).chartSecondFDeriv i y‖ * ((Ctr * ‖v₁‖) * (Ctr * ‖v₂‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ ≤ ‖u t - u t₀‖ * ((Ctr * ‖v₁‖) * (Ctr * ‖v₂‖)) :=
            mul_le_mul_of_nonneg_right hH_le (by positivity)
        _ = ‖u t - u t₀‖ * (Ctr * ‖v₁‖) * (Ctr * ‖v₂‖) := by ring
    have hu_le : ‖u t - u t₀‖ ≤ max Cu 0 * |t - t₀| :=
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (abs_nonneg _))
    calc |chartRealIDelDelBarCLM A α i y (u t - u t₀) ![w₁, w₂]|
        ≤ ‖u t - u t₀‖ * (Ctr * ‖v₁‖) * (Ctr * ‖v₂‖) := hbd'
      _ ≤ (max Cu 0 * |t - t₀|) * (Ctr * ‖v₁‖) * (Ctr * ‖v₂‖) := by gcongr
      _ = max Cu 0 * Ctr ^ 2 * |t - t₀| * ‖v₁‖ * ‖v₂‖ := by ring
  exact hasDerivAt_archimedeanAubinJ_continuity_path_nonneg hσ₁ hn hKE₁ ht₀1 hφ₀_pot
    hMA hφ_deriv hform_deriv hφ_lip hform_lip

end AubinPathDerivative

end BandoMabuchi
end TauCeti

end
