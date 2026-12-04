/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.PDE.Homogenization.LipschitzDiscreteCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Energy Bounds and Weak Flux Divergence for Elliptic Difference Operators

Dimension-general ($d \ge 1$) scale-uniform discrete $W^{1,2}_0(Q_\varepsilon)$ and macroscopic
flux $L^2$ energy bounds on bounded Lipschitz domains, discrete-to-continuum sampling and Taylor
expansion lemmas for smooth compactly supported test functions, and passage to the continuum weak
divergence equation for weak $L^2(Q)$ flux limits of discrete Dirichlet solutions.

## Main results

* `PaperLib.EllipticHomogenization.eLpNorm_meshExtend_le_finset`: $L^2(\mathbb{R}^d)$ bound for
  piecewise-constant mesh extensions supported on a finite lattice set.
* `PaperLib.EllipticHomogenization.memLp_meshExtend_bdd`: $L^2(Q)$ integrability of mesh
  extensions on bounded measurable sets.
* `PaperLib.EllipticHomogenization.eLpNorm_discreteFluxVec_le`: $L^2(\mathbb{R}^d)$ bound on the
  macroscopic discrete flux vector in terms of the discrete $W^{1,2}_0(Q_\varepsilon)$ energy.
* `PaperLib.EllipticHomogenization.discreteL2NormSq_le_of_eLpNorm`: discrete $L^2(Q_\varepsilon)$
  bound from a continuum $L^2(Q)$ bound on a bounded Lipschitz domain.
* `PaperLib.EllipticHomogenization.discrete_energy_apriori_bound_of_isBoundedLipschitzDomain`:
  scale-uniform discrete $W^{1,2}_0(Q_\varepsilon)$ and macroscopic flux $L^2(\mathbb{R}^d)$ a
  priori bounds.
* `PaperLib.EllipticHomogenization.tendsto_discrete_sum_of_weak`: convergence of discrete sums
  paired with sampled compactly supported continuous functions from weak $L^2(Q)$ convergence.
* `PaperLib.EllipticHomogenization.tendsto_discrete_forcing`: convergence of discrete forcing
  sums against smooth compactly supported test functions.
* `PaperLib.EllipticHomogenization.latticeDiffOp_test_taylor`: uniform gradient bound and
  first-order Taylor approximation for `latticeDiffOp` on test functions.
* `PaperLib.EllipticHomogenization.tendsto_zero_of_err_H10`: vanishing of discrete flux error
  sums under uniform $W^{1,2}_0$ bounds.
* `PaperLib.EllipticHomogenization.limit_flux_weak_div_eq`: weak-divergence equation for weak
  $L^2(Q)$ flux limits of discrete Dirichlet solutions.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
* L. Tartar, *The General Theory of Homogenization*, Springer, 2009.

All results are proved under standard Lean axioms.
-/

public section

open EllipticHomogenization

namespace PaperLib.EllipticHomogenization

noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

section Helpers

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

private lemma discreteFluxVec_zero_compl {Q : Set ℝᵈ} {Λ : Finset ℤᵈ} (hΛ : IsSymmetricStencil Λ)
    {ε : ℝ} (A : ℤᵈ → Matrix Λ Λ ℝ) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {k : ℤᵈ}
    (hk : k ∉ discreteClosure Q Λ ε) (r : Fin d) : discreteFluxVec ε Λ A u k r = 0 := by
  have hkg : k ∉ discreteGrid Q ε := fun h ↦ hk (Or.inl h)
  rw [discreteFluxVec_apply]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : latticeDiffOp ε j.1 u k = 0 := by
    simp [latticeDiffOp_def, hu k hkg, hu (k + j.1) fun h ↦
      hk (Or.inr ⟨⟨k + j.1, h, -j.1, hΛ j.1 j.2, by simp⟩, hkg⟩)]
  rw [hz, mul_zero]

private lemma measurableSet_gridCell' (ε : ℝ) (k : ℤᵈ) : MeasurableSet (gridCell ε k) := by
  have h : gridCell ε k = ⋂ r : Fin d, (fun x : ℝᵈ ↦ x r) ⁻¹'
      Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) := by ext x; simp [mem_gridCell]
  exact h ▸ MeasurableSet.iInter fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico

end Helpers

/-- $L^2(\mathbb{R}^d)$ bound for a piecewise-constant mesh extension supported on a finite
lattice set `S`. -/
theorem eLpNorm_meshExtend_le_finset {d : ℕ} {ε : ℝ} (hε : 0 < ε) (S : Finset (Fin d → ℤ))
    {w : (Fin d → ℤ) → ℝ}
    (hw : ∀ k ∉ S, w k = 0) {B : ℝ} (hB : 0 ≤ B) (hsum : ε ^ d * ∑ k ∈ S, (w k) ^ 2 ≤ B ^ 2) :
    eLpNorm (meshExtend ε w) 2 volume ≤ ENNReal.ofReal B := by
  classical
  have hmem : MemLp (meshExtend ε w) 2 volume := by
    refine (memLp_two_iff_integrable_sq (measurable_meshExtend ε w).aestronglyMeasurable).mpr ?_
    rw [show (fun x ↦ (meshExtend ε w x) ^ 2) =
        fun x ↦ ∑ k ∈ S, (gridCell ε k).indicator (fun _ ↦ (w k) ^ 2) x by
      ext x; by_cases hm : meshIndex ε x ∈ S
      · rw [Finset.sum_eq_single (meshIndex ε x)
          (fun k _ hkm ↦ indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
            hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm)
          (fun hn ↦ absurd hm hn),
          indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl), meshExtend_def]
      · rw [meshExtend_def, hw _ hm, zero_pow two_ne_zero, Finset.sum_eq_zero]
        exact fun k hk ↦ indicator_of_notMem (f := fun _ ↦ (w k) ^ 2) fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk) ▸ hk)]
    exact integrable_finsetSum S fun k _ ↦ (integrable_indicator_iff (measurableSet_gridCell' ε k)
      ).mpr (integrableOn_const (hs := by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top))
  have hsq : (eLpNorm (meshExtend ε w) 2 volume).toReal ^ 2 = ε ^ d * ∑ k ∈ S, (w k) ^ 2 := by
    rw [← Lp.norm_toLp (meshExtend ε w) hmem, ← Lp.integral_norm_sq_eq_norm_sq,
      show ∫ x, ‖hmem.toLp (meshExtend ε w) x‖ ^ 2 = ∫ x, (meshExtend ε w x) ^ 2 from
        integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])]
    simpa only [sq] using integral_meshExtend_mul hε (v := w) hw
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hB))

/-- Any piecewise-constant mesh extension belongs to $L^2(Q)$ on a bounded measurable set `Q`. -/
theorem memLp_meshExtend_bdd {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : Bornology.IsBounded Q)
    (hQm : MeasurableSet Q) {ε : ℝ} (hε : 0 < ε) (u : (Fin d → ℤ) → ℝ) :
    MemLp (meshExtend ε u) 2 (volume.restrict Q) := by
  obtain ⟨R, hR⟩ := hQb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : ℤ := ⌈(max R 0 + ε) / ε⌉
  have hfin := Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-B) B
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQb.measure_lt_top]⟩
  refine MemLp.of_bound (measurable_meshExtend ε u).aestronglyMeasurable
    (∑ k ∈ hfin.toFinset, |u k|) (ae_restrict_of_forall_mem hQm fun x hx ↦ ?_)
  have hm : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
    have hxr : |x r| ≤ max R 0 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x r).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
    have hBg : (max R 0 + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
    have hup : (meshIndex ε x r : ℝ) ≤ (B : ℝ) := (Int.floor_le _).trans <| le_trans (by
      rw [show x r / ε + 1 / 2 = (x r + ε / 2) / ε by field_simp [hε.ne']]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).2]) hε.le) hBg
    have hlo : -(B : ℝ) ≤ (meshIndex ε x r : ℝ) := le_trans (by
      calc -(B : ℝ) ≤ -(max R 0 + ε) / ε := (neg_le_neg hBg).trans_eq (neg_div _ _).symm
        _ ≤ (x r - ε / 2) / ε := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).1]) hε.le
        _ = x r / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  rw [Real.norm_eq_abs, meshExtend_def]; exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) hm

/-- Scale-uniform $L^2(\mathbb{R}^d)$ bound on each component of the macroscopic discrete flux
vector in terms of the discrete $W^{1,2}_0(Q_\varepsilon)$ energy. -/
theorem eLpNorm_discreteFluxVec_le {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : Bornology.IsBounded Q) {Λ : Finset (Fin d → ℤ)} (hΛs : IsSymmetricStencil Λ)
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hAbd : ∀ k (i j : Λ), |A k i j| ≤ c₁) {ε : ℝ} (hε : 0 < ε) {u : (Fin d → ℤ) → ℝ}
    (hu : IsSupportedOnGrid Q ε u) {M_H : ℝ} (hM : 0 ≤ M_H)
    (hH : discreteH10NormSq Q Λ hQb ε hε u ≤ M_H ^ 2) (r : Fin d) :
    eLpNorm (meshExtend ε (fun k ↦ discreteFluxVec ε Λ A u k r)) 2 volume ≤
      ENNReal.ofReal
        (c₁ * (∑ i : Λ, ∑ s : Fin d, |(i.1 s : ℝ)|) * Real.sqrt (Λ.card : ℝ) * M_H) := by
  let S_Λ : ℝ := ∑ i : Λ, ∑ s : Fin d, |(i.1 s : ℝ)|
  let C_f : ℝ := c₁ * S_Λ * Real.sqrt (Λ.card : ℝ)
  refine eLpNorm_meshExtend_le_finset hε (discreteClosureFinset Q Λ hQb hε)
    (fun k hk ↦ discreteFluxVec_zero_compl hΛs A hu
      (fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)) r) (by positivity) ?_
  have hpt : ∀ k : Fin d → ℤ, (discreteFluxVec ε Λ A u k r) ^ 2 ≤
      C_f ^ 2 * ∑ j : Λ, (latticeDiffOp ε j.1 u k) ^ 2 := fun k ↦ by
    have habs : |discreteFluxVec ε Λ A u k r| ≤ c₁ * S_Λ * ∑ j : Λ, |latticeDiffOp ε j.1 u k| := by
      rw [discreteFluxVec_apply]
      calc _ ≤ ∑ i : Λ, ∑ j : Λ, |(i.1 r : ℝ)| * c₁ * |latticeDiffOp ε j.1 u k| :=
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hAbd k i j) (abs_nonneg _)) (abs_nonneg _)
        _ = (∑ i : Λ, |(i.1 r : ℝ)|) * c₁ * ∑ j : Λ, |latticeDiffOp ε j.1 u k| := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ S_Λ * c₁ * ∑ j : Λ, |latticeDiffOp ε j.1 u k| := by
            gcongr; exact Finset.sum_le_sum fun i _ ↦
              Finset.single_le_sum (fun s _ ↦ abs_nonneg (i.1 s : ℝ)) (Finset.mem_univ r)
        _ = c₁ * S_Λ * ∑ j : Λ, |latticeDiffOp ε j.1 u k| := by ring
    have hcs : (∑ j : Λ, |latticeDiffOp ε j.1 u k|) ^ 2 ≤
        (Λ.card : ℝ) * ∑ j : Λ, (latticeDiffOp ε j.1 u k) ^ 2 := by
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Λ ↦ (1 : ℝ))
        (fun j : Λ ↦ |latticeDiffOp ε j.1 u k|)
    rw [← sq_abs (discreteFluxVec ε Λ A u k r), show C_f ^ 2 = (c₁ * S_Λ) ^ 2 * (Λ.card : ℝ) by
      dsimp [C_f]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)], mul_assoc]
    exact ((pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (mul_pow _ _ 2)).trans
      (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left hH (sq_nonneg C_f))).trans_eq
    (by dsimp only [C_f, S_Λ]; ring)
  rw [discreteH10NormSq_def, ← mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε.le d)
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpt k

section PrivateEstimates

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

private lemma dist_gridPoint_meshIndex_le {ε : ℝ} (hε : 0 < ε) (x : ℝᵈ) :
    dist (gridPoint ε (meshIndex ε x)) x ≤ Real.sqrt d * ε := by
  have hcell : x ∈ gridCell ε (meshIndex ε x) := (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_sum (g := fun _ ↦ ε ^ 2) fun r _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])
  rcases (mem_gridCell.mp hcell) r with ⟨h1, h2⟩
  simp only [PiLp.sub_apply, gridPoint_apply, Real.norm_eq_abs, sq_abs]; nlinarith [h1, h2]

private lemma norm_gridPoint_le_closure {Q : Set ℝᵈ} {R : ℝ} (hR : Q ⊆ Metric.closedBall 0 R)
    {Λ : Finset ℤᵈ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℤᵈ} (hk : k ∈ discreteClosure Q Λ ε) :
    ‖gridPoint ε k‖ ≤ max R 0 + ∑ z ∈ Λ, ‖gridPoint 1 z‖ := by
  rcases hk with hkQ | ⟨⟨y, hyQ, z, hzΛ, rfl⟩, -⟩
  · exact ((mem_closedBall_zero_iff.mp (hR hkQ)).trans (le_max_left R 0)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · have hz : ‖gridPoint ε z‖ ≤ ∑ w ∈ Λ, ‖gridPoint 1 w‖ := by
      rw [show gridPoint ε z = ε • gridPoint 1 z by ext r; simp, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      exact (mul_le_of_le_one_left (norm_nonneg _) hε1).trans
        (Finset.single_le_sum (fun w _ ↦ norm_nonneg (gridPoint 1 w)) hzΛ)
    rw [gridPoint_add]
    exact (norm_add_le _ _).trans
      (add_le_add ((mem_closedBall_zero_iff.mp (hR hyQ)).trans (le_max_left R 0)) hz)

private lemma exists_card_closure_bound {Q : Set ℝᵈ} (hQb : Bornology.IsBounded Q)
    (Λ : Finset ℤᵈ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ε ^ d * ((discreteClosureFinset Q Λ hQb hε).card : ℝ) ≤ V := by
  obtain ⟨R, hR⟩ := hQb.subset_closedBall (0 : ℝᵈ)
  let B := Metric.closedBall (0 : ℝᵈ) (max R 0 + (∑ z ∈ Λ, ‖gridPoint 1 z‖) + Real.sqrt d)
  refine ⟨volume.real B, measureReal_nonneg, fun {ε} hε hε1 ↦ ?_⟩
  let T := discreteClosureFinset Q Λ hQb hε
  have hsub : (⋃ k ∈ T, gridCell ε k) ⊆ B := by
    rintro x hx; rcases mem_iUnion₂.mp hx with ⟨k, hkT, hxk⟩
    have h1 := dist_gridPoint_meshIndex_le hε x
    rw [(mem_gridCell_iff_meshIndex_eq hε x k).mp hxk, dist_comm, dist_eq_norm] at h1
    have hd : ‖x - gridPoint ε k‖ ≤ Real.sqrt d :=
      h1.trans (mul_le_of_le_one_right (Real.sqrt_nonneg d) hε1)
    have hkn := norm_gridPoint_le_closure hR hε hε1 (mem_discreteClosureFinset.mp hkT)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖x‖ ≤ ‖x - gridPoint ε k‖ + ‖gridPoint ε k‖ by
      simpa [sub_add_cancel] using norm_add_le (x - gridPoint ε k) (gridPoint ε k)]
  have hvol : volume (⋃ k ∈ T, gridCell ε k) = ENNReal.ofReal (ε ^ d * (T.card : ℝ)) := by
    rw [measure_biUnion_finset (fun k _ m _ hkm ↦ pairwiseDisjoint_gridCell hε hkm)
      fun k _ ↦ measurableSet_gridCell' ε k]
    simp_rw [volume_gridCell hε]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (pow_nonneg hε.le d),
      ENNReal.ofReal_natCast, mul_comm]
  have hle := ENNReal.toReal_mono Metric.isBounded_closedBall.measure_lt_top.ne
    (hvol ▸ measure_mono hsub)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hε.le d) (Nat.cast_nonneg _))] at hle

private lemma scaled_sum_abs_mul_le {ι : Type*} (S : Finset ι) {w : ℝ} (hw : 0 ≤ w)
    (a b : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (ha : w * ∑ i ∈ S, (a i) ^ 2 ≤ A)
    (hb : w * ∑ i ∈ S, (b i) ^ 2 ≤ B) :
    w * ∑ i ∈ S, |a i| * |b i| ≤ Real.sqrt A * Real.sqrt B := by
  have hnn : 0 ≤ w * ∑ i ∈ S, |a i| * |b i| :=
    mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ |a i|) (fun i ↦ |b i|)
  simp_rw [sq_abs] at hcs
  have hsq : (w * ∑ i ∈ S, |a i| * |b i|) ^ 2 ≤ A * B :=
    ((by ring : (w * ∑ i ∈ S, |a i| * |b i|) ^ 2 = w ^ 2 * (∑ i ∈ S, |a i| * |b i|) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg w)).trans_eq (by ring))).trans
        (mul_le_mul ha hb (mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hA)
  rw [← Real.sqrt_sq hnn]; exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA B)

private lemma mul_lt_of_div_two_add_one {δ K x : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hx : x ≤ δ / (2 * (K + 1)) * K) : x < δ := by
  have h1 : δ / (2 * (K + 1)) * K < δ / (2 * (K + 1)) * (K + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one K) (div_pos hδ (by positivity))
  have h2 : δ / (2 * (K + 1)) * (K + 1) = δ / 2 := by
    field_simp [(show (0 : ℝ) < K + 1 by positivity).ne']
  linarith

private lemma discrete_sum_eq_setIntegral_meshExtend {Q : Set ℝᵈ} (hQm : MeasurableSet Q)
    {ε : ℝ} (hε : 0 < ε) (T : Finset ℤᵈ) {u v : ℤᵈ → ℝ} (huT : ∀ k ∉ T, u k = 0)
    (huQ : ∀ x ∉ Q, meshExtend ε u x = 0) :
    ε ^ d * ∑ k ∈ T, v k * u k = ∫ x in Q, meshExtend ε v x * meshExtend ε u x := by
  have hfull : ∫ x, meshExtend ε v x * meshExtend ε u x = ε ^ d * ∑ k ∈ T, v k * u k := by
    simpa only [mul_comm] using integral_meshExtend_mul hε (u := u) (v := v) huT
  rw [← hfull, ← integral_indicator hQm]
  exact congr_arg (integral volume) (funext fun x ↦ by by_cases hx : x ∈ Q <;> simp [hx, huQ])

private lemma setIntegral_mul_eq_inner' {Q : Set ℝᵈ} {f g : ℝᵈ → ℝ}
    (hf : MemLp f 2 (volume.restrict Q)) (hg : MemLp g 2 (volume.restrict Q)) :
    ∫ x in Q, f x * g x = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]; exact integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono
    fun x ⟨hfx, hgx⟩ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm])

private lemma abs_setIntegral_sub_mul_le {Q : Set ℝᵈ} {f₁ f₂ g : ℝᵈ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict Q)) (hf₂ : MemLp f₂ 2 (volume.restrict Q))
    (hg : MemLp g 2 (volume.restrict Q)) :
    |(∫ x in Q, f₁ x * g x) - (∫ x in Q, f₂ x * g x)| ≤
      (eLpNorm (fun x ↦ f₁ x - f₂ x) 2 (volume.restrict Q)).toReal *
        (eLpNorm g 2 (volume.restrict Q)).toReal := by
  have heq : hf₁.toLp f₁ - hf₂.toLp f₂ = (hf₁.sub hf₂).toLp (f₁ - f₂) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (hf₁.toLp f₁) (hf₂.toLp f₂), hf₁.coeFn_toLp, hf₂.coeFn_toLp,
      (hf₁.sub hf₂).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
  rw [setIntegral_mul_eq_inner' hf₁ hg, setIntegral_mul_eq_inner' hf₂ hg, ← inner_sub_left, heq]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Lp.norm_toLp, Lp.norm_toLp]; rfl)

private lemma eventually_eLpNorm_le_of_tendsto {α : Type*} {l : Filter α} {Q : Set ℝᵈ}
    {ε : α → ℝ} {f : Lp ℝ 2 (volume.restrict Q)} {f_fam : α → ℤᵈ → ℝ}
    (hf : Tendsto (fun a ↦ eLpNorm (fun x ↦ meshExtend (ε a) (f_fam a) x - f x) 2
      (volume.restrict Q)) l (𝓝 0)) :
    ∀ᶠ a in l, eLpNorm (meshExtend (ε a) (f_fam a)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal (1 + ‖f‖) := by
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hf) 1 one_pos] with a h1
  rw [show meshExtend (ε a) (f_fam a) = (fun x ↦ meshExtend (ε a) (f_fam a) x - f x) + f by
    ext x; simp]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (norm_nonneg f), ENNReal.ofReal_one,
    ← ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne, ← Lp.norm_def]
  exact add_le_add h1 le_rfl

private lemma sum_flux_swap {Λ : Finset ℤᵈ} {A : ℤᵈ → Matrix Λ Λ ℝ} {ε : ℝ} {u : ℤᵈ → ℝ}
    (dψ : Fin d → ℤᵈ → ℝ) (k : ℤᵈ) :
    (∑ r : Fin d, discreteFluxVec ε Λ A u k r * dψ r k) =
      ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp ε j.1 u k *
        ∑ r : Fin d, (i.1 r : ℝ) * dψ r k := by
  simp_rw [discreteFluxVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring

end PrivateEstimates

/-- Discrete $L^2(Q_\varepsilon)$ bound from a continuum $L^2(Q)$ bound on a bounded Lipschitz
domain given an inward-cone comparison estimate. -/
theorem discreteL2NormSq_le_of_eLpNorm {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBoundedLipschitzDomain Q) {C ε₀ : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ → ∀ g : (Fin d → ℤ) → ℝ,
      discreteL2NormSq Q (isBoundedLipschitzDomain_iff.mp hQ).1 ε hε g ≤
        C * ∫ x in Q, (meshExtend ε g x) ^ 2)
    {ε B : ℝ} (hε : 0 < ε) (hε_lt : ε < ε₀) (hB : 0 ≤ B) {g : (Fin d → ℤ) → ℝ}
    (hbd : eLpNorm (meshExtend ε g) 2 (volume.restrict Q) ≤ ENNReal.ofReal B) :
    discreteL2NormSq Q (isBoundedLipschitzDomain_iff.mp hQ).1 ε hε g ≤ C * B ^ 2 := by
  have hm := memLp_meshExtend_bdd (isBoundedLipschitzDomain_iff.mp hQ).1
    hQ.isOpen.measurableSet hε g
  have hint : ∫ x in Q, (meshExtend ε g x) ^ 2 =
      (eLpNorm (meshExtend ε g) 2 (volume.restrict Q)).toReal ^ 2 := by
    rw [← Lp.norm_toLp _ hm, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
  have hle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd).trans_eq (ENNReal.toReal_ofReal hB)
  exact (hcomp hε hε_lt g).trans <| by
    rw [hint]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2) hC

/-- Scale-uniform discrete $W^{1,2}_0(Q_\varepsilon)$ energy and macroscopic flux $L^2$ bounds
for elliptic lattice Dirichlet solutions on a bounded Lipschitz domain $Q \subseteq \mathbb{R}^d$
($d \ge 1$). -/
theorem discrete_energy_apriori_bound_of_isBoundedLipschitzDomain {d : ℕ} [NeZero d]
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    (hΛ_basis : ContainsCoordBasis Λ)
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_bd : ∀ k (i j : Λ), |A k i j| ≤ c₁)
    (hA_coerc : ∀ k (η : Λ → ℝ),
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
        η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A k i j * η j * η i)
    {f : Lp ℝ 2 (volume.restrict Q)} {f_fam u_fam : ℝ → (Fin d → ℤ) → ℝ}
    (hf_conv : Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (f_fam ε) x - f x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0))
    (hu_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSupportedOnGrid Q ε (u_fam ε) ∧
      ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ A (u_fam ε) k = f_fam ε k) :
    ∃ (M_H M_ξ : ℝ), 0 ≤ M_H ∧ 0 ≤ M_ξ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε),
        IsSupportedOnGrid Q ε (u_fam ε) ∧
        (∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ A (u_fam ε) k = f_fam ε k) ∧
        discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 ε hε (u_fam ε) ≤ M_H ^ 2 ∧
        (∀ (r : Fin d) k,
          k ∉ discreteClosureFinset Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 hε →
            discreteFluxVec ε Λ A (u_fam ε) k r = 0) ∧
        ∀ r : Fin d,
          eLpNorm (meshExtend ε (fun k ↦ discreteFluxVec ε Λ A (u_fam ε) k r)) 2 volume ≤
            ENNReal.ofReal M_ξ := by
  have hQb := (isBoundedLipschitzDomain_iff.mp hQ).1
  obtain ⟨R₀, hQ_ball₀⟩ := hQb.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R := max R₀ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hQ_ball : Q ⊆ Metric.ball 0 R := hQ_ball₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨C_L, ε₀, hCL, hε₀, hL2⟩ :=
    exists_discreteL2NormSq_le_mul_setIntegral_of_isBoundedLipschitzDomain hQ
  let M_st : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  have hc₂' : 0 < c₂ / M_st :=
    div_pos hc₂ (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let C_disc := (2 * R + 1) / (c₂ / M_st); let M_H := C_disc * Real.sqrt C_L * (1 + ‖f‖)
  have hMH : 0 ≤ M_H := by positivity
  refine ⟨M_H, c₁ * (∑ i : Λ, ∑ s : Fin d, |(i.1 s : ℝ)|) * Real.sqrt (Λ.card : ℝ) * M_H,
    hMH, by positivity, ?_⟩
  filter_upwards [hu_ev, eventually_eLpNorm_le_of_tendsto (ε := id) hf_conv,
    Ioo_mem_nhdsGT (lt_min hε₀ one_pos)] with ε ⟨hu_s, hu_e⟩ hf_bd hε_ioo hε
  have hF_le := discreteL2NormSq_le_of_eLpNorm hQ hCL.le hL2 hε
    (hε_ioo.2.trans_le (min_le_left _ _)) (by positivity) hf_bd
  let H := discreteH10NormSq Q Λ hQb ε hε (u_fam ε)
  have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε.le d)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL2_nn : 0 ≤ discreteL2NormSq Q hQb ε hε (f_fam ε) :=
    mul_nonneg (pow_nonneg hε.le d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hH_cancel : H ≤ C_disc ^ 2 * discreteL2NormSq Q hQb ε hε (f_fam ε) := by
    by_cases hH0 : H = 0
    · rw [hH0]; exact mul_nonneg (sq_nonneg _) hL2_nn
    have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    have hpair : (c₂ / M_st) * H ≤ ε ^ d * ∑ k ∈ discreteGridFinset Q hQb hε,
        f_fam ε k * u_fam ε k :=
      ((discreteEnergy_coercive_of_nearestNeighbor hQb hΛ_symm hΛ_basis hε hc₂ hA_coerc).2
        (u_fam ε) hu_s).trans <| by
        rw [← sum_discreteDivOp_mul_eq hΛ_symm hQb hε A (u_fam ε) hu_s]
        exact le_of_eq (congr_arg (ε ^ d * ·) (Finset.sum_congr rfl fun k hk ↦ by
          rw [hu_e k (mem_discreteGridFinset.mp hk)]))
    have hcs : (ε ^ d * ∑ k ∈ discreteGridFinset Q hQb hε, f_fam ε k * u_fam ε k) ^ 2 ≤
        discreteL2NormSq Q hQb ε hε (f_fam ε) * discreteL2NormSq Q hQb ε hε (u_fam ε) := by
      rw [discreteL2NormSq_def, discreteL2NormSq_def, mul_pow]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ (f_fam ε) (u_fam ε))
        (sq_nonneg _)).trans_eq (by ring)
    have hsq := (pow_le_pow_left₀ (mul_nonneg hc₂'.le hH_nn) hpair 2).trans <|
      hcs.trans (mul_le_mul_of_nonneg_left (discreteL2NormSq_le_mul_discreteH10NormSq hR hQ_ball
        hQb hΛ_symm hΛ_basis hε (hε_ioo.2.trans_le (min_le_right _ _)).le hu_s) hL2_nn)
    have hfin : (c₂ / M_st) ^ 2 * H ≤ (2 * R + 1) ^ 2 * discreteL2NormSq Q hQb ε hε (f_fam ε) := by
      have hid : (c₂ / M_st) ^ 2 * H * H = ((c₂ / M_st) * H) ^ 2 := by ring
      exact le_of_mul_le_mul_right (by linarith [hid]) hH_pos
    dsimp only [C_disc]; rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ (pow_pos hc₂' 2)).mpr (by linarith)
  have hH_le : H ≤ M_H ^ 2 :=
    (hH_cancel.trans (mul_le_mul_of_nonneg_left hF_le (sq_nonneg _))).trans_eq
      (by dsimp only [M_H]; rw [mul_pow, mul_pow, Real.sq_sqrt hCL.le]; ring)
  exact ⟨hu_s, hu_e, hH_le, fun r k hk ↦ discreteFluxVec_zero_compl hΛ_symm A hu_s
    (fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)) r,
    fun r ↦ eLpNorm_discreteFluxVec_le hQb hΛ_symm hc₁.le hA_bd hε hu_s hMH hH_le r⟩

section TestFuncHelpers

variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

private lemma tendsto_eLpNorm_gridPoint {Q : Set ℝᵈ} (hQb : Bornology.IsBounded Q) {g : ℝᵈ → ℝ}
    (hg_c : Continuous g) (hg_cs : HasCompactSupport g) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ meshExtend ε (fun k ↦ g (gridPoint ε k)) x - g x) 2
      (volume.restrict Q)) (𝓝[>] 0) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hQb.measure_lt_top]⟩
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  let V : ℝ≥0∞ := volume.restrict Q Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hVf : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let η₁ := (min (η / 2) 1).toReal / (V.toReal + 1)
  have hη₁ : 0 < η₁ := div_pos (ENNReal.toReal_pos (lt_min (ENNReal.half_pos hη.ne')
    zero_lt_one).ne' ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne) (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (hg_cs.uniformContinuous_of_continuous hg_c) η₁ hη₁
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity : (0 : ℝ) < Real.sqrt d + 1))]
    with ε ⟨hεp, hεl⟩
  have hle : eLpNorm (fun x ↦ meshExtend ε (fun k ↦ g (gridPoint ε k)) x - g x) 2
      (volume.restrict Q) ≤ V * ENNReal.ofReal η₁ :=
    eLpNorm_le_of_ae_bound ((measurable_meshExtend ε _).aestronglyMeasurable.sub
      hg_c.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [meshExtend_def, Real.norm_eq_abs, ← Real.dist_eq]
        exact (huc ((dist_gridPoint_meshIndex_le hεp x).trans_lt <|
          calc Real.sqrt d * ε < (Real.sqrt d + 1) * (δ / (Real.sqrt d + 1)) := by
                nlinarith [Real.sqrt_nonneg d]
            _ = δ := mul_div_cancel₀ δ (by positivity))).le)
  have hprod : V * ENNReal.ofReal η₁ ≤ min (η / 2) 1 := by
    rw [mul_comm, ← ENNReal.ofReal_toReal hVf, ← ENNReal.ofReal_mul hη₁.le]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq
      (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne)
    dsimp only [η₁]; rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) ENNReal.toReal_nonneg
      (by nlinarith [ENNReal.toReal_nonneg (a := min (η / 2) 1), ENNReal.toReal_nonneg (a := V)])
  exact hle.trans (hprod.trans ((min_le_left _ _).trans ENNReal.half_le_self))

private lemma exists_discrete_sum_eq_setIntegral {Q : Set ℝᵈ} (hQo : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {g : ℝᵈ → ℝ} (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ Q) :
    ∃ δ > 0, ∀ {ε : ℝ} (hε : 0 < ε), Real.sqrt d * ε < δ →
      (∀ x ∉ Q, meshExtend ε (fun k ↦ g (gridPoint ε k)) x = 0) ∧
      ∀ (h : ℤᵈ → ℝ) (T : Finset ℤᵈ), discreteGridFinset Q hQb hε ⊆ T →
        ε ^ d * ∑ k ∈ T, h k * g (gridPoint ε k) =
          ∫ x in Q, meshExtend ε h x * meshExtend ε (fun k ↦ g (gridPoint ε k)) x := by
  obtain ⟨δ, hδ, hthick⟩ := hg_cs.isCompact.exists_thickening_subset_open hQo hg_sub
  refine ⟨δ, hδ, fun {ε} hε hεδ ↦ ?_⟩
  have hzc : ∀ x ∉ Q, meshExtend ε (fun k ↦ g (gridPoint ε k)) x = 0 := fun x hxQ ↦ by
    rw [meshExtend_def]
    refine image_eq_zero_of_notMem_tsupport fun hk ↦ hxQ (hthick (Metric.mem_thickening_iff.mpr
      ⟨_, hk, by rw [dist_comm]; exact (dist_gridPoint_meshIndex_le hε x).trans_lt hεδ⟩))
  exact ⟨hzc, fun h T hST ↦ discrete_sum_eq_setIntegral_meshExtend hQo.measurableSet hε T
    (fun k hkT ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hkT (hST (mem_discreteGridFinset.mpr (hg_sub hm)))) hzc⟩

private lemma partialTest_props {Q : Set ℝᵈ} {hQo : IsOpen Q} (ψ : 𝓓(⟨Q, hQo⟩, ℝ)) (r : Fin d) :
    let dψ : ℝᵈ → ℝ := fun x ↦ fderiv ℝ (ψ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1)
    Continuous dψ ∧ HasCompactSupport dψ ∧ tsupport dψ ⊆ Q := by
  refine ⟨(ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const,
    HasCompactSupport.intro ψ.hasCompactSupport.isCompact fun x hx ↦ by
      simp [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq],
    (closure_minimal (fun x hx ↦ by
      by_contra h; exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]))
      (isClosed_tsupport _)).trans ψ.tsupport_subset⟩

end TestFuncHelpers

/-- Discrete sum pairing against sampled compactly supported continuous functions converges to
the continuum weak $L^2(Q)$ limit. -/
theorem tendsto_discrete_sum_of_weak {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQo : IsOpen Q)
    (hQb : Bornology.IsBounded Q) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c : Continuous g)
    (hg_cs : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ Q) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεl : Tendsto ε atTop (𝓝 0))
    {T : ℕ → Finset (Fin d → ℤ)} (hST : ∀ n, discreteGridFinset Q hQb (hε n) ⊆ T n)
    {h_n : ℕ → (Fin d → ℤ) → ℝ}
    {B L : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ᶠ n in atTop, eLpNorm (meshExtend (ε n) (h_n n)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal B)
    (hweak : Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε n) (h_n n) x * g x) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ T n, h_n n k * g (gridPoint (ε n) k)) atTop (𝓝 L) := by
  have hεgt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hεl, Eventually.of_forall hε⟩
  obtain ⟨δ, hδ, hsum_eq⟩ := exists_discrete_sum_eq_setIntegral hQo hQb hg_cs hg_sub
  have hgd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ meshExtend (ε n) (fun k ↦ g (gridPoint (ε n) k)) x
      - g x) 2 (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      ((tendsto_eLpNorm_gridPoint hQb hg_c hg_cs).comp hεgt)
  have hdz : Tendsto (fun n ↦ (∫ x in Q, meshExtend (ε n) (h_n n) x *
      meshExtend (ε n) (fun k ↦ g (gridPoint (ε n) k)) x) -
      (∫ x in Q, meshExtend (ε n) (h_n n) x * g x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hgd.mul_const B)
    filter_upwards [hbdd] with n hn
    rw [Real.norm_eq_abs, show (∫ x in Q, meshExtend (ε n) (h_n n) x *
          meshExtend (ε n) (fun k ↦ g (gridPoint (ε n) k)) x) -
        (∫ x in Q, meshExtend (ε n) (h_n n) x * g x) =
        (∫ x in Q, meshExtend (ε n) (fun k ↦ g (gridPoint (ε n) k)) x *
          meshExtend (ε n) (h_n n) x) - (∫ x in Q, g x * meshExtend (ε n) (h_n n) x) by
          simp_rw [mul_comm]]
    exact (abs_setIntegral_sub_mul_le (memLp_meshExtend_bdd hQb hQo.measurableSet (hε n) _)
      ((hg_c.memLp_of_hasCompactSupport hg_cs).restrict Q)
      (memLp_meshExtend_bdd hQb hQo.measurableSet (hε n) _)).trans
      (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
        (ENNReal.toReal_ofReal hB)) ENNReal.toReal_nonneg)
  have hsl : Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε n) (h_n n) x *
      meshExtend (ε n) (fun k ↦ g (gridPoint (ε n) k)) x) atTop (𝓝 L) := by
    simpa only [zero_add] using (hdz.add hweak).congr fun n ↦ sub_add_cancel _ _
  refine hsl.congr' ?_
  filter_upwards [(tendsto_order.mp (by simpa using hεl.const_mul (Real.sqrt d))).2 δ hδ] with n hn
  exact ((hsum_eq (hε n) hn).2 (h_n n) (T n) (hST n)).symm

/-- Discrete forcing sums against sampled smooth compactly supported test functions converge to
the continuum $L^2(Q)$ pairing. -/
theorem tendsto_discrete_forcing {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} (hQo : IsOpen Q)
    (hQb : Bornology.IsBounded Q)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεl : Tendsto ε atTop (𝓝 0))
    {f : Lp ℝ 2 (volume.restrict Q)} {f_n : ℕ → (Fin d → ℤ) → ℝ}
    (hf : Tendsto (fun n ↦ eLpNorm (fun x ↦ meshExtend (ε n) (f_n n) x - f x) 2
      (volume.restrict Q)) atTop (𝓝 0)) (ψ : 𝓓(⟨Q, hQo⟩, ℝ)) :
    Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
      f_n n k * ψ (gridPoint (ε n) k)) atTop (𝓝 (∫ x in Q, f x * ψ x)) := by
  have htoR : Tendsto (fun n ↦ (eLpNorm (fun x ↦ meshExtend (ε n) (f_n n) x - f x) 2
      (volume.restrict Q)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf
  have h0 : Tendsto (fun n ↦ (∫ x in Q, meshExtend (ε n) (f_n n) x * ψ x) -
      (∫ x in Q, f x * ψ x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      (by simpa only [zero_mul] using
        htoR.mul_const (eLpNorm (ψ : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Q)).toReal)
    rw [Real.norm_eq_abs]
    exact abs_setIntegral_sub_mul_le (memLp_meshExtend_bdd hQb hQo.measurableSet (hε n) (f_n n))
      (Lp.memLp f) ((ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).restrict Q)
  have hw : Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε n) (f_n n) x * ψ x)
      atTop (𝓝 (∫ x in Q, f x * ψ x)) := by
    simpa only [zero_add] using (h0.add tendsto_const_nhds).congr fun n ↦ sub_add_cancel _ _
  exact tendsto_discrete_sum_of_weak hQo hQb ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
    hε hεl (fun _ ↦ Subset.rfl) (by positivity) (eventually_eLpNorm_le_of_tendsto hf) hw

/-- Uniform bound and uniform first-order Taylor expansion of `latticeDiffOp` applied to a
smooth compactly supported test function. -/
theorem latticeDiffOp_test_taylor {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))} {hQo : IsOpen Q}
    (ψ : 𝓓(⟨Q, hQo⟩, ℝ))
    (Λ : Finset (Fin d → ℤ)) :
    (∃ M_g ≥ (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ (i : Λ) (k : Fin d → ℤ),
      |latticeDiffOp ε i.1 (fun y ↦ ψ (gridPoint ε y)) k| ≤ M_g) ∧
    (∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < δ → ∀ (i : Λ) (k : Fin d → ℤ),
      |latticeDiffOp ε i.1 (fun y ↦ ψ (gridPoint ε y)) k -
        ∑ r : Fin d, (i.1 r : ℝ) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
          (gridPoint ε k)
          (EuclideanSpace.single r 1)| ≤ η) := by
  have hfdc := ψ.contDiff.continuous_fderiv (by simp)
  have hfdcs := ψ.hasCompactSupport.fderiv ℝ
  have hdiff : ∀ x, DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x := fun x ↦
    (ψ.contDiff.differentiable (by simp)).differentiableAt
  let R_Λ : ℝ := (∑ i ∈ Λ, ‖gridPoint 1 i‖) + 1
  have hRp : 0 < R_Λ := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hv_le : ∀ i : Λ, ‖gridPoint 1 i.1‖ ≤ R_Λ := fun i ↦
    (Finset.single_le_sum (fun z _ ↦ norm_nonneg (gridPoint 1 z)) i.2).trans
      (by dsimp [R_Λ]; linarith)
  have hdp : ∀ (ε : ℝ) (k z : Fin d → ℤ),
      gridPoint ε (k + z) - gridPoint ε k = ε • gridPoint 1 z :=
    fun ε k z ↦ by rw [gridPoint_add, add_sub_cancel_left]; ext r; simp
  have hgb : ∀ z : Fin d → ℤ,
      gridPoint 1 z = ∑ r : Fin d, (z r : ℝ) • EuclideanSpace.single r (1 : ℝ) :=
    fun z ↦ by
      ext j; rw [gridPoint_apply, one_mul]
      change _ = (WithLp.ofLp (∑ r : Fin d, (z r : ℝ) • EuclideanSpace.single r (1 : ℝ))) j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
        (fun r _ hrj ↦ by simp [EuclideanSpace.single, hrj.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [EuclideanSpace.single]
  constructor
  · obtain ⟨C_d, hCd⟩ := hfdc.bounded_above_of_compact_support hfdcs
    refine ⟨max C_d 0 * R_Λ, mul_nonneg (le_max_right _ _) hRp.le, fun {ε} hε i k ↦ ?_⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := (ψ : EuclideanSpace ℝ (Fin d) → ℝ))
      (C := max C_d 0) (s := segment ℝ (gridPoint ε k) (gridPoint ε (k + i.1)))
      (fun y _ ↦ hdiff y) (fun y _ ↦ (hCd y).trans (le_max_left _ _))
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [hdp, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at hmvt
    rw [latticeDiffOp_def, abs_div, abs_of_pos hε]
    exact (div_le_iff₀ hε).mpr (hmvt.trans <| (mul_le_mul_of_nonneg_left
      (by nlinarith [hv_le i, hε] : ε * ‖gridPoint 1 i.1‖ ≤ R_Λ * ε)
      (le_max_right C_d 0)).trans_eq (by ring))
  · intro η hη
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
      (hfdcs.uniformContinuous_of_continuous hfdc) (η / R_Λ) (div_pos hη hRp)
    refine ⟨δ₁ / R_Λ, div_pos hδ₁ hRp, fun {ε} hε hεδ i k ↦ ?_⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := (ψ : EuclideanSpace ℝ (Fin d) → ℝ))
      (φ := fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (gridPoint ε k)) (C := η / R_Λ)
      (s := segment ℝ (gridPoint ε k) (gridPoint ε (k + i.1))) (fun y _ ↦ hdiff y)
      (fun y hy ↦ by
        rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [← dist_eq_norm]; refine (huc ?_).le
        rw [dist_eq_norm, show (1 - t) • gridPoint ε k + t • gridPoint ε (k + i.1) - gridPoint ε k =
            (t * ε) • gridPoint 1 i.1 by
              rw [show gridPoint ε (k + i.1) = gridPoint ε k + ε • gridPoint 1 i.1 by
                rw [← hdp, add_sub_cancel]]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hε.le)]
        have := mul_le_mul_of_nonneg_right ht1 hε.le
        have hlt : t * ε * ‖gridPoint 1 i.1‖ < (δ₁ / R_Λ) * R_Λ := by
          nlinarith [hv_le i, norm_nonneg (gridPoint 1 i.1)]
        rwa [div_mul_cancel₀ δ₁ hRp.ne'] at hlt)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    have hlin : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (gridPoint ε k)
        (gridPoint ε (k + i.1) - gridPoint ε k) =
        ε * ∑ r : Fin d, (i.1 r : ℝ) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
          (gridPoint ε k)
          (EuclideanSpace.single r 1) := by
      rw [hdp, map_smul, hgb, map_sum, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hlin, hdp, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at hmvt
    rw [latticeDiffOp_def, show (ψ (gridPoint ε (k + i.1)) - ψ (gridPoint ε k)) / ε -
        ∑ r : Fin d, (i.1 r : ℝ) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
          (gridPoint ε k)
          (EuclideanSpace.single r 1) =
        (ψ (gridPoint ε (k + i.1)) - ψ (gridPoint ε k) -
          ε * ∑ r : Fin d, (i.1 r : ℝ) * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
          (gridPoint ε k)
            (EuclideanSpace.single r 1)) / ε by field_simp [hε.ne'],
      abs_div, abs_of_pos hε]
    refine (div_le_iff₀ hε).mpr (hmvt.trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hv_le i) hε.le) (div_nonneg hη.le hRp.le)).trans_eq ?_)
    rw [mul_left_comm, div_mul_cancel₀ η hRp.ne', mul_comm]

/-- Uniformly vanishing perturbations paired against uniformly $W^{1,2}_0$-bounded discrete
fields contribute zero in the limit $\varepsilon_n \to 0^+$. -/
theorem tendsto_zero_of_err_H10 {d : ℕ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQb : Bornology.IsBounded Q) {Λ : Finset (Fin d → ℤ)}
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hAbd : ∀ k (i j : Λ), |A k i j| ≤ c₁)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεl : Tendsto ε atTop (𝓝 0))
    {u_n : ℕ → (Fin d → ℤ) → ℝ} {M_H : ℝ}
    (hM : 0 ≤ M_H) (hH : ∀ n, discreteH10NormSq Q Λ hQb (ε n) (hε n) (u_n n) ≤ M_H ^ 2)
    {err : ℕ → Λ → (Fin d → ℤ) → ℝ}
    (herr : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (i : Λ) k, k ∈ discreteClosureFinset Q Λ hQb (hε n) → |err n i k| ≤ η) :
    Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err n i k) atTop (𝓝 0) := by
  obtain ⟨V, hV, hcard⟩ := exists_card_closure_bound hQb Λ
  let K_c := c₁ * (Λ.card : ℝ) * Real.sqrt (V * (Λ.card : ℝ)) * M_H
  rw [Metric.tendsto_nhds]; intro δ hδ
  let η := δ / (2 * (K_c + 1)); have hη : 0 < η := div_pos hδ (by positivity)
  filter_upwards [herr η hη, ((tendsto_order.mp hεl).2 1 one_pos).mono fun _ h ↦ h.le]
    with n hne hε1
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hε n).le d)]
  let T := discreteClosureFinset Q Λ hQb (hε n)
  have htri : |∑ k ∈ T, ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err n i k| ≤
      c₁ * (Λ.card : ℝ) * η * ∑ k ∈ T, ∑ j : Λ, |latticeDiffOp (ε n) j.1 (u_n n) k| :=
    calc _ ≤ ∑ k ∈ T, ∑ _ : Λ, ∑ j : Λ, c₁ * |latticeDiffOp (ε n) j.1 (u_n n) k| * η :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k hk ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (hAbd k i j) (abs_nonneg _))
                  (hne i k hk) (abs_nonneg _) (mul_nonneg hc₁ (abs_nonneg _))
      _ = c₁ * (Λ.card : ℝ) * η * ∑ k ∈ T, ∑ j : Λ, |latticeDiffOp (ε n) j.1 (u_n n) k| := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]; rw [← Finset.mul_sum]; ring
  have hcs : (ε n) ^ d * ∑ k ∈ T, ∑ j : Λ, |latticeDiffOp (ε n) j.1 (u_n n) k| ≤
      Real.sqrt (V * (Λ.card : ℝ)) * M_H := by
    have h1 := scaled_sum_abs_mul_le (T ×ˢ (Finset.univ : Finset Λ)) (pow_nonneg (hε n).le d)
      (fun _ ↦ (1 : ℝ)) (fun p ↦ latticeDiffOp (ε n) p.2.1 (u_n n) p.1)
      (mul_nonneg hV (Nat.cast_nonneg _)) (by
        simp only [one_pow, Finset.sum_const, Finset.card_product, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, mul_one, Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcard (hε n) hε1) (Nat.cast_nonneg _))
      (by simpa only [Finset.sum_product, discreteH10NormSq_def] using hH n)
    simpa only [Finset.sum_product, abs_one, one_mul, Real.sqrt_sq hM] using h1
  refine mul_lt_of_div_two_add_one (K := K_c) hδ (by positivity) ?_
  calc (ε n) ^ d * |∑ k ∈ T, ∑ i : Λ, ∑ j : Λ,
        A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err n i k|
      ≤ η * (c₁ * (Λ.card : ℝ)) *
          ((ε n) ^ d * ∑ k ∈ T, ∑ j : Λ, |latticeDiffOp (ε n) j.1 (u_n n) k|) :=
        (mul_le_mul_of_nonneg_left htri (pow_nonneg (hε n).le d)).trans_eq (by ring)
    _ ≤ η * K_c := (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by dsimp [K_c]; ring)

/-- Any weak $L^2(Q)$ flux limit of uniformly $W^{1,2}_0$-bounded discrete Dirichlet solutions
satisfies the continuum weak divergence equation $\sum_r \int_Q p_r \partial_r \psi = \int_Q f \psi$
for every smooth compactly supported test function $\psi \in \mathcal{D}(Q)$. -/
theorem limit_flux_weak_div_eq {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBoundedLipschitzDomain Q)
    {Λ : Finset (Fin d → ℤ)} (hΛ_symm : IsSymmetricStencil Λ)
    {A : (Fin d → ℤ) → Matrix Λ Λ ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hA_bd : ∀ k (i j : Λ), |A k i j| ≤ c₁)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {f : Lp ℝ 2 (volume.restrict Q)} {f_n u_n : ℕ → (Fin d → ℤ) → ℝ}
    (hf_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ meshExtend (ε n) (f_n n) x - f x) 2
      (volume.restrict Q)) atTop (𝓝 0))
    (hu_supp : ∀ n, IsSupportedOnGrid Q (ε n) (u_n n))
    (hu_eq : ∀ n, ∀ k ∈ discreteGrid Q (ε n), discreteDivOp (ε n) Λ A (u_n n) k = f_n n k)
    {M_H : ℝ} (hM_H : 0 ≤ M_H)
    (hH : ∀ n, discreteH10NormSq Q Λ (isBoundedLipschitzDomain_iff.mp hQ).1 (ε n) (hε n) (u_n n) ≤
      M_H ^ 2)
    {p : Fin d → Lp ℝ 2 (volume.restrict Q)}
    (hp_weak : ∀ (r : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp g 2 (volume.restrict Q) →
      Tendsto (fun n ↦ ∫ x in Q, meshExtend (ε n)
        (fun k ↦ discreteFluxVec (ε n) Λ A (u_n n) k r) x * g x)
        atTop (𝓝 (∫ x in Q, p r x * g x)))
    (ψ : 𝓓(⟨Q, hQ.isOpen⟩, ℝ)) :
    ∑ r : Fin d, ∫ x in Q, p r x *
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1) =
      ∫ x in Q, f x * ψ x := by
  have hQb := (isBoundedLipschitzDomain_iff.mp hQ).1
  have hlhs := tendsto_discrete_forcing hQ.isOpen hQb hε hε_lim hf_conv ψ
  let dψ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single r 1)
  have hflux : Tendsto (fun n ↦ ∑ r : Fin d, (ε n) ^ d *
      ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
        discreteFluxVec (ε n) Λ A (u_n n) k r * dψ r (gridPoint (ε n) k))
      atTop (𝓝 (∑ r : Fin d, ∫ x in Q, p r x * dψ r x)) := by
    refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
    obtain ⟨hc, hcs, hsub⟩ := partialTest_props ψ r
    exact tendsto_discrete_sum_of_weak hQ.isOpen hQb hc hcs hsub hε hε_lim
      (fun n k hk ↦ mem_discreteClosureFinset.mpr (Or.inl (mem_discreteGridFinset.mp hk)))
      (by positivity) (Eventually.of_forall fun n ↦
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_discreteFluxVec_le hQb hΛ_symm hc₁ hA_bd (hε n) (hu_supp n) hM_H (hH n) r))
      (hp_weak r (dψ r) ((hc.memLp_of_hasCompactSupport hcs).restrict Q))
  let err : ℕ → Λ → (Fin d → ℤ) → ℝ := fun n i k ↦
    latticeDiffOp (ε n) i.1 (fun y ↦ ψ (gridPoint (ε n) y)) k -
      ∑ r : Fin d, (i.1 r : ℝ) * dψ r (gridPoint (ε n) k)
  have herr : Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQb (hε n),
      ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp (ε n) j.1 (u_n n) k * err n i k) atTop (𝓝 0) :=
    tendsto_zero_of_err_H10 hQb hc₁ hA_bd hε hε_lim hM_H hH fun η hη ↦ by
      obtain ⟨δ, hδ, hδb⟩ := (latticeDiffOp_test_taylor ψ Λ).2 η hη
      filter_upwards [(tendsto_order.mp hε_lim).2 δ hδ] with n hn i k _; exact hδb (hε n) hn i k
  have hrhs : Tendsto (fun n ↦ (ε n) ^ d * ∑ k ∈ discreteGridFinset Q hQb (hε n),
      f_n n k * ψ (gridPoint (ε n) k)) atTop (𝓝 (∑ r : Fin d, ∫ x in Q, p r x * dψ r x)) := by
    simpa only [add_zero] using (hflux.add herr).congr fun n ↦ by
      have hψs : IsSupportedOnGrid Q (ε n) (fun k ↦ ψ (gridPoint (ε n) k)) := fun k hk ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hk (ψ.tsupport_subset hm)
      have hsub : ∑ k ∈ discreteGridFinset Q hQb (hε n), f_n n k * ψ (gridPoint (ε n) k) =
          ∑ k ∈ discreteGridFinset Q hQb (hε n),
            discreteDivOp (ε n) Λ A (u_n n) k * ψ (gridPoint (ε n) k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hu_eq n k (mem_discreteGridFinset.mp hk)]
      rw [hsub, sum_discreteDivOp_mul_eq hΛ_symm hQb (hε n) A (u_n n) hψs, ← Finset.mul_sum,
        ← mul_add]; congr 1; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_flux_swap (fun r y ↦ dψ r (gridPoint (ε n) y)) k, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [err]; ring
  exact tendsto_nhds_unique hrhs hlhs

end

end PaperLib.EllipticHomogenization
