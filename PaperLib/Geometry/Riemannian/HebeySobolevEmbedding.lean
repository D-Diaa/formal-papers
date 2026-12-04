/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedManifoldH1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import PaperLib.Geometry.Riemannian.SaloffCoste
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram

/-!
# Hebey Global Critical Sobolev Embedding on Complete Riemannian Manifolds

Proves Hebey's global critical Sobolev embedding `H¹_V(M) →L[ℝ] L^{2*}(M, dV)` (`2* = 2n / (n - 2)`)
for complete, boundaryless, smooth, Lindelöf Riemannian `n`-manifolds (`n ≥ 3`) with Ricci curvature
bounded below (`Ric ≥ -K g`), uniform positive unit-ball volume (`Vol_g(B(x, 1)) ≥ c₀ > 0`), and an
admissible potential `V : M → ℝ`, under standard Lean axioms.

## Main results

- `PaperLib.RiemannianSobolev.exists_finite_halfSeparated_net_of_isCompact`: finite
  `1/2`-separated net covering any compact subset by `3/4`-balls.
- `PaperLib.RiemannianSobolev.card_filter_ball_one_le_of_halfSeparated`: uniform Bishop–Gromov
  overlap bound for unit balls centered on a `1/2`-separated net.
- `PaperLib.RiemannianSobolev.exists_eLpNorm_sobolevCritical_smoothCompact_le`: global critical
  `L^{2*}` Sobolev inequality on `SmoothCompactFun I M`.
- `PaperLib.RiemannianSobolev.exists_clm_weightedSobolevH1_sobolevCritical`: continuous linear
  critical Sobolev embedding `WeightedSobolevH1 I M V →L[ℝ] L^{2*}(M, dV)`.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000.
* L. Saloff-Coste, *A note on Poincaré, Sobolev, and Harnack inequalities*, Internat. Math. Res.
  Notices (1992), no. 2, 27–38.
-/

public section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module RiemannianSobolev Set
  TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace PaperLib.RiemannianSobolev

section NetCovering

/-- Greedy construction of a `1/2`-separated subcover of a finite `1/4`-ball cover. -/
private theorem exists_finite_halfSeparated_net_finset {M : Type*} [PseudoMetricSpace M]
    (T : Finset M) :
    ∃ S : Finset M,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 2 : ℝ) ≤ dist x y) ∧
      ∀ c ∈ T, Metric.ball c (1 / 4) ⊆ ⋃ x ∈ S, Metric.ball x (3 / 4) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun _ hx ↦ (Finset.notMem_empty _ hx).elim,
      fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
  | @insert c T _ ih =>
    obtain ⟨S, hS_sep, hS_cov⟩ := ih
    by_cases hnear : ∃ x ∈ S, dist c x < 1 / 2
    · obtain ⟨x, hxS, hcx⟩ := hnear
      refine ⟨S, hS_sep, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haT
      · intro z hz
        refine Set.mem_biUnion hxS ?_
        rw [Metric.mem_ball] at hz ⊢
        linarith [dist_triangle z a x]
      · exact hS_cov a haT
    · push Not at hnear
      refine ⟨insert c S, fun x hx y hy hxy ↦ ?_, fun a ha ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS <;>
          rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact (hxy rfl).elim
        · exact hnear y hyS
        · rw [dist_comm]; exact hnear x hxS
        · exact hS_sep x hxS y hyS hxy
      · rcases Finset.mem_insert.mp ha with rfl | haT
        · intro z hz
          refine Set.mem_biUnion (Finset.mem_insert_self a S) ?_
          rw [Metric.mem_ball] at hz ⊢
          linarith
        · exact (hS_cov a haT).trans (Set.biUnion_mono
            (fun _ h ↦ Finset.mem_insert_of_mem h) fun _ _ ↦ Subset.rfl)

/-- Any compact subset `K₀` of a metric space is covered by `3/4`-balls centered at a finite
`1/2`-separated subset `S`. -/
theorem exists_finite_halfSeparated_net_of_isCompact
    {M : Type*} [MetricSpace M] {K₀ : Set M} (hK₀ : IsCompact K₀) :
    ∃ S : Finset M,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 2 : ℝ) ≤ dist x y) ∧
      K₀ ⊆ ⋃ x ∈ S, Metric.ball x (3 / 4) := by
  classical
  obtain ⟨T, hT⟩ := hK₀.elim_finite_subcover (fun c : M ↦ Metric.ball c (1 / 4))
    (fun _ ↦ Metric.isOpen_ball) fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨S, hS_sep, hS_cov⟩ := exists_finite_halfSeparated_net_finset T
  refine ⟨S, hS_sep, hT.trans ?_⟩
  intro z hz
  obtain ⟨c, hcT, hzc⟩ := Set.mem_iUnion₂.mp hz
  exact hS_cov c hcT hzc

end NetCovering

section OverlapBound

/-- Uniform Bishop–Gromov overlap bound for unit balls centered on a `1/2`-separated net. -/
theorem card_filter_ball_one_le_of_halfSeparated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {S : Finset M} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 2 : ℝ) ≤ dist x y) (z : M)
    [DecidablePred (fun x ↦ z ∈ Metric.ball x 1)] :
    ((S.filter (fun x ↦ z ∈ Metric.ball x 1)).card : ℝ) ≤
      9 ^ Module.finrank ℝ E *
        Real.exp ((9 / 4 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ) := by
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  let μ := riemannianVolume I M
  let Sz : Finset M := S.filter (fun x ↦ z ∈ Metric.ball x 1)
  change (Sz.card : ℝ) ≤ _
  let C_ov : ℝ := 9 ^ Module.finrank ℝ E *
    Real.exp ((9 / 4 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ)
  have hsub_small : ∀ x ∈ Sz, Metric.ball x (1 / 4) ⊆ Metric.ball z (5 / 4) := fun x hx y hy ↦ by
    have hzx : dist z x < 1 := (Finset.mem_filter.mp hx).2
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y x z, dist_comm x z]
  have hsub_big : ∀ x ∈ Sz, Metric.ball z (5 / 4) ⊆ Metric.ball x (9 / 4) := fun x hx y hy ↦ by
    have hzx : dist z x < 1 := (Finset.mem_filter.mp hx).2
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle y z x]
  have hdisj : (Sz : Set M).PairwiseDisjoint (fun x ↦ Metric.ball x (1 / 4)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun w hwx hwy ↦ ?_
    have hsep := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    rw [Metric.mem_ball] at hwx hwy
    linarith [dist_triangle x w y, dist_comm x w]
  have hvol_ratio : ∀ x ∈ Sz, μ.real (Metric.ball z (5 / 4)) ≤
      C_ov * μ.real (Metric.ball x (1 / 4)) := fun x hx ↦ by
    have hmono : μ.real (Metric.ball z (5 / 4)) ≤ μ.real (Metric.ball x (9 / 4)) :=
      measureReal_mono (hsub_big x hx) measure_ball_lt_top.ne
    have hdoub := riemannianVolume_ball_doubling_neg hdim hκ hRic x
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 9 / 4)
    have h9 : ((9 / 4 : ℝ) / (1 / 4)) = 9 := by norm_num
    have hexp : ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * (9 / 4 : ℝ) =
        (9 / 4 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ := by ring
    rw [h9, hexp] at hdoub
    exact hmono.trans hdoub
  have hsum_le : ∑ x ∈ Sz, μ.real (Metric.ball x (1 / 4)) ≤ μ.real (Metric.ball z (5 / 4)) := by
    have hsum_enn : ∑ x ∈ Sz, μ (Metric.ball x (1 / 4)) =
        μ (⋃ x ∈ Sz, Metric.ball x (1 / 4)) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    have hfin : ∀ x ∈ Sz, μ (Metric.ball x (1 / 4)) ≠ ⊤ := fun _ _ ↦ measure_ball_lt_top.ne
    have hunion : μ (⋃ x ∈ Sz, Metric.ball x (1 / 4)) ≤ μ (Metric.ball z (5 / 4)) :=
      measure_mono (Set.iUnion₂_subset hsub_small)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum hfin, hsum_enn]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne hunion
  have hmul_le : (Sz.card : ℝ) * μ.real (Metric.ball z (5 / 4)) ≤
      C_ov * μ.real (Metric.ball z (5 / 4)) := by
    calc (Sz.card : ℝ) * μ.real (Metric.ball z (5 / 4))
        = ∑ _x ∈ Sz, μ.real (Metric.ball z (5 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Sz, C_ov * μ.real (Metric.ball x (1 / 4)) :=
          Finset.sum_le_sum fun x hx ↦ hvol_ratio x hx
      _ = C_ov * ∑ x ∈ Sz, μ.real (Metric.ball x (1 / 4)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_ov * μ.real (Metric.ball z (5 / 4)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hz_pos : 0 < μ.real (Metric.ball z (5 / 4)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ z (by norm_num)).ne' measure_ball_lt_top.ne
  exact le_of_mul_le_mul_right hmul_le hz_pos

end OverlapBound

section GlobalSobolevInequality

private theorem sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg ht
    calc f a ^ p + ∑ i ∈ t, f i ^ p
        ≤ f a ^ p + (∑ i ∈ t, f i) ^ p := add_le_add_right (ih ht) _
      _ ≤ (f a + ∑ i ∈ t, f i) ^ p := Real.add_rpow_le_rpow_add ha hsum hp

/-- Single unit-ball critical Sobolev inequality with uniform volume lower bound `c₀ > 0`. -/
private theorem smoothCompact_ball_sobolev_rpow_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hvol : ∀ x : M, ENNReal.ofReal c₀ ≤ riemannianVolume I M (Metric.ball x 1))
    (x : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_supp : tsupport f ⊆ Metric.ball x 1) :
    ∫ y in Metric.ball x 1, |f y| ^ sobolevCriticalExp (Module.finrank ℝ E)
        ∂riemannianVolume I M ≤
      (Real.exp (saloffCosteExpConst (Module.finrank ℝ E) * (1 + Real.sqrt κ)) *
          c₀ ^ (-(2 / (Module.finrank ℝ E : ℝ)))) ^
          ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) *
        (∫ y in Metric.ball x 1, ‖mgradient I f y‖ ^ 2 ∂riemannianVolume I M +
          ∫ y in Metric.ball x 1, f y ^ 2 ∂riemannianVolume I M) ^
          ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  let n := Module.finrank ℝ E
  let μ := riemannianVolume I M
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 2)
  let A : ℝ := Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ)) * c₀ ^ (-(2 / (n : ℝ)))
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hp_pos : 0 < p := div_pos (by linarith) hn2_pos
  have hA_pos : 0 < A := by positivity
  have hsc := saloffCoste_sobolev_ball_three_le hdim hκ hRic x zero_lt_one hf hf_supp
  simp only [mul_one, one_pow, Real.one_rpow, one_mul] at hsc
  let E_x : ℝ :=
    ∫ y in Metric.ball x 1, ‖mgradient I f y‖ ^ 2 ∂μ + ∫ y in Metric.ball x 1, f y ^ 2 ∂μ
  have hE_nn : 0 ≤ E_x :=
    add_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hc₀_le : c₀ ≤ μ.real (Metric.ball x 1) := by
    rw [Measure.real_def, ← ENNReal.toReal_ofReal hc₀.le]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (hvol x)
  have hV_le : (μ.real (Metric.ball x 1)) ^ (-(2 / (n : ℝ))) ≤ c₀ ^ (-(2 / (n : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hc₀ hc₀_le (neg_nonpos.mpr (by positivity))
  have hpow_le : (∫ y in Metric.ball x 1, |f y| ^ sobolevCriticalExp n ∂μ) ^ p⁻¹ ≤ A * E_x := by
    rw [sobolevCriticalExp_def]
    have hp_inv : ((n : ℝ) - 2) / (n : ℝ) = p⁻¹ := by dsimp only [p]; rw [inv_div]
    rw [← hp_inv]
    exact hsc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV_le (Real.exp_pos _).le) hE_nn)
  have hI_nn : 0 ≤ ∫ y in Metric.ball x 1, |f y| ^ sobolevCriticalExp n ∂μ :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc ∫ y in Metric.ball x 1, |f y| ^ sobolevCriticalExp n ∂μ
      = ((∫ y in Metric.ball x 1, |f y| ^ sobolevCriticalExp n ∂μ) ^ p⁻¹) ^ p := by
        rw [← Real.rpow_mul hI_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    _ ≤ (A * E_x) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hpow_le hp_pos.le
    _ = A ^ p * E_x ^ p := Real.mul_rpow hA_pos.le hE_nn

private theorem sq_add_le_two_mul_sq_add (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Pointwise cutoff energy bound for `(η · u)` when `0 ≤ η ≤ 1` and `‖∇η‖ ≤ 8`. -/
private theorem smoothCompact_cut_energy_pointwise_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {η u : M → ℝ} (hη_sm : MDifferentiable I 𝓘(ℝ) η) (hu_sm : MDifferentiable I 𝓘(ℝ) u)
    (hη_01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hη_grad : ∀ y, ‖mgradient I η y‖ ≤ 8) (y : M) :
    ‖mgradient I (fun z ↦ η z * u z) y‖ ^ 2 + (η y * u y) ^ 2 ≤
      2 * ‖mgradient I u y‖ ^ 2 + 129 * u y ^ 2 := by
  have hm := mgradient_mul hη_sm hu_sm
  have hgrad_xy : mgradient I (fun z ↦ η z * u z) y =
      η y • mgradient I u y + u y • mgradient I η y := by
    change mgradient I (η * u) y = _
    rw [hm]
  have hgrad_norm : ‖mgradient I (fun z ↦ η z * u z) y‖ ^ 2 ≤
      2 * ‖η y • mgradient I u y‖ ^ 2 + 2 * ‖u y • mgradient I η y‖ ^ 2 := by
    rw [hgrad_xy]
    have htri := norm_add_le (η y • mgradient I u y) (u y • mgradient I η y)
    have hsq := sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr htri
    exact hsq.trans (sq_add_le_two_mul_sq_add _ _)
  have hη_sq : (η y) ^ 2 ≤ 1 := by
    have h01 := hη_01 y
    nlinarith
  have hη_g_sq : ‖mgradient I η y‖ ^ 2 ≤ 64 := by
    have hg8 := hη_grad y
    nlinarith [norm_nonneg (mgradient I η y)]
  have h1 : ‖η y • mgradient I u y‖ ^ 2 ≤ ‖mgradient I u y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) hη_sq
  have h2 : ‖u y • mgradient I η y‖ ^ 2 ≤ 64 * u y ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left hη_g_sq (sq_nonneg _) |>.trans_eq (mul_comm _ _)
  have h3 : (η y * u y) ^ 2 ≤ u y ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hη_sq
  linarith

/-- Single-ball cutoff energy integral bound. -/
private theorem smoothCompact_cut_energy_ball_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) {η : M → ℝ} (hη_sm : ContMDiff I 𝓘(ℝ) ∞ η) (hη_comp : HasCompactSupport η)
    (hη_01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) (hη_grad : ∀ y, ‖mgradient I η y‖ ≤ 8)
    (u : SmoothCompactFun I M)
    (hg_int : Integrable (fun y ↦ 2 * ‖mgradient I (u : M → ℝ) y‖ ^ 2 + 129 * u y ^ 2)
      (riemannianVolume I M)) :
    ∫ y in Metric.ball x 1, ‖mgradient I (fun z ↦ η z * u z) y‖ ^ 2 ∂riemannianVolume I M +
        ∫ y in Metric.ball x 1, (η y * u y) ^ 2 ∂riemannianVolume I M ≤
      ∫ y, (Metric.ball x 1).indicator
        (fun z ↦ 2 * ‖mgradient I (u : M → ℝ) z‖ ^ 2 + 129 * u z ^ 2) y
        ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  let fx : M → ℝ := fun y ↦ η y * u y
  have hfx_sm : ContMDiff I 𝓘(ℝ) ∞ fx := hη_sm.mul u.contMDiff
  have hfx_comp : HasCompactSupport fx := hη_comp.mul_right
  have hgrad_f_int : Integrable (fun y ↦ ‖mgradient I fx y‖ ^ 2) μ := by
    have hc := continuous_norm_sq_mgradient (hfx_sm.of_le (by simp))
    have hs : HasCompactSupport (fun y ↦ ‖mgradient I fx y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using
        hfx_comp.inner_mgradient (I := I) (mgradient I fx)
    exact hc.integrable_of_hasCompactSupport hs
  have hf_sq_int : Integrable (fun y ↦ fx y ^ 2) μ :=
    (hfx_sm.continuous.pow 2).integrable_of_hasCompactSupport
      (hfx_comp.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  change ∫ y in Metric.ball x 1, ‖mgradient I fx y‖ ^ 2 ∂μ +
      ∫ y in Metric.ball x 1, fx y ^ 2 ∂μ ≤
    ∫ y, (Metric.ball x 1).indicator
      (fun z ↦ 2 * ‖mgradient I (u : M → ℝ) z‖ ^ 2 + 129 * u z ^ 2) y ∂μ
  rw [← integral_add hgrad_f_int.integrableOn hf_sq_int.integrableOn,
    integral_indicator Metric.isOpen_ball.measurableSet]
  refine setIntegral_mono_on (hgrad_f_int.add hf_sq_int).integrableOn
    hg_int.integrableOn Metric.isOpen_ball.measurableSet fun y _ ↦
      smoothCompact_cut_energy_pointwise_le (hη_sm.mdifferentiable (by simp))
        (u.contMDiff.mdifferentiable (by simp)) hη_01 hη_grad y

/-- Overlap-weighted sum of local cutoff energies bounded by `B * ‖ofSmoothCompact u‖ ^ 2`. -/
private theorem smoothCompact_sum_energy_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {V : M → ℝ} [hV : IsAdmissiblePotential I M V]
    {v₀ : ℝ} (hv₀_pos : 0 < v₀) (hv₀_lb : ∀ᵐ x ∂riemannianVolume I M, v₀ ≤ V x)
    {S : Finset M} (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 2 : ℝ) ≤ dist x y)
    (η : M → M → ℝ) (hη_sm : ∀ x, ContMDiff I 𝓘(ℝ) ∞ (η x))
    (hη_comp : ∀ x, HasCompactSupport (η x))
    (hη_01 : ∀ x y, 0 ≤ η x y ∧ η x y ≤ 1)
    (hη_grad : ∀ x y, ‖mgradient I (η x) y‖ ≤ 8) (u : SmoothCompactFun I M) :
    ∑ x ∈ S, (∫ y in Metric.ball x 1,
          ‖mgradient I (fun z ↦ η x z * u z) y‖ ^ 2 ∂riemannianVolume I M +
        ∫ y in Metric.ball x 1, (η x y * u y) ^ 2 ∂riemannianVolume I M) ≤
      (9 ^ Module.finrank ℝ E *
          Real.exp ((9 / 4 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ)) *
        (2 + 129 * v₀⁻¹) * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
  classical
  let μ := riemannianVolume I M
  let N_ov : ℝ := 9 ^ Module.finrank ℝ E *
    Real.exp ((9 / 4 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ)
  have hN_pos : 0 < N_ov := by positivity
  let g : M → ℝ := fun y ↦ 2 * ‖mgradient I (u : M → ℝ) y‖ ^ 2 + 129 * u y ^ 2
  have hgrad_u_int : Integrable (fun y ↦ ‖mgradient I (u : M → ℝ) y‖ ^ 2) μ := by
    have hc := continuous_norm_sq_mgradient (u.contMDiff.of_le (by simp))
    have hs : HasCompactSupport (fun y ↦ ‖mgradient I (u : M → ℝ) y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using
        u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (u : M → ℝ))
    exact hc.integrable_of_hasCompactSupport hs
  have hu_sq_int : Integrable (fun y ↦ u y ^ 2) μ :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hg_int : Integrable g μ := (hgrad_u_int.const_mul 2).add (hu_sq_int.const_mul 129)
  have hsum_ind : ∑ x ∈ S, ∫ y, (Metric.ball x 1).indicator g y ∂μ ≤ N_ov * ∫ y, g y ∂μ := by
    calc ∑ x ∈ S, ∫ y, (Metric.ball x 1).indicator g y ∂μ
        = ∫ y, (∑ x ∈ S, (Metric.ball x 1).indicator g y) ∂μ :=
          (integral_finsetSum S (f := fun x y ↦ (Metric.ball x 1).indicator g y) fun x _ ↦
            hg_int.indicator Metric.isOpen_ball.measurableSet).symm
      _ ≤ ∫ y, N_ov * g y ∂μ := by
          refine integral_mono
            (integrable_finsetSum S (f := fun x y ↦ (Metric.ball x 1).indicator g y) fun x _ ↦
              hg_int.indicator Metric.isOpen_ball.measurableSet)
            (hg_int.const_mul N_ov) fun y ↦ ?_
          have hcard_eq : ∑ x ∈ S, (Metric.ball x 1).indicator g y =
              ((S.filter (fun x ↦ y ∈ Metric.ball x 1)).card : ℝ) * g y := by
            simp only [Set.indicator_apply]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          rw [hcard_eq]
          exact mul_le_mul_of_nonneg_right
            (card_filter_ball_one_le_of_halfSeparated (by omega) hκ hRic hS_sep y)
            (by dsimp only [g]; positivity)
      _ = N_ov * ∫ y, g y ∂μ := integral_const_mul _ _
  have hgrad_le : ∫ y, ‖mgradient I (u : M → ℝ) y‖ ^ 2 ∂μ ≤ ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
    rw [norm_ofSmoothCompact_sq u]
    exact le_add_of_nonneg_right (integral_nonneg_of_ae
      ((hV.ae_nonneg).mono fun _ hVx ↦ mul_nonneg hVx (sq_nonneg _)))
  have hu_sq_le : ∫ y, u y ^ 2 ∂μ ≤ v₀⁻¹ * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
    have hin : ∫ y, u y ^ 2 ∂μ = ‖toL2 (V := V) (ofSmoothCompact u)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_toL2_ofSmoothCompact]
      dsimp only [μ]
      simp only [sq]
    rw [hin, inv_mul_eq_div, le_div_iff₀ hv₀_pos, mul_comm]
    exact mul_norm_toL2_sq_le hv₀_lb (ofSmoothCompact (V := V) u)
  have hg_int_le : ∫ y, g y ∂μ ≤ (2 + 129 * v₀⁻¹) * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
    dsimp only [g]
    rw [integral_add (hgrad_u_int.const_mul 2) (hu_sq_int.const_mul 129),
      integral_const_mul, integral_const_mul]
    nlinarith
  calc ∑ x ∈ S, (∫ y in Metric.ball x 1, ‖mgradient I (fun z ↦ η x z * u z) y‖ ^ 2 ∂μ +
          ∫ y in Metric.ball x 1, (η x y * u y) ^ 2 ∂μ)
      ≤ ∑ x ∈ S, ∫ y, (Metric.ball x 1).indicator g y ∂μ :=
        Finset.sum_le_sum fun x _ ↦
          smoothCompact_cut_energy_ball_le x (hη_sm x) (hη_comp x) (hη_01 x) (hη_grad x) u hg_int
    _ ≤ N_ov * ∫ y, g y ∂μ := hsum_ind
    _ ≤ N_ov * ((2 + 129 * v₀⁻¹) * ‖ofSmoothCompact (V := V) u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hg_int_le hN_pos.le
    _ = N_ov * (2 + 129 * v₀⁻¹) * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by ring

/-- Pointwise and integral domination of `|u| ^ q` by unit-ball cutoffs over a `3/4`-ball net. -/
private theorem smoothCompact_rpow_integral_le_sum_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {q : ℝ} (hq_pos : 0 < q) (u : SmoothCompactFun I M) (S : Finset M)
    (hS_cov : tsupport (u : M → ℝ) ⊆ ⋃ x ∈ S, Metric.ball x (3 / 4))
    (η : M → M → ℝ) (hη_smooth : ∀ x, ContMDiff I 𝓘(ℝ) ∞ (η x))
    (hη_comp : ∀ x, HasCompactSupport (η x))
    (hη_one : ∀ x y, y ∈ Metric.closedBall x (3 / 4) → η x y = 1)
    (hη_supp : ∀ x, tsupport (η x) ⊆ Metric.ball x 1) :
    ∫ y, |u y| ^ q ∂riemannianVolume I M ≤
      ∑ x ∈ S, ∫ y in Metric.ball x 1, |η x y * u y| ^ q ∂riemannianVolume I M := by
  let μ := riemannianVolume I M
  let f : M → M → ℝ := fun x y ↦ η x y * u y
  have hf_smooth : ∀ x : M, ContMDiff I 𝓘(ℝ) ∞ (f x) := fun x ↦ (hη_smooth x).mul u.contMDiff
  have hf_supp : ∀ x : M, tsupport (f x) ⊆ Metric.ball x 1 := fun x ↦
    (tsupport_mul_subset_left (f := η x) (g := (u : M → ℝ))).trans (hη_supp x)
  have h_pt_dom : ∀ y : M, |u y| ^ q ≤ ∑ x ∈ S, |f x y| ^ q := fun y ↦ by
    by_cases hy : y ∈ tsupport (u : M → ℝ)
    · obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp (hS_cov hy)
      have hfx : f x y = u y := by
        dsimp only [f]
        rw [hη_one x y (Metric.ball_subset_closedBall hxy), one_mul]
      rw [← hfx]
      exact Finset.single_le_sum (f := fun x ↦ |f x y| ^ q)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hxS
    · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hu0, abs_zero, Real.zero_rpow hq_pos.ne']
      exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hu_q_int : Integrable (fun y ↦ |u y| ^ q) μ :=
    (u.continuous.abs.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ q)
        (by simp [Real.zero_rpow hq_pos.ne']))
  have hf_q_int : ∀ x : M, Integrable (fun y ↦ |f x y| ^ q) μ := fun x ↦
    ((hf_smooth x).continuous.abs.rpow_const
      fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
      (((hη_comp x).mul_right).comp_left (g := fun t : ℝ ↦ |t| ^ q)
        (by simp [Real.zero_rpow hq_pos.ne']))
  calc ∫ y, |u y| ^ q ∂μ
      ≤ ∫ y, (∑ x ∈ S, |f x y| ^ q) ∂μ :=
        integral_mono hu_q_int
          (integrable_finsetSum S (f := fun x y ↦ |f x y| ^ q) fun x _ ↦ hf_q_int x) h_pt_dom
    _ = ∑ x ∈ S, ∫ y, |f x y| ^ q ∂μ :=
        integral_finsetSum S (f := fun x y ↦ |f x y| ^ q) fun x _ ↦ hf_q_int x
    _ = ∑ x ∈ S, ∫ y in Metric.ball x 1, |f x y| ^ q ∂μ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
        have hy_ts : y ∉ tsupport (f x) := fun h ↦ hy (hf_supp x h)
        rw [image_eq_zero_of_notMem_tsupport hy_ts, abs_zero, Real.zero_rpow hq_pos.ne']

private theorem rpow_mul_sq_rpow_div_two_eq {a b p w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hw : 0 ≤ w) :
    ((a * b) ^ p * (w ^ 2) ^ p) ^ (1 / (2 * p)) = Real.sqrt (a * b) * w := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  rw [Real.mul_rpow (Real.rpow_nonneg hab _) (Real.rpow_nonneg (sq_nonneg _) _),
    ← Real.rpow_mul hab, ← Real.rpow_mul (sq_nonneg _),
    show p * (1 / (2 * p)) = (1 / 2 : ℝ) by field_simp,
    ← Real.sqrt_eq_rpow (a * b), ← Real.sqrt_eq_rpow, Real.sqrt_sq hw]

/-- Global critical Sobolev inequality on `SmoothCompactFun I M` under `Ric ≥ -(n - 1) κ g`
and uniform unit-ball volume lower bound `c₀ > 0`, with respect to `ofSmoothCompact (V := V) u`. -/
theorem exists_eLpNorm_sobolevCritical_smoothCompact_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hvol : ∀ x : M, ENNReal.ofReal c₀ ≤ riemannianVolume I M (Metric.ball x 1))
    {V : M → ℝ} [hV : IsAdmissiblePotential I M V] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SmoothCompactFun I M,
      (∫ x, |u x| ^ sobolevCriticalExp (Module.finrank ℝ E) ∂riemannianVolume I M) ^
          (1 / sobolevCriticalExp (Module.finrank ℝ E)) ≤
        C * ‖ofSmoothCompact (V := V) u‖ := by
  let n := Module.finrank ℝ E
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 2)
  let q : ℝ := 2 * p
  let μ := riemannianVolume I M
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hp_ge1 : 1 ≤ p := (one_le_div hn2_pos).mpr (by linarith)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge1
  have hq_def : sobolevCriticalExp n = q := by
    rw [sobolevCriticalExp_def]; dsimp only [q, p]; ring
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨v₀, hv₀_pos, hv₀_lb⟩ := hV.exists_lower_bound
  let A : ℝ := Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ)) * c₀ ^ (-(2 / (n : ℝ)))
  let N_ov : ℝ := 9 ^ n * Real.exp ((9 / 4 : ℝ) * ((n : ℝ) - 1) * Real.sqrt κ)
  let B : ℝ := N_ov * (2 + 129 * v₀⁻¹)
  let C : ℝ := Real.sqrt (A * B)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  refine ⟨C, Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos), fun u ↦ ?_⟩
  rw [show sobolevCriticalExp (Module.finrank ℝ E) = q from hq_def]
  obtain ⟨S, hS_sep, hS_cov⟩ :=
    exists_finite_halfSeparated_net_of_isCompact u.hasCompactSupport.isCompact
  choose η hη_smooth hη_comp hη_01 hη_one hη_supp hη_grad using
    fun x : M ↦ exists_smooth_radial_bump_ball (I := I) x (r₁ := 3 / 4) (r₂ := 1) (by norm_num)
  have hη_grad8 : ∀ x y : M, ‖mgradient I (η x) y‖ ≤ 8 := fun x y ↦ by
    simpa [show (2 : ℝ) / (1 - 3 / 4) = 8 by norm_num] using hη_grad x y
  let E_ball : M → ℝ := fun x ↦
    ∫ y in Metric.ball x 1, ‖mgradient I (fun z ↦ η x z * u z) y‖ ^ 2 ∂μ +
      ∫ y in Metric.ball x 1, (η x y * u y) ^ 2 ∂μ
  have hE_nn : ∀ x : M, 0 ≤ E_ball x := fun x ↦
    add_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
  have hint_dom := smoothCompact_rpow_integral_le_sum_ball hq_pos u S hS_cov η hη_smooth hη_comp
    hη_one hη_supp
  have hball_le : ∀ x : M,
      ∫ y in Metric.ball x 1, |η x y * u y| ^ q ∂μ ≤ A ^ p * E_ball x ^ p := fun x ↦ by
    rw [← hq_def]
    exact smoothCompact_ball_sobolev_rpow_le hdim hκ hRic hc₀ hvol x
      (((hη_smooth x).mul u.contMDiff).of_le (by simp))
      ((tsupport_mul_subset_left (f := η x) (g := (u : M → ℝ))).trans (hη_supp x))
  have hsum_q_le : ∫ y, |u y| ^ q ∂μ ≤ A ^ p * (∑ x ∈ S, E_ball x) ^ p := by
    calc ∫ y, |u y| ^ q ∂μ
        ≤ ∑ x ∈ S, ∫ y in Metric.ball x 1, |η x y * u y| ^ q ∂μ := hint_dom
      _ ≤ ∑ x ∈ S, A ^ p * E_ball x ^ p := Finset.sum_le_sum fun x _ ↦ hball_le x
      _ = A ^ p * ∑ x ∈ S, E_ball x ^ p := (Finset.mul_sum _ _ _).symm
      _ ≤ A ^ p * (∑ x ∈ S, E_ball x) ^ p :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_le_rpow_sum_of_one_le S (fun x _ ↦ hE_nn x) hp_ge1)
            (Real.rpow_nonneg hA_pos.le _)
  have hsum_E_norm : ∑ x ∈ S, E_ball x ≤ B * ‖ofSmoothCompact (V := V) u‖ ^ 2 :=
    smoothCompact_sum_energy_le hdim hκ hRic hv₀_pos hv₀_lb hS_sep η hη_smooth hη_comp hη_01
      hη_grad8 u
  have hfinal_q : ∫ y, |u y| ^ q ∂μ ≤ (A * B) ^ p * (‖ofSmoothCompact (V := V) u‖ ^ 2) ^ p := by
    calc ∫ y, |u y| ^ q ∂μ
        ≤ A ^ p * (∑ x ∈ S, E_ball x) ^ p := hsum_q_le
      _ ≤ A ^ p * (B * ‖ofSmoothCompact (V := V) u‖ ^ 2) ^ p :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ hE_nn x) hsum_E_norm hp_pos.le)
            (Real.rpow_nonneg hA_pos.le _)
      _ = (A * B) ^ p * (‖ofSmoothCompact (V := V) u‖ ^ 2) ^ p := by
          rw [Real.mul_rpow hB_pos.le (sq_nonneg _), ← mul_assoc,
            ← Real.mul_rpow hA_pos.le hB_pos.le]
  have hpow : (∫ y, |u y| ^ q ∂μ) ^ (1 / q) ≤
      ((A * B) ^ p * (‖ofSmoothCompact (V := V) u‖ ^ 2) ^ p) ^ (1 / q) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hfinal_q (by positivity)
  exact hpow.trans_eq (rpow_mul_sq_rpow_div_two_eq hA_pos.le hB_pos.le hp_pos (norm_nonneg _))

end GlobalSobolevInequality

section CriticalEmbeddingCLM

private def smoothCompactToLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] {q : ℝ} (V : M → ℝ) :
    PreWeightedSobolevH1 I M V →ₗ[ℝ] Lp ℝ (ENNReal.ofReal q) μ where
  toFun u :=
    let u₀ := PreWeightedSobolevH1.ofPre u
    (u₀.continuous.memLp_of_hasCompactSupport u₀.hasCompactSupport).toLp _
  map_add' u v := Lp.ext (by
    let u₀ := PreWeightedSobolevH1.ofPre u
    let v₀ := PreWeightedSobolevH1.ofPre v
    let uv₀ := PreWeightedSobolevH1.ofPre (u + v)
    have hu := u₀.continuous.memLp_of_hasCompactSupport u₀.hasCompactSupport (p := ENNReal.ofReal q)
      (μ := μ)
    have hv := v₀.continuous.memLp_of_hasCompactSupport v₀.hasCompactSupport (p := ENNReal.ofReal q)
      (μ := μ)
    have huv := uv₀.continuous.memLp_of_hasCompactSupport uv₀.hasCompactSupport
      (p := ENNReal.ofReal q) (μ := μ)
    filter_upwards [huv.coeFn_toLp, Lp.coeFn_add (hu.toLp _) (hv.toLp _), hu.coeFn_toLp,
      hv.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    change (PreWeightedSobolevH1.ofPre (u + v) : SmoothCompactFun I M) x = u₀ x + v₀ x
    rw [map_add, SmoothCompactFun.coe_add, Pi.add_apply])
  map_smul' c u := Lp.ext (by
    let u₀ := PreWeightedSobolevH1.ofPre u
    let cu₀ := PreWeightedSobolevH1.ofPre (c • u)
    have hu := u₀.continuous.memLp_of_hasCompactSupport u₀.hasCompactSupport (p := ENNReal.ofReal q)
      (μ := μ)
    have hcu := cu₀.continuous.memLp_of_hasCompactSupport cu₀.hasCompactSupport
      (p := ENNReal.ofReal q) (μ := μ)
    filter_upwards [hcu.coeFn_toLp, Lp.coeFn_smul c (hu.toLp _), hu.coeFn_toLp] with x h1 h2 h3
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    change (PreWeightedSobolevH1.ofPre (c • u) : SmoothCompactFun I M) x = c • u₀ x
    rw [map_smul, SmoothCompactFun.coe_smul, Pi.smul_apply])

private theorem smoothCompactToLp_toPre_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] {q : ℝ} (V : M → ℝ)
    (u : SmoothCompactFun I M) :
    (smoothCompactToLp μ (q := q) V (PreWeightedSobolevH1.toPre u) : M → ℝ) =ᵐ[μ] (u : M → ℝ) := by
  let u₀ := PreWeightedSobolevH1.ofPre (PreWeightedSobolevH1.toPre (V := V) u)
  have hu₀ := u₀.continuous.memLp_of_hasCompactSupport u₀.hasCompactSupport (p := ENNReal.ofReal q)
    (μ := μ)
  filter_upwards [hu₀.coeFn_toLp] with x hx
  change (hu₀.toLp _ : M → ℝ) x = u x
  rw [hx]
  dsimp only [u₀]
  rw [PreWeightedSobolevH1.ofPre_toPre]

private theorem norm_smoothCompactToLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] {q : ℝ} (hq : 0 < q) (V : M → ℝ)
    (u : SmoothCompactFun I M) :
    ‖smoothCompactToLp μ (q := q) V (PreWeightedSobolevH1.toPre u)‖ =
      (∫ x, |u x| ^ q ∂μ) ^ (1 / q) := by
  have hmem := u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
    (p := ENNReal.ofReal q) (μ := μ)
  have h_eq : smoothCompactToLp μ (q := q) V (PreWeightedSobolevH1.toPre u) = hmem.toLp _ :=
    Lp.ext ((smoothCompactToLp_toPre_ae μ V u).trans hmem.coeFn_toLp.symm)
  rw [h_eq, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top (u.continuous.aestronglyMeasurable), ENNReal.toReal_ofReal hq.le]
  have hint_u : Integrable (fun x ↦ |u x| ^ q) μ :=
    (u.continuous.abs.rpow_const fun _ ↦ Or.inr hq.le).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun t : ℝ ↦ |t| ^ q) (by simp [Real.zero_rpow hq.ne']))
  have hlint : ∫⁻ x, ‖u x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x, |u x| ^ q ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]

private theorem ae_eq_toL2_of_continuous_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {V : M → ℝ}
    [IsAdmissiblePotential I M V] {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (T : WeightedSobolevH1 I M V →L[ℝ] Lp ℝ (ENNReal.ofReal q) (riemannianVolume I M))
    (hT_sc : ∀ u : SmoothCompactFun I M,
      (T (ofSmoothCompact (V := V) u) : M → ℝ) =ᵐ[riemannianVolume I M] (u : M → ℝ))
    (w : WeightedSobolevH1 I M V) :
    (T w : M → ℝ) =ᵐ[riemannianVolume I M] toL2 w := by
  let μ := riemannianVolume I M
  have hmem : w ∈ closure (Set.range (ofSmoothCompact (I := I) (M := M) (V := V))) := by
    rw [denseRange_ofSmoothCompact.closure_eq]; exact Set.mem_univ w
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose s hs_eq using hf
  have hs : Tendsto (fun k ↦ ofSmoothCompact (V := V) (s k)) atTop (𝓝 w) := by
    simpa only [hs_eq] using hlim
  have hT_lim : Tendsto (fun k ↦ T (ofSmoothCompact (V := V) (s k))) atTop (𝓝 (T w)) :=
    (T.continuous.tendsto w).comp hs
  have hL2_lim : Tendsto (fun k ↦ toL2 (V := V) (ofSmoothCompact (V := V) (s k))) atTop
      (𝓝 (toL2 w)) := (toL2.continuous.tendsto w).comp hs
  have hTm : TendstoInMeasure μ (fun k ↦ ⇑(T (ofSmoothCompact (V := V) (s k)))) atTop ⇑(T w) :=
    tendstoInMeasure_of_tendsto_Lp hT_lim
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := hTm.exists_seq_tendsto_ae
  have hL2m : TendstoInMeasure μ
      (fun j ↦ ⇑(toL2 (V := V) (ofSmoothCompact (V := V) (s (ns₁ j))))) atTop ⇑(toL2 w) :=
    tendstoInMeasure_of_tendsto_Lp (hL2_lim.comp hns₁_mono.tendsto_atTop)
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := hL2m.exists_seq_tendsto_ae
  have hT_ae_sub : ∀ᵐ x ∂μ,
      Tendsto (fun j ↦ T (ofSmoothCompact (V := V) (s (ns₁ (ns₂ j)))) x) atTop (𝓝 (T w x)) :=
    hns₁_ae.mono fun x hx ↦ hx.comp hns₂_mono.tendsto_atTop
  have h_all_eq : ∀ᵐ x ∂μ, ∀ j : ℕ,
      T (ofSmoothCompact (V := V) (s (ns₁ (ns₂ j)))) x =
        toL2 (V := V) (ofSmoothCompact (V := V) (s (ns₁ (ns₂ j)))) x :=
    ae_all_iff.mpr fun j ↦
      (hT_sc (s (ns₁ (ns₂ j)))).trans (toL2_ofSmoothCompact_ae (V := V) (s (ns₁ (ns₂ j)))).symm
  filter_upwards [hT_ae_sub, hns₂_ae, h_all_eq] with x hxT hxL2 hxeq
  have hxT' : Tendsto (fun j ↦ toL2 (V := V) (ofSmoothCompact (V := V) (s (ns₁ (ns₂ j)))) x)
      atTop (𝓝 (T w x)) := hxT.congr fun j ↦ hxeq j
  exact tendsto_nhds_unique hxT' hxL2

/-- **Hebey global critical Sobolev embedding** `H¹_V(M) →L[ℝ] L^{2*}(M, dV)` on a complete,
boundaryless, smooth, Lindelöf Riemannian `n`-manifold (`n ≥ 3`) with Ricci curvature bounded
below, uniform positive unit-ball volume, and an admissible potential `V`. -/
theorem exists_clm_weightedSobolevH1_sobolevCritical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (hRic : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hvol : ∀ x : M, ENNReal.ofReal c₀ ≤ riemannianVolume I M (Metric.ball x 1))
    {V : M → ℝ} [IsAdmissiblePotential I M V] :
    let _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp (Module.finrank ℝ E))) :=
      fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by omega)).le
    ∃ T : WeightedSobolevH1 I M V →L[ℝ]
        Lp ℝ (ENNReal.ofReal (sobolevCriticalExp (Module.finrank ℝ E))) (riemannianVolume I M),
      ∀ w : WeightedSobolevH1 I M V, (T w : M → ℝ) =ᵐ[riemannianVolume I M] toL2 w := by
  intro _
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let n := Module.finrank ℝ E
  have hq_pos : 0 < sobolevCriticalExp n :=
    zero_lt_two.trans (two_lt_sobolevCriticalExp (by omega))
  obtain ⟨K, hK_nn, hK_ric⟩ := hRic
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  let κ : ℝ := K / ((n : ℝ) - 1)
  have hκ_nn : 0 ≤ κ := div_nonneg hK_nn hn1_pos.le
  have hRic_κ : ∀ (x : M) (w : TangentSpace I x),
      -(((n : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w :=
    fun x w ↦ by
      dsimp only [κ]
      rw [mul_div_cancel₀ K hn1_pos.ne']
      exact hK_ric x w
  obtain ⟨C, _, hC_le⟩ := exists_eLpNorm_sobolevCritical_smoothCompact_le
    hdim hκ_nn hRic_κ hc₀ hvol (V := V)
  let preT : PreWeightedSobolevH1 I M V →L[ℝ]
      Lp ℝ (ENNReal.ofReal (sobolevCriticalExp n)) (riemannianVolume I M) :=
    (smoothCompactToLp (riemannianVolume I M) (q := sobolevCriticalExp n) V).mkContinuous
      C fun u ↦ by
        obtain ⟨u, rfl⟩ := PreWeightedSobolevH1.toPre.surjective u
        rw [norm_smoothCompactToLp (riemannianVolume I M) hq_pos V u]
        have hnorm : ‖ofSmoothCompact (V := V) u‖ = ‖PreWeightedSobolevH1.toPre (V := V) u‖ := by
          rw [ofSmoothCompact_apply, UniformSpace.Completion.norm_coe]
        rw [← hnorm]
        exact hC_le u
  refine ⟨preT.fromCompletion, ae_eq_toL2_of_continuous_ext preT.fromCompletion fun u ↦ ?_⟩
  rw [ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  dsimp only [preT]
  rw [LinearMap.mkContinuous_apply]
  exact smoothCompactToLp_toPre_ae (riemannianVolume I M) V u

end CriticalEmbeddingCLM

section EuclideanWitness

private theorem riemannianVolume_innerProductSpace_eq_volume
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)] :
    riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) := by
  symm
  refine eq_riemannianVolume_iff.2 fun α ↦ ?_
  have hsource : (chartAt F α).source = Set.univ := rfl
  rw [hsource, Measure.restrict_univ]
  have hmap := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, F)) (M := F) α
    (ContinuousLinearEquiv.refl ℝ F) (fun _ _ ↦ by
      simp only [ContinuousLinearEquiv.coe_refl', id_eq, TangentBundle.symmL_model_space]
      rfl)
  ext s hs
  have hm_eq : ‹MeasurableSpace F› = extChartAtMeasurableSpaceE (E := F) :=
    BorelSpace.measurable_eq.trans extChartAtBorelSpaceE.measurable_eq.symm
  have hmeas : @Measurable F F extChartAtMeasurableSpaceE _ (ContinuousLinearEquiv.refl ℝ F) := by
    change @Measurable F F extChartAtMeasurableSpaceE _ id
    rw [hm_eq]
    exact measurable_id
  have hmap_s := congrArg (fun ν : Measure F ↦ ν s) hmap
  rw [Measure.map_apply hmeas hs, ContinuousLinearEquiv.coe_refl', preimage_id] at hmap_s
  rw [chartRiemannianVolume_apply α hs]
  have himage : extChartAt 𝓘(ℝ, F) α '' (s ∩ (extChartAt 𝓘(ℝ, F) α).source) = s := by simp
  rw [himage]
  have hgram : ∀ x : F, Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α x =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) α α := fun _ ↦ by
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL,
      TangentBundle.symmL_model_space]
    rfl
  have hconst : ∀ y ∈ s,
      ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α ((extChartAt 𝓘(ℝ, F) α).symm y)) =
        ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α) := fun _ _ ↦ by
    rw [chartVolumeDensity_def, chartVolumeDensity_def, hgram]
  have hs' : @MeasurableSet F extChartAtMeasurableSpaceE s := hm_eq ▸ hs
  rw [setLIntegral_congr_fun hs' hconst, setLIntegral_const, hmap_s, smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  have hpos : 0 < chartVolumeDensity (I := 𝓘(ℝ, F)) α α :=
    chartVolumeDensity_pos α (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace 𝓘(ℝ, F)) α)
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hpos.le,
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- Non-vacuity witness instantiating `exists_clm_weightedSobolevH1_sobolevCritical` on
`EuclideanSpace ℝ (Fin 3)` with constant potential `V ≡ 1`. -/
theorem hebey_weightedSobolevH1_embedCritical_witness_euclidean_three :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace 𝓘(ℝ, E₃) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E₃)) (n := ∞)
    let _ : IsAdmissiblePotential 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) :=
      IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
    let _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp (Module.finrank ℝ E₃))) :=
      fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by simp [E₃])).le
    ∃ T : WeightedSobolevH1 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)) →L[ℝ]
        Lp ℝ (ENNReal.ofReal (sobolevCriticalExp (Module.finrank ℝ E₃)))
          (riemannianVolume 𝓘(ℝ, E₃) E₃),
      ∀ w : WeightedSobolevH1 𝓘(ℝ, E₃) E₃ (fun _ ↦ (1 : ℝ)),
        (T w : E₃ → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E₃) E₃] toL2 w := by
  intro E₃ _ _ _
  have hdim : 3 ≤ Module.finrank ℝ E₃ := by simp [E₃]
  have hRic : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E₃) (v : TangentSpace 𝓘(ℝ, E₃) x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection 𝓘(ℝ, E₃) E₃).ricciTensor x v v :=
    ⟨0, le_rfl, fun x v ↦ by
      rw [ricciTensor_leviCivitaConnection_model_space x]; simp⟩
  have hpos : 0 < (volume : Measure E₃) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt : (volume : Measure E₃) (Metric.ball 0 1) < ⊤ := measure_ball_lt_top
  let c₀ : ℝ := ((volume : Measure E₃) (Metric.ball 0 1)).toReal
  have hc₀ : 0 < c₀ := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hvol : ∀ x : E₃, ENNReal.ofReal c₀ ≤ riemannianVolume 𝓘(ℝ, E₃) E₃ (Metric.ball x 1) :=
    fun x ↦ by
      have hball : (volume : Measure E₃) (Metric.ball x 1) =
          (volume : Measure E₃) (Metric.ball 0 1) := by
        have hpre : (fun y : E₃ ↦ y + x) ⁻¹' Metric.ball x 1 = Metric.ball 0 1 := by
          ext y
          simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right,
            sub_zero]
        rw [← hpre, measure_preimage_add_right]
      rw [riemannianVolume_innerProductSpace_eq_volume, hball, ENNReal.ofReal_toReal hlt.ne]
  exact exists_clm_weightedSobolevH1_sobolevCritical hdim hRic hc₀ hvol

end EuclideanWitness

end PaperLib.RiemannianSobolev

end
