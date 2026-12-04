module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.SimplicialDualBasis
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.SimplicialSobolev

import Mathlib.Analysis.MeanInequalities

/-!
# Verfürth Simplicial Element and Facet Bubbles and Planar Reference Benchmark

Verfürth's simplicial element bubble `b_T` and facet bubbles `b_{T,i}`, pointwise range and
boundary/facet vanishing, bubble-weighted polynomial `L^2` norm equivalence, uniform integral
lower bounds, shape-regular `L^2(T)` and `H^1(T)` upper bounds, and a concrete planar
reference-triangle benchmark tying together `simplexDualBasis`, `verfurthElementBubblePoly`,
and `simplexFaceTrace` under standard Lean axioms.

## Main declarations

* `FiniteElement.verfurthElementBubble`, `FiniteElement.verfurthElementBubblePoly`,
  `FiniteElement.verfurthElementBubble_apply_simplexBarycenter`,
  `FiniteElement.verfurthElementBubble_nonneg_of_mem_closedInterior`,
  `FiniteElement.verfurthElementBubble_le_one_of_mem_closedInterior`,
  `FiniteElement.verfurthElementBubble_eq_zero_of_mem_frontier`,
  `FiniteElement.exists_verfurthElementBubble_poly_norm_equiv`,
  `FiniteElement.exists_verfurthElementBubble_setIntegral_ge`.
* `FiniteElement.simplexFacetBubble`, `FiniteElement.simplexFacetBubblePoly`,
  `FiniteElement.simplexFacetBubble_apply_crFaceBarycenter`,
  `FiniteElement.simplexFacetBubble_nonneg_of_mem_closedInterior`,
  `FiniteElement.simplexFacetBubble_le_one_of_mem_closedInterior`,
  `FiniteElement.simplexFacetBubble_eq_zero_of_mem_simplexFace_ne`,
  `FiniteElement.exists_simplexFacetBubble_setIntegral_ge`,
  `FiniteElement.exists_simplexFacetBubble_l2_and_grad_sq_le`.
* `FiniteElement.refSimplex2_dualBasis_bubble_trace_benchmark`.

## Source correspondence (`SimplicialBubbles.tex`)

* `\label{def:simplicial-bubbles}`: `FiniteElement.verfurthElementBubble`,
  `FiniteElement.verfurthElementBubble_def`, `FiniteElement.verfurthElementBubble_apply`,
  `FiniteElement.verfurthElementBubblePoly`, `FiniteElement.verfurthElementBubblePoly_def`,
  `FiniteElement.coe_verfurthElementBubblePoly`, `FiniteElement.simplexFacetBubble`,
  `FiniteElement.simplexFacetBubble_def`, `FiniteElement.simplexFacetBubble_apply`,
  `FiniteElement.simplexFacetBubblePoly`, `FiniteElement.simplexFacetBubblePoly_def`,
  `FiniteElement.coe_simplexFacetBubblePoly`.
* `\label{thm:simplicial-bubbles}`:
  `FiniteElement.verfurthElementBubble_apply_simplexBarycenter`,
  `FiniteElement.verfurthElementBubble_nonneg_of_mem_closedInterior`,
  `FiniteElement.verfurthElementBubble_le_one_of_mem_closedInterior`,
  `FiniteElement.verfurthElementBubble_eq_zero_of_mem_frontier`,
  `FiniteElement.exists_verfurthElementBubble_poly_norm_equiv`,
  `FiniteElement.exists_verfurthElementBubble_setIntegral_ge`,
  `FiniteElement.simplexFacetBubble_apply_crFaceBarycenter`,
  `FiniteElement.simplexFacetBubble_nonneg_of_mem_closedInterior`,
  `FiniteElement.simplexFacetBubble_le_one_of_mem_closedInterior`,
  `FiniteElement.simplexFacetBubble_eq_zero_of_mem_simplexFace_ne`,
  `FiniteElement.exists_simplexFacetBubble_setIntegral_ge`,
  `FiniteElement.exists_simplexFacetBubble_l2_and_grad_sq_le`,
  `FiniteElement.refSimplex2_dualBasis_bubble_trace_benchmark`.
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Module
open Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### Verfürth Simplicial Element and Facet Bubbles -/

section SimplicialBubbles

variable {d : ℕ}

private lemma volume_real_closedBall_euc (x : Euc[d]) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : Euc[d]) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real]

private lemma volume_real_closedBall_unit_pos :
    0 < volume.real (Metric.closedBall (0 : Euc[d]) 1) :=
  ENNReal.toReal_pos ((Metric.measure_ball_pos volume (0 : Euc[d]) zero_lt_one).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : Euc[d]) 1).measure_lt_top.ne

private lemma volume_real_closedInterior_pos [NeZero d] (T : MeshSimplex[d]) :
    0 < volume.real T.closedInterior := by
  have hr := simplexInradius_pos T
  refine lt_of_lt_of_le ?_ (measureReal_mono
    (closedBall_simplexIncenter_subset_closedInterior T)
    (isCompact_closedInterior T).measure_lt_top.ne)
  rw [volume_real_closedBall_euc (simplexIncenter T) hr.le]
  exact mul_pos (pow_pos hr d) volume_real_closedBall_unit_pos

private lemma crFaceBarycenter_mem_simplexFace [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) : crFaceBarycenter T i ∈ simplexFace T i := by
  rw [mem_simplexFace_iff, mem_closedInterior_iff_barycentricCoord_nonneg]
  refine ⟨fun j ↦ ?_, (barycentricCoord_apply_crFaceBarycenter T i i).trans (by simp)⟩
  rw [barycentricCoord_apply_crFaceBarycenter]; split_ifs <;> positivity

private lemma setIntegral_closedInterior_eq_volume_div_mul [NeZero d] (T : MeshSimplex[d])
    (g : Euc[d] → ℝ) :
    ∫ x in T.closedInterior, g x =
      (volume.real T.closedInterior / volume.real (refSimplex d).closedInterior) *
        ∫ u in (refSimplex d).closedInterior, g (simplexChart T u) := by
  have h1 := setIntegral_closedInterior_eq_det_simplexChart_mul T (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [setIntegral_closedInterior_eq_det_simplexChart_mul T,
    eq_div_of_mul_eq (volume_real_closedInterior_pos (refSimplex d)).ne' h1.symm]

private lemma prod_barycentricCoord_mem_polyFunSubmodule (T : MeshSimplex[d])
    (s : Finset (Fin (d + 1))) :
    (fun x ↦ ∏ j ∈ s, barycentricCoord T j x) ∈ Module.polyFunSubmodule Euc[d] s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨1, by simp [MvPolynomial.mem_restrictTotalDegree], fun _ ↦ by simp⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]; rw [Nat.add_comm]
    exact mul_mem_polyFunSubmodule (barycentricCoord_mem_polyFunSubmodule T a) ih

private lemma card_pow_mul_prod_le_one {s : Finset (Fin (d + 1))} (hs : 0 < s.card)
    {z : Fin (d + 1) → ℝ} (hz : ∀ j ∈ s, 0 ≤ z j) (hsum : ∑ j ∈ s, z j ≤ 1) :
    (s.card : ℝ) ^ s.card * ∏ j ∈ s, z j ≤ 1 := by
  let n := s.card; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hs
  let w : Fin (d + 1) → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hamgm := Real.geom_mean_le_arith_mean_weighted s w z
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [w, n, mul_inv_cancel₀ hn_pos.ne']) hz
  have hrhs : ∑ j ∈ s, w j * z j ≤ (n : ℝ)⁻¹ := by
    simp only [w, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq (mul_one _)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun j hj ↦ Real.rpow_nonneg (hz j hj) _) (hamgm.trans hrhs) n
  have hlhs_eq : (∏ j ∈ s, z j ^ w j) ^ n = ∏ j ∈ s, z j := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz j hj)]
    dsimp [w, n]; rw [inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  rw [hlhs_eq, inv_pow] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (pow_nonneg hn_pos.le n)).trans_eq
    (mul_inv_cancel₀ (pow_ne_zero n hn_pos.ne'))

/-- **Verfürth simplicial element bubble** `b_T(x) = (d + 1)^{d + 1} ∏_{i=0}^d λ_i(x)`. -/
def verfurthElementBubble (T : MeshSimplex[d]) (x : Euc[d]) : ℝ :=
  ((d : ℝ) + 1) ^ (d + 1) * ∏ i : Fin (d + 1), barycentricCoord T i x

theorem verfurthElementBubble_def (T : MeshSimplex[d]) :
    verfurthElementBubble T =
      fun x ↦ ((d : ℝ) + 1) ^ (d + 1) * ∏ i : Fin (d + 1), barycentricCoord T i x := by rfl

@[simp, grind =] theorem verfurthElementBubble_apply (T : MeshSimplex[d]) (x : Euc[d]) :
    verfurthElementBubble T x =
      ((d : ℝ) + 1) ^ (d + 1) * ∏ i : Fin (d + 1), barycentricCoord T i x := by rfl

/-- `verfurthElementBubble T` bundled in `Module.polyFunSubmodule Euc[d] (d + 1)`. -/
def verfurthElementBubblePoly (T : MeshSimplex[d]) :
    Module.polyFunSubmodule Euc[d] (d + 1) :=
  ⟨verfurthElementBubble T, by
    have hmem := prod_barycentricCoord_mem_polyFunSubmodule T Finset.univ
    rw [show (Finset.univ : Finset (Fin (d + 1))).card = d + 1 by simp] at hmem
    rw [verfurthElementBubble_def]
    exact (Module.polyFunSubmodule Euc[d] (d + 1)).smul_mem (((d : ℝ) + 1) ^ (d + 1)) hmem⟩

theorem verfurthElementBubblePoly_def (T : MeshSimplex[d]) :
    (verfurthElementBubblePoly T : Euc[d] → ℝ) = verfurthElementBubble T := by rfl

@[simp, grind =] theorem coe_verfurthElementBubblePoly (T : MeshSimplex[d]) :
    (verfurthElementBubblePoly T : Euc[d] → ℝ) = verfurthElementBubble T := by rfl

/-- `verfurthElementBubble T` attains `1` at `simplexBarycenter T`. -/
@[grind =] theorem verfurthElementBubble_apply_simplexBarycenter (T : MeshSimplex[d]) :
    verfurthElementBubble T (simplexBarycenter T) = 1 := by
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [verfurthElementBubble_apply]
  simp only [barycentricCoord_apply_simplexBarycenter, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero (d + 1) hd)

/-- `0 ≤ verfurthElementBubble T x` on `T.closedInterior`. -/
theorem verfurthElementBubble_nonneg_of_mem_closedInterior (T : MeshSimplex[d]) {x : Euc[d]}
    (hx : x ∈ T.closedInterior) : 0 ≤ verfurthElementBubble T x := by
  rw [verfurthElementBubble_apply]
  exact mul_nonneg (by positivity) <| Finset.prod_nonneg fun i _ ↦
    (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i

/-- `verfurthElementBubble T x ≤ 1` on `T.closedInterior`. -/
theorem verfurthElementBubble_le_one_of_mem_closedInterior (T : MeshSimplex[d]) {x : Euc[d]}
    (hx : x ∈ T.closedInterior) : verfurthElementBubble T x ≤ 1 := by
  simpa [verfurthElementBubble_apply, Nat.cast_add, Nat.cast_one] using
    card_pow_mul_prod_le_one (s := Finset.univ) (by simp)
      (fun i _ ↦ (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i)
      (sum_barycentricCoord T x).le

/-- `verfurthElementBubble T` vanishes on `frontier T.closedInterior`. -/
theorem verfurthElementBubble_eq_zero_of_mem_frontier [NeZero d] (T : MeshSimplex[d])
    {x : Euc[d]} (hx : x ∈ frontier T.closedInterior) : verfurthElementBubble T x = 0 := by
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (frontier_closedInterior_eq_iUnion_simplexFace T ▸ hx)
  rw [verfurthElementBubble_apply, Finset.prod_eq_zero (Finset.mem_univ i)
    (mem_simplexFace_iff.mp hxi).2, mul_zero]

private lemma exists_closedBall_refSimplex_elementBubble_ge_half :
    ∃ (c₀ : Euc[d]) (r : ℝ), 0 < r ∧ Metric.closedBall c₀ r ⊆ (refSimplex d).closedInterior ∧
      ∀ u ∈ Metric.closedBall c₀ r, (1 / 2 : ℝ) ≤ verfurthElementBubble (refSimplex d) u := by
  let T₀ := refSimplex d; let c₀ := simplexBarycenter T₀
  let U := (⋂ i : Fin (d + 1), {u | 0 < barycentricCoord T₀ i u}) ∩
    {u | (1 / 2 : ℝ) < verfurthElementBubble T₀ u}
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      (AffineMap.continuous_of_finiteDimensional (barycentricCoord T₀ i))).inter
      (isOpen_lt continuous_const <| coe_verfurthElementBubblePoly T₀ ▸
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (verfurthElementBubblePoly T₀).2).1.continuous)
  have hc₀_mem : c₀ ∈ U := ⟨mem_iInter.mpr fun i ↦ by
    simp only [Set.mem_ofPred_eq, c₀, barycentricCoord_apply_simplexBarycenter]; positivity, by
    rw [Set.mem_ofPred_eq, verfurthElementBubble_apply_simplexBarycenter]; norm_num⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open c₀ hc₀_mem
  refine ⟨c₀, δ / 2, half_pos hδ_pos, fun u hu ↦ ?_, fun u hu ↦
    (hball (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hu)).2.le⟩
  exact (mem_closedInterior_iff_barycentricCoord_nonneg T₀ u).mpr fun i ↦
    (mem_iInter.mp (hball (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hu)).1 i).le

/-- **Verfürth bubble-weighted polynomial $L^2$ norm equivalence**. -/
theorem exists_verfurthElementBubble_poly_norm_equiv (d : ℕ) [NeZero d] (k : ℕ) :
    ∃ c_ebub_poly > 0, ∀ (T : MeshSimplex[d]), ∀ q ∈ Module.polyFunSubmodule Euc[d] k,
      c_ebub_poly * (∫ x in T.closedInterior, (q x) ^ 2) ≤
        ∫ x in T.closedInterior, verfurthElementBubble T x * (q x) ^ 2 := by
  obtain ⟨c₀, r, hr_pos, hB_sub, hB_half⟩ :=
    exists_closedBall_refSimplex_elementBubble_ge_half (d := d)
  let KHat := (refSimplex d).closedInterior; let B := Metric.closedBall c₀ r
  have hK_comp := isCompact_closedInterior (refSimplex d)
  have hB_comp : IsCompact B := isCompact_closedBall c₀ r
  have _ : CompactSpace KHat := isCompact_iff_compactSpace.mp hK_comp
  have _ : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  have hB_int : (interior B).Nonempty := ⟨c₀, interior_maximal Metric.ball_subset_closedBall
    isOpen_ball (Metric.mem_ball_self hr_pos)⟩
  obtain ⟨C_L1, _, hC_L1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule
    (E := Euc[d]) volume (2 * k) measurableSet_closedBall hB_comp hB_int
  have _ : FiniteDimensional ℝ (polyFunContinuousSubmodule (2 * k) KHat) := by
    rw [polyFunContinuousSubmodule_def]
    exact LinearMap.finiteDimensional_range (polyFunRestrictLM (2 * k) KHat)
  let incl : C(B, KHat) := ⟨Set.inclusion hB_sub, continuous_inclusion hB_sub⟩
  let resB : polyFunContinuousSubmodule (2 * k) KHat →ₗ[ℝ] C(B, ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ incl).toLinearMap.comp
      (polyFunContinuousSubmodule (2 * k) KHat).subtype
  have hker : LinearMap.ker resB = ⊥ := by
    rw [LinearMap.ker_eq_bot']; rintro ⟨f, hf⟩ hf0
    obtain ⟨p, hp, hfp⟩ := mem_polyFunContinuousSubmodule_iff.mp hf
    have hp0 : p = 0 := polyFunSubmodule_eq_zero_of_eqOn_zero hB_int hp fun u hu ↦ by
      simpa [resB, incl, ← hfp ⟨u, hB_sub hu⟩] using congrArg (fun g : C(B, ℝ) ↦ g ⟨u, hu⟩) hf0
    ext ⟨u, hu⟩; simp [hfp ⟨u, hu⟩, hp0]
  obtain ⟨K_anti, hK_pos, hK_anti⟩ := LinearMap.exists_antilipschitzWith resB hker
  have hVol_pos := volume_real_closedInterior_pos (refSimplex d)
  let M_inv : ℝ := 2 * (C_L1 + 1) * (K_anti : ℝ) * volume.real KHat
  have hMinv_pos : 0 < M_inv := by
    have : (0 : ℝ) < K_anti := NNReal.coe_pos.mpr hK_pos; dsimp [M_inv]; positivity
  refine ⟨M_inv⁻¹, inv_pos.mpr hMinv_pos, fun T q hq ↦ ?_⟩
  rw [setIntegral_closedInterior_eq_volume_div_mul T,
    setIntegral_closedInterior_eq_volume_div_mul T]
  simp_rw [verfurthElementBubble_apply, barycentricCoord_simplexChart,
    ← verfurthElementBubble_apply]
  let q_hat : Euc[d] → ℝ := q ∘ simplexChart T
  have hq2_hat : (fun u ↦ (q_hat u) ^ 2) ∈ Module.polyFunSubmodule Euc[d] (2 * k) := by
    have hq_hat := (comp_simplexChart_mem_polyFunSubmodule T).mpr hq
    simpa [q_hat, Nat.two_mul, sq] using mul_mem_polyFunSubmodule hq_hat hq_hat
  let fK : C(KHat, ℝ) := polyFunRestrictLM (2 * k) KHat ⟨fun u ↦ (q_hat u) ^ 2, hq2_hat⟩
  let fV : polyFunContinuousSubmodule (2 * k) KHat :=
    ⟨fK, by rw [polyFunContinuousSubmodule_def]; exact ⟨_, rfl⟩⟩
  have hnorm_anti : ‖fK‖ ≤ (K_anti : ℝ) * ‖resB fV‖ := hK_anti.le_mul_norm resB.map_zero fV
  have hres_sup : ‖resB fV‖ = supNormOn B (fun u ↦ (q_hat u) ^ 2) :=
    (supNormOn_eq_norm_continuousMap (resB fV) fun u ↦ by
      simp [resB, incl, fV, fK, polyFunRestrictLM_apply]).symm
  have hfK_sup : ‖fK‖ = supNormOn KHat (fun u ↦ (q_hat u) ^ 2) :=
    (supNormOn_eq_norm_continuousMap fK fun u ↦ by simp [fK, polyFunRestrictLM_apply]).symm
  have hB_bound : supNormOn B (fun u ↦ (q_hat u) ^ 2) ≤
      (C_L1 + 1) * ∫ u in B, (q_hat u) ^ 2 := by
    have hb := hC_L1 (fun u ↦ (q_hat u) ^ 2) hq2_hat
    have heq : (fun u ↦ |(q_hat u) ^ 2|) = fun u ↦ (q_hat u) ^ 2 :=
      funext fun u ↦ abs_of_nonneg (sq_nonneg (q_hat u))
    rw [heq] at hb
    exact hb.trans
      (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hq2_cont :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq2_hat).1.continuous
  have hb_cont : Continuous (verfurthElementBubble (refSimplex d)) :=
    coe_verfurthElementBubblePoly (refSimplex d) ▸
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (verfurthElementBubblePoly (refSimplex d)).2).1.continuous
  have hint_bq : IntegrableOn
      (fun u ↦ verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2) KHat volume :=
    (hb_cont.mul hq2_cont).continuousOn.integrableOn_compact hK_comp
  have hB_le_bq : ∫ u in B, (q_hat u) ^ 2 ≤
      2 * ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * ∫ u in B, (q_hat u) ^ 2 ≤
        ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2 := by
      rw [← integral_const_mul]
      exact (setIntegral_mono_on
        ((hq2_cont.continuousOn.integrableOn_compact hB_comp).const_mul _)
        (hint_bq.mono_set hB_sub) measurableSet_closedBall fun u hu ↦
          mul_le_mul_of_nonneg_right (hB_half u hu) (sq_nonneg _)).trans <|
        setIntegral_mono_set hint_bq
          ((ae_restrict_iff' (isClosed_closedInterior _).measurableSet).mpr
            (.of_forall fun _ hu ↦ mul_nonneg
              (verfurthElementBubble_nonneg_of_mem_closedInterior _ hu) (sq_nonneg _)))
          hB_sub.eventuallySubset
    linarith
  have hint_K_le : ∫ u in KHat, (q_hat u) ^ 2 ≤
      M_inv * ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2 := by
    have hbdd_K := (hK_comp.image (continuous_abs.comp hq2_cont)).bddAbove
    calc ∫ u in KHat, (q_hat u) ^ 2
        ≤ ∫ _ in KHat, supNormOn KHat (fun z ↦ (q_hat z) ^ 2) :=
          setIntegral_mono_on (hq2_cont.continuousOn.integrableOn_compact hK_comp)
            (integrableOn_const hK_comp.measure_lt_top.ne)
            (isClosed_closedInterior _).measurableSet fun u hu ↦ by
              simpa [abs_of_nonneg (sq_nonneg (q_hat u))] using abs_apply_le_supNormOn hbdd_K hu
      _ = volume.real KHat * ‖fK‖ := by rw [setIntegral_const, smul_eq_mul, hfK_sup]
      _ ≤ volume.real KHat * ((K_anti : ℝ) * ((C_L1 + 1) *
            (2 * ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hnorm_anti.trans <| by
            rw [hres_sup]
            exact mul_le_mul_of_nonneg_left
              (hB_bound.trans (mul_le_mul_of_nonneg_left hB_le_bq (by positivity)))
              (NNReal.coe_nonneg _)) hVol_pos.le
      _ = M_inv * ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q_hat u) ^ 2 := by
          dsimp [M_inv]; ring
  calc M_inv⁻¹ * ((volume.real T.closedInterior / volume.real KHat) *
        ∫ u in KHat, (q (simplexChart T u)) ^ 2)
      = (volume.real T.closedInterior / volume.real KHat) *
          (M_inv⁻¹ * ∫ u in KHat, (q_hat u) ^ 2) := by dsimp [q_hat]; ring
    _ ≤ (volume.real T.closedInterior / volume.real KHat) *
          ∫ u in KHat, verfurthElementBubble (refSimplex d) u * (q (simplexChart T u)) ^ 2 :=
        mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hMinv_pos).mpr hint_K_le)
          (div_nonneg measureReal_nonneg hVol_pos.le)

/-- **Uniform volume-scaled lower bound** for the integral of `verfurthElementBubble T`. -/
theorem exists_verfurthElementBubble_setIntegral_ge (d : ℕ) [NeZero d] :
    ∃ c_ebub > 0, ∀ (T : MeshSimplex[d]),
      c_ebub * volume.real T.closedInterior ≤
        ∫ x in T.closedInterior, verfurthElementBubble T x := by
  obtain ⟨c, hc_pos, hc⟩ := exists_verfurthElementBubble_poly_norm_equiv d 0
  refine ⟨c, hc_pos, fun T ↦ ?_⟩
  simpa using hc T (fun _ ↦ (1 : ℝ)) (Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨1, by simp [MvPolynomial.mem_restrictTotalDegree], fun _ ↦ by simp⟩)

/-- **Verfürth simplicial facet bubble** `b_{T,i}(x) = d^d ∏_{j ≠ i} λ_j(x)`. -/
def simplexFacetBubble (T : MeshSimplex[d]) (i : Fin (d + 1)) (x : Euc[d]) : ℝ :=
  (d : ℝ) ^ d * ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x

theorem simplexFacetBubble_def (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexFacetBubble T i =
      fun x ↦ (d : ℝ) ^ d * ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x := by rfl

@[simp, grind =] theorem simplexFacetBubble_apply (T : MeshSimplex[d]) (i : Fin (d + 1))
    (x : Euc[d]) :
    simplexFacetBubble T i x =
      (d : ℝ) ^ d * ∏ j ∈ Finset.univ.erase i, barycentricCoord T j x := by rfl

/-- `simplexFacetBubble T i` bundled in `Module.polyFunSubmodule Euc[d] d`. -/
def simplexFacetBubblePoly (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    Module.polyFunSubmodule Euc[d] d :=
  ⟨simplexFacetBubble T i, by
    have hmem := prod_barycentricCoord_mem_polyFunSubmodule T (Finset.univ.erase i)
    rw [show (Finset.univ.erase i : Finset (Fin (d + 1))).card = d by simp] at hmem
    rw [simplexFacetBubble_def]
    exact (Module.polyFunSubmodule Euc[d] d).smul_mem ((d : ℝ) ^ d) hmem⟩

theorem simplexFacetBubblePoly_def (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (simplexFacetBubblePoly T i : Euc[d] → ℝ) = simplexFacetBubble T i := by rfl

@[simp, grind =] theorem coe_simplexFacetBubblePoly (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    (simplexFacetBubblePoly T i : Euc[d] → ℝ) = simplexFacetBubble T i := by rfl

/-- `simplexFacetBubble T i` attains `1` at `crFaceBarycenter T i`. -/
@[grind =] theorem simplexFacetBubble_apply_crFaceBarycenter [NeZero d]
    (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexFacetBubble T i (crFaceBarycenter T i) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [simplexFacetBubble_apply]
  have hprod : ∏ j ∈ Finset.univ.erase i, barycentricCoord T j (crFaceBarycenter T i) =
      ((d : ℝ)⁻¹) ^ d :=
    (Finset.prod_congr rfl fun j hj ↦ by
      rw [barycentricCoord_apply_crFaceBarycenter,
        ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim]).trans (by simp)
  rw [hprod, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hd)]

/-- `0 ≤ simplexFacetBubble T i x` on `T.closedInterior`. -/
theorem simplexFacetBubble_nonneg_of_mem_closedInterior (T : MeshSimplex[d]) (i : Fin (d + 1))
    {x : Euc[d]} (hx : x ∈ T.closedInterior) : 0 ≤ simplexFacetBubble T i x := by
  rw [simplexFacetBubble_apply]
  exact mul_nonneg (by positivity) <| Finset.prod_nonneg fun j _ ↦
    (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j

/-- `simplexFacetBubble T i x ≤ 1` on `T.closedInterior`. -/
theorem simplexFacetBubble_le_one_of_mem_closedInterior [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    simplexFacetBubble T i x ≤ 1 := by
  have hsum : ∑ j ∈ Finset.univ.erase i, barycentricCoord T j x ≤ 1 := by
    have h0 := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx i
    have htot := sum_barycentricCoord T x
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htot; linarith
  have hc : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by simp
  simpa [simplexFacetBubble_apply, hc] using card_pow_mul_prod_le_one
    (by rw [hc]; exact NeZero.pos d)
    (fun j _ ↦ (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j) hsum

/-- `simplexFacetBubble T i` vanishes on `simplexFace T j` when `j ≠ i`. -/
theorem simplexFacetBubble_eq_zero_of_mem_simplexFace_ne (T : MeshSimplex[d])
    {i j : Fin (d + 1)} (hij : j ≠ i) {x : Euc[d]} (hx : x ∈ simplexFace T j) :
    simplexFacetBubble T i x = 0 := by
  rw [simplexFacetBubble_apply, Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (mem_simplexFace_iff.mp hx).2, mul_zero]

private lemma fderiv_prod_barycentricCoord_sub_vertex (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    ∀ s : Finset (Fin (d + 1)), i ∉ s →
      Differentiable ℝ (fun x ↦ ∏ j ∈ s, barycentricCoord T j x) ∧
      ∀ x : Euc[d], fderiv ℝ (fun y ↦ ∏ j ∈ s, barycentricCoord T j y) x (x - T.points i) =
        (s.card : ℝ) * ∏ j ∈ s, barycentricCoord T j x := by
  intro s; classical
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨differentiable_const 1, fun _ ↦ by simp [fderiv_const_apply]⟩
  | insert m s hm_not_s ih =>
    intro hi_not
    have hmi : m ≠ i := fun h ↦ hi_not (h ▸ Finset.mem_insert_self m s)
    obtain ⟨hd_s, hfd_s⟩ := ih fun hs ↦ hi_not (Finset.mem_insert_of_mem hs)
    let L_m := (barycentricCoord T m).linear.toContinuousLinearMap
    have hLm_eq : (barycentricCoord T m : Euc[d] → ℝ) =
        fun y ↦ L_m y + barycentricCoord T m 0 := funext fun y ↦ by
      simpa [L_m, vadd_eq_add] using (barycentricCoord T m).map_vadd 0 y
    have hLm_has : ∀ x : Euc[d], HasFDerivAt (barycentricCoord T m : Euc[d] → ℝ) L_m x :=
      fun _ ↦ hLm_eq ▸ L_m.hasFDerivAt.add_const _
    have hprod_eq : (fun y : Euc[d] ↦ ∏ j ∈ insert m s, barycentricCoord T j y) =
        fun y ↦ barycentricCoord T m y * ∏ j ∈ s, barycentricCoord T j y :=
      funext fun _ ↦ Finset.prod_insert hm_not_s
    refine ⟨hprod_eq ▸ Differentiable.mul (fun x ↦ (hLm_has x).differentiableAt) hd_s,
      fun x ↦ ?_⟩
    rw [hprod_eq, ((hLm_has x).fun_mul (hd_s x).hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hfd_s x]
    have hfd_m : L_m (x - T.points i) = barycentricCoord T m x := by
      have hv := (barycentricCoord T m).map_vadd (T.points i) (x - T.points i)
      simp only [vadd_eq_add, sub_add_cancel, barycentricCoord_apply_vertex,
        ite_eq_right_iff.mpr fun h ↦ (hmi h).elim, add_zero] at hv
      exact hv.symm
    rw [hfd_m, Finset.prod_insert hm_not_s, Finset.card_insert_of_notMem hm_not_s,
      Nat.cast_add, Nat.cast_one]
    ring

private lemma simplexAltitude_mul_setIntegral_simplexFacetBubble_sq [NeZero d]
    (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexAltitude T i * ∫ x in simplexFace T i, (simplexFacetBubble T i x) ^ 2 ∂μHE[d - 1] =
      3 * (d : ℝ) * ∫ x in T.closedInterior, (simplexFacetBubble T i x) ^ 2 := by
  have hb_c1 : ContDiff ℝ 1 (simplexFacetBubble T i) :=
    coe_simplexFacetBubblePoly T i ▸
      (analyticOnNhd_of_mem_polyFunSubmodule
        (simplexFacetBubblePoly T i).2).contDiff.of_le le_top
  rw [simplexAltitude_mul_setIntegral_simplexFace_sq T i hb_c1]
  obtain ⟨hd_p, hfd_p⟩ := fderiv_prod_barycentricCoord_sub_vertex T i (Finset.univ.erase i)
    (Finset.notMem_erase i Finset.univ)
  have hc : (Finset.univ.erase i : Finset (Fin (d + 1))).card = d := by simp
  have heq : (fun x ↦ (d : ℝ) * (simplexFacetBubble T i x) ^ 2 +
        2 * simplexFacetBubble T i x *
          fderiv ℝ (simplexFacetBubble T i) x (x - T.points i)) =
      fun x ↦ (3 * (d : ℝ)) * (simplexFacetBubble T i x) ^ 2 := funext fun x ↦ by
    have hsm : simplexFacetBubble T i =
        (d : ℝ) ^ d • fun y ↦ ∏ j ∈ Finset.univ.erase i, barycentricCoord T j y := by
      ext y; simp [simplexFacetBubble_apply]
    have hfd_b : fderiv ℝ (simplexFacetBubble T i) x (x - T.points i) =
        (d : ℝ) * simplexFacetBubble T i x := by
      rw [hsm, ((hd_p x).hasFDerivAt.const_smul ((d : ℝ) ^ d)).fderiv, smul_apply, smul_eq_mul,
        hfd_p x, hc, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfd_b]; ring
  rw [heq, integral_const_mul]

private lemma setIntegral_refSimplex_simplexFacetBubble_sq_pos [NeZero d] (i : Fin (d + 1)) :
    0 < ∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) i u) ^ 2 := by
  let T₀ := refSimplex d
  have hb_mem : simplexFacetBubble T₀ i ∈ Module.polyFunSubmodule Euc[d] d :=
    coe_simplexFacetBubblePoly T₀ i ▸ (simplexFacetBubblePoly T₀ i).2
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  let f2 : Euc[d] → ℝ := fun u ↦ (simplexFacetBubble T₀ i u) ^ 2
  have hb2_mem : f2 ∈ Module.polyFunSubmodule Euc[d] (2 * d) := by
    simpa [f2, Nat.two_mul, sq] using mul_mem_polyFunSubmodule hb_mem hb_mem
  obtain ⟨C_L1, _, hC_L1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule (E := Euc[d])
    volume (2 * d) (isClosed_closedInterior T₀).measurableSet (isCompact_closedInterior T₀)
    (nonempty_interior_closedInterior T₀)
  have hf2_cont :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hb2_mem).1.continuous
  have hbdd := ((isCompact_closedInterior T₀).image (continuous_abs.comp hf2_cont)).bddAbove
  have ha := abs_apply_le_supNormOn hbdd (crFaceBarycenter_mem_simplexFace T₀ i).1
  change |simplexFacetBubble T₀ i (crFaceBarycenter T₀ i) ^ 2| ≤ _ at ha
  rw [simplexFacetBubble_apply_crFaceBarycenter T₀ i, one_pow, abs_one] at ha
  have hb_le := hC_L1 f2 hb2_mem
  have heq : (fun u ↦ |f2 u|) = f2 := funext fun u ↦ abs_of_nonneg (sq_nonneg _)
  rw [heq, show ∫ x in T₀.closedInterior, f2 x = 0 from h0.symm, mul_zero] at hb_le
  linarith

/-- **Uniform facet-area-scaled lower bound** for the facet integral of `simplexFacetBubble`.
-/
theorem exists_simplexFacetBubble_setIntegral_ge (d : ℕ) [NeZero d] :
    ∃ c_fbub > 0, ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)),
      c_fbub * (μHE[d - 1]).real (simplexFace T i) ≤
        ∫ x in simplexFace T i, simplexFacetBubble T i x ∂μHE[d - 1] := by
  let V_ref := volume.real (refSimplex d).closedInterior
  have hV_ref := volume_real_closedInterior_pos (refSimplex d)
  let c_min := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 1) ↦
    ∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) j u) ^ 2
  have hc_pos : 0 < c_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    setIntegral_refSimplex_simplexFacetBubble_sq_pos j
  refine ⟨3 * c_min / V_ref, by positivity, fun T i ↦ ?_⟩
  have ha_pos := simplexAltitude_pos T i
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hid_b := simplexAltitude_mul_setIntegral_simplexFacetBubble_sq T i
  rw [setIntegral_closedInterior_eq_volume_div_mul T] at hid_b
  simp_rw [simplexFacetBubble_apply, barycentricCoord_simplexChart,
    ← simplexFacetBubble_apply] at hid_b
  have hvol_eq : volume.real T.closedInterior =
      simplexAltitude T i * (μHE[d - 1]).real (simplexFace T i) / (d : ℝ) :=
    eq_div_of_mul_eq hd_pos.ne' (mul_comm (d : ℝ) _ ▸
      (simplexAltitude_mul_measureReal_simplexFace T i).symm)
  have hface_sq : ∫ x in simplexFace T i, (simplexFacetBubble T i x) ^ 2 ∂μHE[d - 1] =
      (3 * (∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) i u) ^ 2) /
        V_ref) * (μHE[d - 1]).real (simplexFace T i) := by
    refine mul_left_cancel₀ ha_pos.ne' ?_
    rw [hid_b, hvol_eq]; dsimp [V_ref]; field_simp [hd_pos.ne', hV_ref.ne']
  have hb_cont : Continuous (simplexFacetBubble T i) :=
    coe_simplexFacetBubblePoly T i ▸
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexFacetBubblePoly T i).2).1.continuous
  have _ : IsFiniteMeasure ((μHE[d - 1]).restrict (simplexFace T i)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_simplexFace T i).exists_bound_of_continuousOn hb_cont.continuousOn
  have hint_b : IntegrableOn (simplexFacetBubble T i) (simplexFace T i) μHE[d - 1] :=
    (memLp_top_of_bound hb_cont.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall hM))).integrable
      le_top
  have hint_b2 : IntegrableOn (fun x ↦ (simplexFacetBubble T i x) ^ 2)
      (simplexFace T i) μHE[d - 1] :=
    (memLp_top_of_bound (hb_cont.pow 2).aestronglyMeasurable (M ^ 2)
      ((ae_restrict_iff' (measurableSet_simplexFace T i)).mpr (.of_forall fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2))
      ).integrable le_top
  have hc_le : c_min ≤
      ∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) i u) ^ 2 :=
    Finset.inf'_le _ (Finset.mem_univ i)
  calc 3 * c_min / V_ref * (μHE[d - 1]).real (simplexFace T i)
      ≤ ∫ x in simplexFace T i, (simplexFacetBubble T i x) ^ 2 ∂μHE[d - 1] := by
        rw [hface_sq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hV_ref.le) measureReal_nonneg
    _ ≤ ∫ x in simplexFace T i, simplexFacetBubble T i x ∂μHE[d - 1] :=
        setIntegral_mono_on hint_b2 hint_b (measurableSet_simplexFace T i) fun x hx ↦ by
          nlinarith [simplexFacetBubble_nonneg_of_mem_closedInterior T i hx.1,
            simplexFacetBubble_le_one_of_mem_closedInterior T i hx.1]

/-- **Shape-regular $L^2(T)$ and $H^1(T)$ upper bounds for `simplexFacetBubble T i`**. -/
theorem exists_simplexFacetBubble_l2_and_grad_sq_le (d : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C_fbub_L2 > 0, ∃ C_fbub_H1 > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ i : Fin (d + 1),
        (∫ x in T.closedInterior, (simplexFacetBubble T i x) ^ 2 ≤
          C_fbub_L2 * Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i)) ∧
        (∫ x in T.closedInterior, ‖gradient (simplexFacetBubble T i) x‖ ^ 2 ≤
          C_fbub_H1 * (Metric.diam T.closedInterior)⁻¹ *
            (μHE[d - 1]).real (simplexFace T i)) := by
  let V_ref := volume.real (refSimplex d).closedInterior
  have hV_ref := volume_real_closedInterior_pos (refSimplex d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let c_max := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d + 1) ↦
    ∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) j u) ^ 2
  have hc_pos : 0 < c_max :=
    (setIntegral_refSimplex_simplexFacetBubble_sq_pos (0 : Fin (d + 1))).trans_le
      (Finset.le_sup' (fun j ↦ ∫ u in (refSimplex d).closedInterior,
        (simplexFacetBubble (refSimplex d) j u) ^ 2) (Finset.mem_univ 0))
  obtain ⟨C_inv, _, hinv⟩ := exists_simplicial_l2_inverse_ineq d d σ
  let C_L2 := c_max / ((d : ℝ) * V_ref)
  have hCL2_pos : 0 < C_L2 := div_pos hc_pos (mul_pos hd_pos hV_ref)
  refine ⟨C_L2, hCL2_pos, C_inv ^ 2 * C_L2, by positivity, fun T hσ i ↦ ?_⟩
  have hL2 : ∫ x in T.closedInterior, (simplexFacetBubble T i x) ^ 2 ≤
      C_L2 * Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i) := by
    rw [setIntegral_closedInterior_eq_volume_div_mul T]
    simp_rw [simplexFacetBubble_apply, barycentricCoord_simplexChart,
      ← simplexFacetBubble_apply]
    have hvol_le : volume.real T.closedInterior ≤
        Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos, mul_comm _ (d : ℝ),
        ← simplexAltitude_mul_measureReal_simplexFace T i]
      exact mul_le_mul_of_nonneg_right (simplexAltitude_le_diam_closedInterior T i)
        measureReal_nonneg
    have hi_le := Finset.le_sup' (fun j ↦ ∫ u in (refSimplex d).closedInterior,
      (simplexFacetBubble (refSimplex d) j u) ^ 2) (Finset.mem_univ i)
    calc (volume.real T.closedInterior / V_ref) *
          ∫ u in (refSimplex d).closedInterior, (simplexFacetBubble (refSimplex d) i u) ^ 2
        ≤ (Metric.diam T.closedInterior *
            (μHE[d - 1]).real (simplexFace T i) / (d : ℝ) / V_ref) * c_max :=
          mul_le_mul (div_le_div_of_nonneg_right hvol_le hV_ref.le) hi_le
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = C_L2 * Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i) := by
          dsimp [C_L2]; ring
  refine ⟨hL2, ?_⟩
  have hh_pos := diam_closedInterior_pos T
  have hb_mem : simplexFacetBubble T i ∈ Module.polyFunSubmodule Euc[d] d :=
    coe_simplexFacetBubblePoly T i ▸ (simplexFacetBubblePoly T i).2
  calc ∫ x in T.closedInterior, ‖gradient (simplexFacetBubble T i) x‖ ^ 2
      ≤ (C_inv * (Metric.diam T.closedInterior)⁻¹) ^ 2 *
          (C_L2 * Metric.diam T.closedInterior * (μHE[d - 1]).real (simplexFace T i)) :=
        (hinv T hσ (simplexFacetBubble T i) hb_mem).trans
          (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _))
    _ = C_inv ^ 2 * C_L2 * (Metric.diam T.closedInterior)⁻¹ *
          (μHE[d - 1]).real (simplexFace T i) := by field_simp [hh_pos.ne']

end SimplicialBubbles

/-! ### 6. Planar Reference-Triangle Benchmark (`refSimplex 2`) -/

section PlanarBenchmark

/-- Concrete benchmark on `refSimplex 2` (`= refTriangle2D`) verifying Riesz vertex evaluation
of `simplexDualBasis`, barycenter attainment and boundary vanishing of
`verfurthElementBubblePoly`, and facet traces of `simplexFaceTrace` on
`p_lin = λ_0 + 2 λ_1 + 3 λ_2`. -/
theorem refSimplex2_dualBasis_bubble_trace_benchmark :
    let T₀ := refSimplex 2
    let p_lin : Euc[2] → ℝ := fun x ↦
      barycentricCoord T₀ 0 x + 2 * barycentricCoord T₀ 1 x + 3 * barycentricCoord T₀ 2 x
    ∃ w_lin : TauCeti.W1p volume (simplexOpen T₀) 2,
      (∫ x in T₀.closedInterior, p_lin x * (simplexDualBasis T₀ 0 : Euc[2] → ℝ) x = 1) ∧
      (∫ x in T₀.closedInterior, p_lin x * (simplexDualBasis T₀ 1 : Euc[2] → ℝ) x = 2) ∧
      (∫ x in T₀.closedInterior, p_lin x * (simplexDualBasis T₀ 2 : Euc[2] → ℝ) x = 3) ∧
      ((verfurthElementBubblePoly T₀ : Euc[2] → ℝ) (simplexBarycenter T₀) = 1) ∧
      (∀ x ∈ frontier T₀.closedInterior, (verfurthElementBubblePoly T₀ : Euc[2] → ℝ) x = 0) ∧
      (simplexFaceTrace T₀ 0 w_lin =ᵐ[(μHE[1]).restrict (simplexFace T₀ 0)]
        fun x ↦ 2 * barycentricCoord T₀ 1 x + 3 * barycentricCoord T₀ 2 x) ∧
      (simplexFaceTrace T₀ 1 w_lin =ᵐ[(μHE[1]).restrict (simplexFace T₀ 1)]
        fun x ↦ barycentricCoord T₀ 0 x + 3 * barycentricCoord T₀ 2 x) ∧
      (simplexFaceTrace T₀ 2 w_lin =ᵐ[(μHE[1]).restrict (simplexFace T₀ 2)]
        fun x ↦ barycentricCoord T₀ 0 x + 2 * barycentricCoord T₀ 1 x) := by
  dsimp only; set T₀ := refSimplex 2
  let p_lin : Euc[2] → ℝ := fun x ↦
    barycentricCoord T₀ 0 x + 2 * barycentricCoord T₀ 1 x + 3 * barycentricCoord T₀ 2 x
  have hp_mem : p_lin ∈ Module.polyFunSubmodule Euc[2] 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (barycentricCoord_mem_polyFunSubmodule T₀ 0)
      (Submodule.smul_mem _ (2 : ℝ) (barycentricCoord_mem_polyFunSubmodule T₀ 1)))
      (Submodule.smul_mem _ (3 : ℝ) (barycentricCoord_mem_polyFunSubmodule T₀ 2))
  have hp_cont :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp_mem).1.continuous
  have hmesh := isConformingMesh_singleton T₀
  let q_lin : lagrangeSimplexSubmodule (interior T₀.closedInterior) {T₀} 1 :=
    ⟨p_lin, hp_cont.continuousOn, fun _ _ ↦ ⟨p_lin, hp_mem, fun _ _ ↦ rfl⟩⟩
  have hw_ae := value_lagrangeToW1p_ae hmesh q_lin
  have htr : ∀ i : Fin 3, simplexFaceTrace T₀ i (lagrangeToW1p hmesh q_lin) =ᵐ[
      (μHE[1]).restrict (simplexFace T₀ i)] p_lin :=
    fun i ↦ simplexFaceTrace_ae_eq_of_continuousOn T₀ i hp_cont.continuousOn hw_ae
  refine ⟨lagrangeToW1p hmesh q_lin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setIntegral_polyFun_one_mul_simplexDualBasis T₀ 0 hp_mem]
    simp only [p_lin, barycentricCoord_apply_vertex]; norm_num
  · rw [setIntegral_polyFun_one_mul_simplexDualBasis T₀ 1 hp_mem]
    simp only [p_lin, barycentricCoord_apply_vertex]; norm_num
  · rw [setIntegral_polyFun_one_mul_simplexDualBasis T₀ 2 hp_mem]
    simp only [p_lin, barycentricCoord_apply_vertex]; norm_num
  · rw [coe_verfurthElementBubblePoly, verfurthElementBubble_apply_simplexBarycenter]
  · intro x hx; rw [coe_verfurthElementBubblePoly]
    exact verfurthElementBubble_eq_zero_of_mem_frontier T₀ hx
  · exact (htr 0).trans <| (ae_restrict_mem (measurableSet_simplexFace T₀ 0)).mono fun x hx ↦
      by simp only [p_lin, (mem_simplexFace_iff.mp hx).2, zero_add]
  · exact (htr 1).trans <| (ae_restrict_mem (measurableSet_simplexFace T₀ 1)).mono fun x hx ↦
      by simp only [p_lin, (mem_simplexFace_iff.mp hx).2, mul_zero, add_zero]
  · exact (htr 2).trans <| (ae_restrict_mem (measurableSet_simplexFace T₀ 2)).mono fun x hx ↦
      by simp only [p_lin, (mem_simplexFace_iff.mp hx).2, mul_zero, add_zero]

end PlanarBenchmark

end FiniteElement

end
