module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.PiolaRTInterp

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference and Physical-Triangle Raviart–Thomas Edge-Trace Dual Lifting

Constructs the canonical Raviart–Thomas dual lifting $\tau \in \mathrm{RT}_k(T)$ on the reference
triangle and on any $\sigma$-shape-regular physical triangle $T \subset \mathbb{R}^2$: given a
polynomial trace datum $r \in \mathcal{P}_k(\mathbb{R}^2)$ on a prescribed edge $e_{T, i_0}$, the
lifted field $\tau$ reproduces the edge-$i_0$ normal-trace moments against $\mathcal{P}_k$, has
vanishing normal-trace moments on the other two edges and vanishing interior moments against
$\mathrm{BDM}_{k-1}$ (for $k \ge 1$), and satisfies the scaled $L^2$ stability bound
$\|\tau\|_{L^2(T)} \le C\,\sqrt{\mathrm{diam}(T)}\,\|r\|_{L^2(e_{T, i_0})}$.

## Main declarations

* `FiniteElement.SimplicialSobolev.exists_ref_physicalRT_edge_trace_lift`: reference-triangle
  moment lifting from $\mathcal{P}_k(\hat{e}_{i_0})$ to $\mathrm{RT}_k(\hat{T})$.
* `FiniteElement.SimplicialSobolev.exists_physicalRT_edge_trace_lift`: shape-regular physical
  triangle Piola dual lifting from $\mathcal{P}_k(e_{T, i_0})$ to $\mathrm{RT}_k(T)$ with uniform
  $L^2(T)$ stability bound.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Integration and Piola Pullback Helpers -/

section Helpers

private lemma integrableOn_refOpenPolyhedron {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refOpenPolyhedron : Set Vec2) volume :=
  (hf.continuousOn.integrableOn_compact isBounded_refOpenPolyhedron.isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_refFacet (i : Fin 3) {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refFacet i) (μHE[1] : Measure Vec2) := by
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩
  obtain ⟨M, hM⟩ := (isCompact_refFacet i).exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_refFacet i)).mpr (Eventually.of_forall hM))).integrable le_rfl

private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Vec2) {S : Set Vec2} (hS_meas : MeasurableSet S) (hS_bdd : IsBounded S)
    [IsFiniteMeasure (μ.restrict S)] (p : ℝ≥0∞) {f : Vec2 → E} (hf : Continuous f) :
    MemLp f p (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma norm_l2_real_sq {μ : Measure Vec2} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private lemma norm_l2_vec2_sq {μ : Measure Vec2} (f : Lp Vec2 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private lemma affineEquiv_fn_eq (Φ : Vec2 ≃ᵃ[ℝ] Vec2) :
    (Φ : Vec2 → Vec2) = fun x ↦ Φ.linear.toContinuousLinearMap x + Φ 0 :=
  funext fun x ↦ by simpa [vadd_eq_add] using Φ.map_vadd (0 : Vec2) x

private lemma hasFDerivWithinAt_affineEquiv (Φ : Vec2 ≃ᵃ[ℝ] Vec2) (s : Set Vec2) (x : Vec2) :
    HasFDerivWithinAt (Φ : Vec2 → Vec2) Φ.linear.toContinuousLinearMap s x := by
  rw [affineEquiv_fn_eq Φ]
  exact (Φ.linear.toContinuousLinearMap.hasFDerivAt.add_const (Φ 0)).hasFDerivWithinAt

private lemma setIntegral_openTriangle_eq_mul_ref (T : Affine.Triangle ℝ Vec2) (g : Vec2 → ℝ) :
    ∫ x in openTriangle T, g x =
      (2 * triangleArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2), g (triangleChart T xhat) := by
  rw [← triangleChart_image_refOpenPolyhedron T,
    integral_image_eq_integral_abs_det_fderiv_smul volume refOpenPolyhedron.isOpen.measurableSet
      (fun xhat _ ↦ hasFDerivWithinAt_affineEquiv (triangleChart T) _ xhat)
      (triangleChart T).injective.injOn g,
    setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_,
    integral_const_mul]
  change |LinearMap.det ((triangleChart T).linear : Vec2 →ₗ[ℝ] Vec2)| • g (triangleChart T xhat) =
    (2 * triangleArea T) * g (triangleChart T xhat)
  rw [abs_det_triangleChart_linear, smul_eq_mul]

private lemma two_mul_area_mul_inv_two_mul_signedArea (T : Affine.Triangle ℝ Vec2) :
    (2 * triangleArea T) * (2 * triangleSignedArea T)⁻¹ = Real.sign (triangleSignedArea T) := by
  have hne : triangleSignedArea T ≠ 0 := triangleSignedArea_ne_zero T
  rw [triangleArea_def, mul_inv, ← mul_assoc, mul_comm (2 : ℝ) |triangleSignedArea T|,
    mul_assoc |triangleSignedArea T|, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, neg_mul, mul_inv_cancel₀ hne]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_inv_cancel₀ hne]

private lemma setIntegral_openTriangle_inner_trianglePiolaPush
    (T : Affine.Triangle ℝ Vec2) (v_hat r : Vec2 → Vec2) :
    ∫ x in openTriangle T, ⟪trianglePiolaPush T v_hat x, r x⟫_ℝ =
      Real.sign (triangleSignedArea T) *
        ∫ xhat in (refOpenPolyhedron : Set Vec2),
          ⟪v_hat xhat,
            (triangleChart T).linear.toContinuousLinearMap.adjoint
              (r (triangleChart T xhat))⟫_ℝ := by
  rw [setIntegral_openTriangle_eq_mul_ref T, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun xhat _ ↦ ?_
  rw [trianglePiolaPush_def, piolaPushVec2_def, AffineEquiv.symm_apply_apply,
    det_triangleChart_linear, inner_smul_left, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_right, ← mul_assoc,
    two_mul_area_mul_inv_two_mul_signedArea T]
  rfl

private lemma refFacet_eq_triangleEdge_refTriangle' (i : Fin 3) :
    refFacet i = triangleEdge refTriangle i := by
  fin_cases i
  · dsimp only [Fin.zero_eta]
    rw [refFacet_zero, triangleEdge_def, show (0 : Fin 3) + 1 = 1 by decide,
      show (0 : Fin 3) + 2 = 2 by decide, refTriangle_points_one, refTriangle_points_two]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1, hsum⟩ ↦
        ⟨x 1, ⟨hx1, by linarith⟩, by ext j; fin_cases j <;> simp; linarith⟩,
      fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith
  · dsimp only [Fin.mk_one]
    rw [refFacet_one, triangleEdge_def, show (1 : Fin 3) + 1 = 2 by decide,
      show (1 : Fin 3) + 2 = 0 by decide, refTriangle_points_two, refTriangle_points_zero]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨1 - x 1, ⟨by linarith [hx1.2], by linarith [hx1.1]⟩,
      by ext j; fin_cases j <;> simp [hx0]⟩, fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith
  · dsimp only [Fin.reduceFinMk]
    rw [refFacet_two, triangleEdge_def, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) + 2 = 1 by decide, refTriangle_points_zero, refTriangle_points_one]
    ext x; simp only [mem_ofPred_eq, segment_eq_image, mem_image, mem_Icc]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ⟨x 0, hx0, by ext j; fin_cases j <;> simp [hx1]⟩,
      fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [← htx, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one, smul_eq_mul] <;>
      linarith

private lemma setIntegral_triangleEdge_eq_mul_refFacet (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (g : Vec2 → ℝ) :
    ∫ y in triangleEdge T i, g y ∂(μHE[1] : Measure Vec2) =
      (triangleEdgeLength T i / triangleEdgeLength refTriangle i) *
        ∫ yhat in refFacet i, g (triangleChart T yhat) ∂(μHE[1] : Measure Vec2) := by
  have habT : T.points (i + 1) ≠ T.points (i + 2) := fun h ↦
    triangleEdgeLength_ne_zero T i (by rw [triangleEdgeLength_def, ← h, sub_self, norm_zero])
  have habR : refTriangle.points (i + 1) ≠ refTriangle.points (i + 2) := fun h ↦
    triangleEdgeLength_ne_zero refTriangle i
      (by rw [triangleEdgeLength_def, ← h, sub_self, norm_zero])
  have hlenR : triangleEdgeLength refTriangle i ≠ 0 := triangleEdgeLength_ne_zero refTriangle i
  rw [triangleEdge_def, refFacet_eq_triangleEdge_refTriangle', triangleEdge_def,
    setIntegral_segment_euclideanHausdorffMeasure_one _ _ habT,
    setIntegral_segment_euclideanHausdorffMeasure_one _ _ habR,
    ← triangleEdgeLength_def, ← triangleEdgeLength_def]
  have hseg (t : ℝ) :
      triangleChart T ((1 - t) • refTriangle.points (i + 1) + t • refTriangle.points (i + 2)) =
        (1 - t) • T.points (i + 1) + t • T.points (i + 2) := by
    simpa only [AffineMap.lineMap_apply_module, AffineEquiv.coe_toAffineMap,
      triangleChart_points] using AffineMap.apply_lineMap (triangleChart T).toAffineMap
        (refTriangle.points (i + 1)) (refTriangle.points (i + 2)) t
  simp_rw [← hseg, smul_eq_mul]; field_simp [hlenR]

private lemma adjoint_chart_comp_mem_physicalBDMSpace {k : ℕ} (Φ : Vec2 ≃ᵃ[ℝ] Vec2)
    {r : Vec2 → Vec2} (hr : r ∈ physicalBDMSpace k) :
    (fun x ↦ Φ.linear.toContinuousLinearMap.adjoint (r (Φ x))) ∈ physicalBDMSpace k := by
  let Aadj := Φ.linear.toContinuousLinearMap.adjoint
  rcases mem_physicalBDMSpace_iff.mp hr with ⟨hr₀, hr₁⟩
  have hc₀ := comp_affineEquiv_mem_polyFunSubmodule hr₀ Φ
  have hc₁ := comp_affineEquiv_mem_polyFunSubmodule hr₁ Φ
  have hcoord (j : Fin 2) : (fun x ↦ Aadj (r (Φ x)) j) =
      (Aadj (vec2 1 0) j) • (fun x ↦ r (Φ x) 0) +
        (Aadj (vec2 0 1) j) • (fun x ↦ r (Φ x) 1) := by
    ext x
    have hv : r (Φ x) = r (Φ x) 0 • vec2 1 0 + r (Φ x) 1 • vec2 0 1 := by
      ext l; fin_cases l <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  exact mem_physicalBDMSpace_iff.mpr ⟨
    hcoord 0 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hc₀) (Submodule.smul_mem _ _ hc₁),
    hcoord 1 ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hc₀) (Submodule.smul_mem _ _ hc₁)⟩

private lemma cauchy_schwarz_refFacet (i : Fin 3) {f g : Vec2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    |∫ y in refFacet i, f y * g y ∂(μHE[1] : Measure Vec2)| ≤
      Real.sqrt (∫ y in refFacet i, (f y) ^ 2 ∂(μHE[1] : Measure Vec2)) *
        Real.sqrt (∫ y in refFacet i, (g y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩
  have hmf := memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i)
    (isBounded_refFacet i) 2 hf
  have hmg := memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i)
    (isBounded_refFacet i) 2 hg
  have h1 : |inner ℝ (hmf.toLp f) (hmg.toLp g)| ≤ ‖hmf.toLp f‖ * ‖hmg.toLp g‖ :=
    abs_real_inner_le_norm _ _
  have hinn : inner ℝ (hmf.toLp f) (hmg.toLp g) =
      ∫ y in refFacet i, f y * g y ∂(μHE[1] : Measure Vec2) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp, hmg.coeFn_toLp] with y hyf hyg
    rw [hyf, hyg, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnf : ‖hmf.toLp f‖ =
      Real.sqrt (∫ y in refFacet i, (f y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_l2_real_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp] with y hy; rw [hy]
  have hng : ‖hmg.toLp g‖ =
      Real.sqrt (∫ y in refFacet i, (g y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_l2_real_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmg.coeFn_toLp] with y hy; rw [hy]
  rwa [hinn, hnf, hng] at h1

end Helpers

/-! ### 2. Reference-Triangle Dual Moment Lifting -/

section ReferenceLift

private def edgePolyBasis (i : Fin 3) (m : ℕ) : Vec2 → ℝ :=
  match i with
  | 0 => fun x ↦ (x 0) ^ m
  | 1 => fun x ↦ (x 1) ^ m
  | 2 => fun x ↦ (x 0) ^ m

private lemma edgePolyBasis_mem_polyFunSubmodule {k : ℕ} (i : Fin 3) (j : Fin (k + 1)) :
    edgePolyBasis i j.1 ∈ Module.polyFunSubmodule Vec2 k := by
  have hmem : ∀ a : Fin 2, MvPolynomial.X a ^ j.1 ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := fun a ↦ by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact (Nat.mul_le_mul_left j.1 (MvPolynomial.totalDegree_X (R := ℝ) a).le).trans (by omega)
  fin_cases i
  · exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.X 0 ^ j.1, hmem 0, fun x ↦ by simp [edgePolyBasis]⟩
  · exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.X 1 ^ j.1, hmem 1, fun x ↦ by simp [edgePolyBasis]⟩
  · exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.X 0 ^ j.1, hmem 0, fun x ↦ by simp [edgePolyBasis]⟩

private lemma exists_eqOn_refFacet_span_edgePolyBasis (k : ℕ) (i : Fin 3)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∃ r ∈ Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ edgePolyBasis i j.1),
      Set.EqOn q r (refFacet i) := by
  let S := Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ edgePolyBasis i j.1)
  obtain ⟨P, hP, hPq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  have hP_span : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp P) ∈
      Submodule.span ℝ {f : Vec2 → ℝ | ∃ s : Fin 2 →₀ ℕ,
        s.degree ≤ k ∧ f = fun x : Vec2 ↦ (x 0) ^ (s 0) * (x 1) ^ (s 1)} := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨s, hs, rfl⟩
      refine Submodule.subset_span ⟨s, hs, funext fun x ↦ ?_⟩
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
    · rw [show (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (0 : MvPolynomial (Fin 2) ℝ)) = 0 from
        funext fun _ ↦ map_zero _]
      exact Submodule.zero_mem _
    · intro p₁ p₂ _ _ ih₁ ih₂
      have hfn : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (p₁ + p₂)) =
          (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₁) +
            fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₂ := by
        funext x; simp
      rw [hfn]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c p₁ _ ih₁
      have hfn : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (c • p₁)) =
          c • fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₁ := by
        funext x; simp [MvPolynomial.smul_eq_C_mul]
      rw [hfn]; exact Submodule.smul_mem _ c ih₁
  rw [show q = fun x : Vec2 ↦ MvPolynomial.eval x.ofLp P from funext hPq]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP_span
  · rintro _ ⟨s, hs, rfl⟩
    have hsum : s 0 + s 1 ≤ k := by
      have hd : s.degree = s 0 + s 1 := by
        simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    fin_cases i
    · have h0 : ∀ (b a : ℕ), a + b ≤ k →
          ∃ r ∈ S, ∀ x : Vec2, x 0 + x 1 = 1 → (x 0) ^ a * (x 1) ^ b = r x := by
        intro b; induction b with
        | zero =>
          intro a ha; refine ⟨edgePolyBasis 0 a, Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩, ?_⟩
          intro x _; simp [edgePolyBasis]
        | succ b ih =>
          intro a hab
          obtain ⟨r₁, hr₁, h₁⟩ := ih a (by omega)
          obtain ⟨r₂, hr₂, h₂⟩ := ih (a + 1) (by omega)
          refine ⟨r₁ - r₂, Submodule.sub_mem S hr₁ hr₂, fun x hx ↦ ?_⟩
          rw [pow_succ, show x 1 = 1 - x 0 by linarith,
            show (x 0) ^ a * ((1 - x 0) ^ b * (1 - x 0)) =
              (x 0) ^ a * (1 - x 0) ^ b - (x 0) ^ (a + 1) * (1 - x 0) ^ b by
              rw [pow_succ]; ring,
            ← show x 1 = 1 - x 0 by linarith, Pi.sub_apply, h₁ x hx, h₂ x hx]
      obtain ⟨r, hr, heq⟩ := h0 (s 1) (s 0) hsum
      exact ⟨r, hr, fun x hx ↦ heq x ((mem_refFacet_zero_iff x).mp hx).2.2⟩
    · by_cases hs0 : s 0 = 0
      · refine ⟨edgePolyBasis 1 (s 1), Submodule.subset_span ⟨⟨s 1, by omega⟩, rfl⟩, ?_⟩
        intro x _; simp [edgePolyBasis, hs0]
      · exact ⟨0, S.zero_mem, fun x hx ↦ by
          simp [((mem_refFacet_one_iff x).mp hx).1, zero_pow hs0]⟩
    · by_cases hs1 : s 1 = 0
      · refine ⟨edgePolyBasis 2 (s 0), Submodule.subset_span ⟨⟨s 0, by omega⟩, rfl⟩, ?_⟩
        intro x _; simp [edgePolyBasis, hs1]
      · exact ⟨0, S.zero_mem, fun x hx ↦ by
          simp [((mem_refFacet_two_iff x).mp hx).2, zero_pow hs1]⟩
  · exact ⟨0, S.zero_mem, fun _ _ ↦ rfl⟩
  · rintro _ _ _ _ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
    exact ⟨r₁ + r₂, S.add_mem hr₁ hr₂, fun x hx ↦ by simp [h₁ hx, h₂ hx]⟩
  · rintro c _ _ ⟨r₁, hr₁, h₁⟩
    exact ⟨c • r₁, S.smul_mem c hr₁, fun x hx ↦ by simp [h₁ hx]⟩

private abbrev RefRTMomentSpace' (k : ℕ) : Type :=
  (Fin 3 → Fin (k + 1) → ℝ) ×
    ((Fin (finrank ℝ (physicalBDMSpace (k - 1))) × PLift (1 ≤ k)) → ℝ)

private lemma finrank_refRTMomentSpace' (k : ℕ) :
    finrank ℝ (RefRTMomentSpace' k) = finrank ℝ (physicalRTSpace k) := by
  classical
  rw [finrank_physicalRTSpace, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  by_cases hk : 1 ≤ k
  · have : Unique (PLift (1 ≤ k)) := ⟨⟨⟨hk⟩⟩, fun _ ↦ rfl⟩
    rw [Fintype.card_unique, mul_one, finrank_physicalBDMSpace,
      show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]; ring
  · have : IsEmpty (PLift (1 ≤ k)) := ⟨fun h ↦ hk h.down⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [Fintype.card_eq_zero, mul_zero]; norm_num

private def refRTMomentEdgeLM (k : ℕ) (i : Fin 3) (j : Fin (k + 1)) :
    physicalRTSpace k →ₗ[ℝ] ℝ where
  toFun v := ∫ y in refFacet i,
    ⟪v.1 y, refNormal i⟫_ℝ * edgePolyBasis i j.1 y ∂(μHE[1] : Measure Vec2)
  map_add' u v := by
    have hu := (contDiff_of_mem_physicalRTSpace u.2).continuous
    have hv := (contDiff_of_mem_physicalRTSpace v.2).continuous
    have hp := (contDiff_of_mem_polyFunSubmodule
      (edgePolyBasis_mem_polyFunSubmodule i j)).continuous
    have hint1 : IntegrableOn (fun y ↦ ⟪u.1 y, refNormal i⟫_ℝ * edgePolyBasis i j.1 y)
        (refFacet i) (μHE[1] : Measure Vec2) :=
      integrableOn_refFacet i ((hu.inner continuous_const).mul hp)
    have hint2 : IntegrableOn (fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ * edgePolyBasis i j.1 y)
        (refFacet i) (μHE[1] : Measure Vec2) :=
      integrableOn_refFacet i ((hv.inner continuous_const).mul hp)
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun (measurableSet_refFacet i) fun y _ ↦ ?_
    rw [Submodule.coe_add, Pi.add_apply, inner_add_left, add_mul]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_refFacet i) fun y _ ↦ ?_
    rw [SetLike.val_smul, Pi.smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private def refRTMomentIntLM (k : ℕ)
    (m : Fin (finrank ℝ (physicalBDMSpace (k - 1))) × PLift (1 ≤ k)) :
    physicalRTSpace k →ₗ[ℝ] ℝ where
  toFun v := ∫ x in (refOpenPolyhedron : Set Vec2),
    ⟪v.1 x, ((Module.finBasis ℝ (physicalBDMSpace (k - 1))) m.1).1 x⟫_ℝ
  map_add' u v := by
    have hu := (contDiff_of_mem_physicalRTSpace u.2).continuous
    have hv := (contDiff_of_mem_physicalRTSpace v.2).continuous
    have hb := (contDiff_of_mem_physicalBDMSpace
      ((Module.finBasis ℝ (physicalBDMSpace (k - 1))) m.1).2).continuous
    rw [← integral_add (integrableOn_refOpenPolyhedron (hu.inner hb))
      (integrableOn_refOpenPolyhedron (hv.inner hb))]
    refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun x _ ↦ ?_
    rw [Submodule.coe_add, Pi.add_apply, inner_add_left]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun x _ ↦ ?_
    rw [SetLike.val_smul, Pi.smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]

private def refRTMomentLM' (k : ℕ) : physicalRTSpace k →ₗ[ℝ] RefRTMomentSpace' k :=
  LinearMap.prod
    (LinearMap.pi fun i : Fin 3 ↦ LinearMap.pi fun j : Fin (k + 1) ↦ refRTMomentEdgeLM k i j)
    (LinearMap.pi fun m ↦ refRTMomentIntLM k m)

private lemma refRTMomentLM'_injective (k : ℕ) : Function.Injective (refRTMomentLM' k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : refRTMomentLM' k v = 0 := LinearMap.mem_ker.mp hv
  have hedge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) = 0 := by
    intro i q hq
    obtain ⟨r, hr, hqr⟩ := exists_eqOn_refFacet_span_edgePolyBasis k i hq
    have hcongr : ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
        ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * r y ∂(μHE[1] : Measure Vec2) :=
      setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [hqr hy]
    rw [hcongr]
    have hv_cont := (contDiff_of_mem_physicalRTSpace v.2).continuous
    suffices h : Continuous r ∧
        ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ * r y ∂(μHE[1] : Measure Vec2) = 0 from h.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨j, rfl⟩
      refine ⟨(contDiff_of_mem_polyFunSubmodule
        (edgePolyBasis_mem_polyFunSubmodule i j)).continuous, ?_⟩
      exact congrFun (congrFun (congrArg Prod.fst hv0) i) j
    · exact ⟨continuous_const, by simp⟩
    · intro g₁ g₂ _ _ ih₁ ih₂
      refine ⟨ih₁.1.add ih₂.1, ?_⟩
      have h1 : IntegrableOn (fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ * g₁ y)
          (refFacet i) (μHE[1] : Measure Vec2) :=
        integrableOn_refFacet i ((hv_cont.inner continuous_const).mul ih₁.1)
      have h2 : IntegrableOn (fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ * g₂ y)
          (refFacet i) (μHE[1] : Measure Vec2) :=
        integrableOn_refFacet i ((hv_cont.inner continuous_const).mul ih₂.1)
      simp_rw [Pi.add_apply, mul_add]
      rw [integral_add h1 h2, ih₁.2, ih₂.2, add_zero]
    · intro c g₁ _ ih₁
      refine ⟨continuous_const.mul ih₁.1, ?_⟩
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      rw [integral_const_mul, ih₁.2, mul_zero]
  have hint : ∀ r : Vec2 → Vec2, (1 ≤ k → r ∈ physicalBDMSpace (k - 1)) → (k = 0 → r = 0) →
      ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v.1 x, r x⟫_ℝ = 0 := by
    intro r hr1 hr0
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [hr0 rfl]; simp
    · let b := Module.finBasis ℝ (physicalBDMSpace (k - 1))
      let rs : physicalBDMSpace (k - 1) := ⟨r, hr1 hk_pos⟩
      have hexp : r = fun x ↦ ∑ m : Fin (finrank ℝ (physicalBDMSpace (k - 1))),
          b.repr rs m • (b m).1 x := by
        funext x
        have h1 := congrFun (congrArg Subtype.val (b.sum_repr rs).symm) x
        rw [Submodule.coe_sum, Finset.sum_apply] at h1
        simpa [Pi.smul_apply, SetLike.val_smul] using h1
      have hv_cont := (contDiff_of_mem_physicalRTSpace v.2).continuous
      have hterm : ∀ m, ∫ x in (refOpenPolyhedron : Set Vec2),
          b.repr rs m * ⟪v.1 x, (b m).1 x⟫_ℝ = 0 := fun m ↦ by
        rw [integral_const_mul]
        have hm0 := congrFun (congrArg Prod.snd hv0) (m, ⟨hk_pos⟩)
        change ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v.1 x, (b m).1 x⟫_ℝ = 0 at hm0
        rw [hm0, mul_zero]
      have hint_sum : ∫ x in (refOpenPolyhedron : Set Vec2),
          (∑ m, b.repr rs m * ⟪v.1 x, (b m).1 x⟫_ℝ) =
          ∑ m, ∫ x in (refOpenPolyhedron : Set Vec2), b.repr rs m * ⟪v.1 x, (b m).1 x⟫_ℝ := by
        refine integral_finsetSum Finset.univ fun m _ ↦ ?_
        have hb_cont := (contDiff_of_mem_physicalBDMSpace (b m).2).continuous
        exact integrableOn_refOpenPolyhedron (continuous_const.mul (hv_cont.inner hb_cont))
      rw [← Finset.sum_eq_zero (fun m _ ↦ hterm m), ← hint_sum]
      refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun x _ ↦ ?_
      conv_lhs => rw [hexp]
      simp_rw [inner_sum, real_inner_smul_right]
  exact Subtype.ext (eq_zero_of_ref_rt_moments_eq_zero v.2 hedge hint)

/-- **Reference-triangle $\mathrm{RT}_k$ edge-trace lifting** (`\label{lem:ss-ref-rt-edge-lift}`):
for any `k : ℕ`, reference edge index `i₀ : Fin 3`, and `q_hat ∈ Module.polyFunSubmodule Vec2 k`,
there exists `τ_hat ∈ physicalRTSpace k` reproducing the `L²(refFacet i₀)` inner product with
`q_hat` against `Module.polyFunSubmodule Vec2 k`, while annihilating all normal-trace moments on
`refFacet i` (`i ≠ i₀`) and all interior `L²` moments against `physicalBDMSpace (k - 1)` when
`1 ≤ k`. -/
theorem exists_ref_physicalRT_edge_trace_lift (k : ℕ) (i₀ : Fin 3)
    {q_hat : Vec2 → ℝ} (hq_hat : q_hat ∈ Module.polyFunSubmodule Vec2 k) :
    ∃ τ_hat ∈ physicalRTSpace k,
      (∀ q ∈ Module.polyFunSubmodule Vec2 k,
        ∫ yhat in refFacet i₀, ⟪τ_hat yhat, refNormal i₀⟫_ℝ * q yhat ∂(μHE[1] : Measure Vec2) =
          ∫ yhat in refFacet i₀, q_hat yhat * q yhat ∂(μHE[1] : Measure Vec2)) ∧
      (∀ i : Fin 3, i ≠ i₀ → ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        ∫ yhat in refFacet i, ⟪τ_hat yhat, refNormal i⟫_ℝ * q yhat ∂(μHE[1] : Measure Vec2) =
          0) ∧
      (1 ≤ k → ∀ w ∈ physicalBDMSpace (k - 1),
        ∫ xhat in (refOpenPolyhedron : Set Vec2), ⟪τ_hat xhat, w xhat⟫_ℝ = 0) := by
  classical
  have hsurj : Function.Surjective (refRTMomentLM' k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_refRTMomentSpace' k).symm).mp (refRTMomentLM'_injective k)
  let target : RefRTMomentSpace' k :=
    (fun i j ↦ if i = i₀ then ∫ yhat in refFacet i₀,
        q_hat yhat * edgePolyBasis i₀ j.1 yhat ∂(μHE[1] : Measure Vec2) else 0,
      fun _ ↦ 0)
  obtain ⟨τ_hat, hτ⟩ := hsurj target
  have hτ_fst : ∀ i j, ∫ yhat in refFacet i,
      ⟪τ_hat.1 yhat, refNormal i⟫_ℝ * edgePolyBasis i j.1 yhat ∂(μHE[1] : Measure Vec2) =
      target.1 i j := fun i j ↦ congrFun (congrFun (congrArg Prod.fst hτ) i) j
  have hedge_span : ∀ i (F : Vec2 → ℝ), Continuous F →
      (∀ j : Fin (k + 1), ∫ yhat in refFacet i,
        F yhat * edgePolyBasis i j.1 yhat ∂(μHE[1] : Measure Vec2) = 0) →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        ∫ yhat in refFacet i, F yhat * q yhat ∂(μHE[1] : Measure Vec2) = 0 := by
    intro i F hF hgen q hq
    obtain ⟨r, hr, hqr⟩ := exists_eqOn_refFacet_span_edgePolyBasis k i hq
    rw [setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [hqr hy]]
    suffices h : Continuous r ∧
        ∫ yhat in refFacet i, F yhat * r yhat ∂(μHE[1] : Measure Vec2) = 0 from h.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨j, rfl⟩
      exact ⟨(contDiff_of_mem_polyFunSubmodule
        (edgePolyBasis_mem_polyFunSubmodule i j)).continuous, hgen j⟩
    · exact ⟨continuous_const, by simp⟩
    · intro g₁ g₂ _ _ ih₁ ih₂; refine ⟨ih₁.1.add ih₂.1, ?_⟩
      have h1 : IntegrableOn (fun y ↦ F y * g₁ y) (refFacet i) (μHE[1] : Measure Vec2) :=
        integrableOn_refFacet i (hF.mul ih₁.1)
      have h2 : IntegrableOn (fun y ↦ F y * g₂ y) (refFacet i) (μHE[1] : Measure Vec2) :=
        integrableOn_refFacet i (hF.mul ih₂.1)
      simp_rw [Pi.add_apply, mul_add]
      rw [integral_add h1 h2, ih₁.2, ih₂.2, add_zero]
    · intro c g₁ _ ih₁; refine ⟨continuous_const.mul ih₁.1, ?_⟩
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      rw [integral_const_mul, ih₁.2, mul_zero]
  have hτ_cd := (contDiff_of_mem_physicalRTSpace τ_hat.2).continuous
  have hq_cd := (contDiff_of_mem_polyFunSubmodule hq_hat).continuous
  refine ⟨τ_hat.1, τ_hat.2, ?_, ?_, ?_⟩
  · intro q hq
    have hb_cd : ∀ j : Fin (k + 1),
        Continuous (edgePolyBasis i₀ j.1) := fun j ↦
      (contDiff_of_mem_polyFunSubmodule (edgePolyBasis_mem_polyFunSubmodule i₀ j)).continuous
    have hF0 := hedge_span i₀ (fun y ↦ ⟪τ_hat.1 y, refNormal i₀⟫_ℝ - q_hat y)
      ((hτ_cd.inner continuous_const).sub hq_cd) (fun j ↦ by
        have h1 : IntegrableOn (fun y ↦ ⟪τ_hat.1 y, refNormal i₀⟫_ℝ * edgePolyBasis i₀ j.1 y)
            (refFacet i₀) (μHE[1] : Measure Vec2) :=
          integrableOn_refFacet i₀ ((hτ_cd.inner continuous_const).mul (hb_cd j))
        have h2 : IntegrableOn (fun y ↦ q_hat y * edgePolyBasis i₀ j.1 y)
            (refFacet i₀) (μHE[1] : Measure Vec2) :=
          integrableOn_refFacet i₀ (hq_cd.mul (hb_cd j))
        simp_rw [sub_mul]
        rw [integral_sub h1 h2]
        have h := hτ_fst i₀ j
        simp only [target, ↓reduceIte] at h
        linarith) q hq
    have h1q : IntegrableOn (fun y ↦ ⟪τ_hat.1 y, refNormal i₀⟫_ℝ * q y)
        (refFacet i₀) (μHE[1] : Measure Vec2) :=
      integrableOn_refFacet i₀ ((hτ_cd.inner continuous_const).mul
        (contDiff_of_mem_polyFunSubmodule hq).continuous)
    have h2q : IntegrableOn (fun y ↦ q_hat y * q y)
        (refFacet i₀) (μHE[1] : Measure Vec2) :=
      integrableOn_refFacet i₀ (hq_cd.mul (contDiff_of_mem_polyFunSubmodule hq).continuous)
    simp_rw [sub_mul] at hF0
    rw [integral_sub h1q h2q] at hF0
    linarith
  · intro i hne q hq
    exact hedge_span i (fun y ↦ ⟪τ_hat.1 y, refNormal i⟫_ℝ) (hτ_cd.inner continuous_const)
      (fun j ↦ by have h := hτ_fst i j; simpa [target, hne] using h) q hq
  · intro hk w hw
    let b := Module.finBasis ℝ (physicalBDMSpace (k - 1))
    let rs : physicalBDMSpace (k - 1) := ⟨w, hw⟩
    have hexp : w = fun x ↦ ∑ m : Fin (finrank ℝ (physicalBDMSpace (k - 1))),
        b.repr rs m • (b m).1 x := by
      funext x
      have h1 := congrFun (congrArg Subtype.val (b.sum_repr rs).symm) x
      rw [Submodule.coe_sum, Finset.sum_apply] at h1
      simpa [Pi.smul_apply, SetLike.val_smul] using h1
    have hterm : ∀ m, ∫ x in (refOpenPolyhedron : Set Vec2),
        b.repr rs m * ⟪τ_hat.1 x, (b m).1 x⟫_ℝ = 0 := fun m ↦ by
      rw [integral_const_mul]
      have hm0 := congrFun (congrArg Prod.snd hτ) (m, ⟨hk⟩)
      change ∫ x in (refOpenPolyhedron : Set Vec2), ⟪τ_hat.1 x, (b m).1 x⟫_ℝ = 0 at hm0
      rw [hm0, mul_zero]
    have hint_sum : ∫ x in (refOpenPolyhedron : Set Vec2),
        (∑ m, b.repr rs m * ⟪τ_hat.1 x, (b m).1 x⟫_ℝ) =
        ∑ m, ∫ x in (refOpenPolyhedron : Set Vec2), b.repr rs m * ⟪τ_hat.1 x, (b m).1 x⟫_ℝ := by
      refine integral_finsetSum Finset.univ fun m _ ↦ ?_
      have hb_cont := (contDiff_of_mem_physicalBDMSpace (b m).2).continuous
      exact integrableOn_refOpenPolyhedron (continuous_const.mul (hτ_cd.inner hb_cont))
    rw [← Finset.sum_eq_zero (fun m _ ↦ hterm m), ← hint_sum]
    refine setIntegral_congr_fun refOpenPolyhedron.isOpen.measurableSet fun x _ ↦ ?_
    conv_lhs => rw [hexp]
    simp_rw [inner_sum, real_inner_smul_right]

end ReferenceLift

/-! ### 3. Shape-Regular Physical-Triangle Edge-Trace Dual Lifting -/

section PhysicalLift

/-- **Shape-regular physical-triangle $\mathrm{RT}_k$ edge-trace dual lifting**
(`\label{thm:ss-physical-rt-edge-lift}`): for any `k : ℕ` and `σ > 0`, there exists `C > 0`
depending only on `k` and `σ` such that on every `σ`-shape-regular triangle `T`, edge index
`i₀ : Fin 3`, and edge trace polynomial `r ∈ Module.polyFunSubmodule Vec2 k`, there exists
`τ ∈ physicalRTSpace k` reproducing the edge-`i₀` normal-trace moments of `r`, vanishing on all
other edge normal traces and all interior `physicalBDMSpace (k - 1)` moments (for `1 ≤ k`), and
satisfying `√(∫_T ‖τ‖^2) ≤ C * √(diam T) * √(∫_{e_{i₀}} r^2 ∂μHE[1])`. -/
theorem exists_physicalRT_edge_trace_lift (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (i₀ : Fin 3) {r : Vec2 → ℝ}, r ∈ Module.polyFunSubmodule Vec2 k →
        ∃ τ ∈ physicalRTSpace k,
          (∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i₀, ⟪τ y, triangleNormal T i₀⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) =
              ∫ y in triangleEdge T i₀, r y * q y ∂(μHE[1] : Measure Vec2)) ∧
          (∀ i : Fin 3, i ≠ i₀ → ∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i, ⟪τ y, triangleNormal T i⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) = 0) ∧
          (1 ≤ k → ∀ w ∈ physicalBDMSpace (k - 1),
            ∫ x in openTriangle T, ⟪τ x, w x⟫_ℝ = 0) ∧
          Real.sqrt (∫ x in openTriangle T, ‖τ x‖ ^ 2) ≤
            C * Real.sqrt (triangleDiam T) *
              Real.sqrt (∫ y in triangleEdge T i₀, (r y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
  classical
  obtain ⟨C_BF, hC_BF, hBF⟩ := exists_triangle_brezziFortin_dual_bound k hσ
  refine ⟨C_BF, hC_BF, fun {T} hregT i₀ {r} hr_mem ↦ ?_⟩
  let q_hat : Vec2 → ℝ := r ∘ triangleChart T
  have hq_mem : q_hat ∈ Module.polyFunSubmodule Vec2 k :=
    comp_affineEquiv_mem_polyFunSubmodule hr_mem (triangleChart T)
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq_mem).continuous
  obtain ⟨τ_hat, hτ_hat, hτ_i0, hτ_ne, hτ_int⟩ :=
    exists_ref_physicalRT_edge_trace_lift k i₀ hq_mem
  let sgn : ℝ := Real.sign (triangleSignedArea T)
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]
    rcases lt_or_gt_of_ne (triangleSignedArea_ne_zero T) with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  let τ₀ : Vec2 → Vec2 := sgn • trianglePiolaPush T τ_hat
  have hτ₀_mem : τ₀ ∈ physicalRTSpace k :=
    Submodule.smul_mem _ sgn (trianglePiolaPush_mem_physicalRTSpace_iff.mpr hτ_hat)
  have hpush_moment : ∀ (i : Fin 3) (q : Vec2 → ℝ),
      ∫ y in triangleEdge T i, ⟪τ₀ y, triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) =
        ∫ yhat in refFacet i, ⟪τ_hat yhat, refNormal i⟫_ℝ * (q ∘ triangleChart T) yhat
          ∂(μHE[1] : Measure Vec2) := fun i q ↦ by
    have hfun : (fun y ↦ ⟪τ₀ y, triangleNormal T i⟫_ℝ * q y) =
        fun y ↦ sgn * (⟪trianglePiolaPush T τ_hat y, triangleNormal T i⟫_ℝ * q y) :=
      funext fun y ↦ by dsimp only [τ₀]; rw [Pi.smul_apply, real_inner_smul_left]; ring
    rw [hfun, integral_const_mul, setIntegral_triangleEdge_inner_triangleNormal_trianglePiolaPush,
      ← mul_assoc, ← sq, hsgn_sq, one_mul]
    rfl
  let c : ℝ := triangleEdgeLength refTriangle i₀ / triangleEdgeLength T i₀
  have hc_pos : 0 < c :=
    div_pos (triangleEdgeLength_pos refTriangle i₀) (triangleEdgeLength_pos T i₀)
  let N₀ : ℝ := Real.sqrt (∫ y in triangleEdge T i₀, (r y) ^ 2 ∂(μHE[1] : Measure Vec2))
  have hN₀_sq : N₀ ^ 2 = ∫ y in triangleEdge T i₀, (r y) ^ 2 ∂(μHE[1] : Measure Vec2) :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hq_norm_sq : ∫ yhat in refFacet i₀, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2) =
      c * N₀ ^ 2 := by
    rw [hN₀_sq, setIntegral_triangleEdge_eq_mul_refFacet T i₀]
    dsimp only [c, q_hat]
    field_simp [(triangleEdgeLength_pos refTriangle i₀).ne',
      (triangleEdgeLength_pos T i₀).ne']
    rfl
  let M : Fin 3 → ℝ := fun i ↦ if i = i₀ then c * N₀ else 0
  have hM_edge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      |∫ y in triangleEdge T i, ⟪τ₀ y, triangleNormal T i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2)| ≤
        M i * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
    intro i q hq
    rw [hpush_moment i q]
    by_cases hi : i = i₀
    · subst hi
      have hq_hat : (q ∘ triangleChart T) ∈ Module.polyFunSubmodule Vec2 k :=
        comp_affineEquiv_mem_polyFunSubmodule hq (triangleChart T)
      rw [hτ_i0 (q ∘ triangleChart T) hq_hat]
      have hcs := cauchy_schwarz_refFacet i hq_cont
        ((contDiff_of_mem_polyFunSubmodule hq).continuous.comp
          (contDiff_affineEquiv (triangleChart T)).continuous)
      have hq1 : Real.sqrt (∫ yhat in refFacet i, (q_hat yhat) ^ 2 ∂(μHE[1] : Measure Vec2)) =
          Real.sqrt c * N₀ := by
        rw [hq_norm_sq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
      have hq2 : Real.sqrt (∫ yhat in refFacet i, ((q ∘ triangleChart T) yhat) ^ 2
            ∂(μHE[1] : Measure Vec2)) =
          Real.sqrt c * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2
            ∂(μHE[1] : Measure Vec2)) := by
        have hrhs : ∫ yhat in refFacet i, ((q ∘ triangleChart T) yhat) ^ 2
              ∂(μHE[1] : Measure Vec2) =
            c * ∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2) := by
          rw [setIntegral_triangleEdge_eq_mul_refFacet T i (fun y ↦ (q y) ^ 2)]
          dsimp only [c, Function.comp_apply]
          field_simp [(triangleEdgeLength_pos refTriangle i).ne',
            (triangleEdgeLength_pos T i).ne']
        rw [hrhs, Real.sqrt_mul hc_pos.le]
      refine hcs.trans_eq ?_
      rw [hq1, hq2]; simp only [M, ↓reduceIte]
      calc (Real.sqrt c * N₀) *
            (Real.sqrt c * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2
              ∂(μHE[1] : Measure Vec2)))
          = (Real.sqrt c * Real.sqrt c) * N₀ *
              Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by ring
        _ = (c * N₀) * Real.sqrt (∫ y in triangleEdge T i, (q y) ^ 2
              ∂(μHE[1] : Measure Vec2)) := by rw [Real.mul_self_sqrt hc_pos.le]
    · rw [hτ_ne i hi (q ∘ triangleChart T) (comp_affineEquiv_mem_polyFunSubmodule hq _),
        abs_zero]
      simp [M, hi]
  have hM_int : 1 ≤ k → ∀ (w : Vec2 → Vec2), w ∈ physicalBDMSpace (k - 1) →
      |∫ x in openTriangle T, ⟪τ₀ x, w x⟫_ℝ| ≤
        (0 : ℝ) * Real.sqrt (∫ x in openTriangle T, ‖w x‖ ^ 2) := fun hk w hw ↦ by
    have hfun : (fun x ↦ ⟪τ₀ x, w x⟫_ℝ) =
        fun x ↦ sgn * ⟪trianglePiolaPush T τ_hat x, w x⟫_ℝ := funext fun x ↦ by
      dsimp only [τ₀]; rw [Pi.smul_apply, real_inner_smul_left]
    rw [hfun, integral_const_mul, setIntegral_openTriangle_inner_trianglePiolaPush]
    have h0 := hτ_int hk _ (adjoint_chart_comp_mem_physicalBDMSpace (triangleChart T) hw)
    rw [h0, mul_zero, mul_zero, abs_zero, zero_mul]
  have hBF_tau : Real.sqrt (∫ x in openTriangle T, ‖τ₀ x‖ ^ 2) ≤
      C_BF * (Real.sqrt (triangleDiam T) * (c * N₀)) := by
    have h1 := hBF hregT τ₀ hτ₀_mem M 0 hM_edge hM_int
    have hsumM : ∑ i : Fin 3, M i = c * N₀ := by simp [M]
    rw [hsumM] at h1
    split_ifs at h1 with hk
    · simpa only [add_zero] using h1
    · simpa only [add_zero] using h1
  let τ : Vec2 → Vec2 := c⁻¹ • τ₀
  have hτ_mem : τ ∈ physicalRTSpace k := Submodule.smul_mem _ c⁻¹ hτ₀_mem
  refine ⟨τ, hτ_mem, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hinner : (fun y ↦ ⟪τ y, triangleNormal T i₀⟫_ℝ * q y) =
        fun y ↦ c⁻¹ * (⟪τ₀ y, triangleNormal T i₀⟫_ℝ * q y) := funext fun y ↦ by
      dsimp only [τ]; rw [Pi.smul_apply, real_inner_smul_left]; ring
    rw [hinner, integral_const_mul, hpush_moment i₀ q,
      hτ_i0 (q ∘ triangleChart T) (comp_affineEquiv_mem_polyFunSubmodule hq _),
      setIntegral_triangleEdge_eq_mul_refFacet T i₀]
    dsimp only [c, q_hat, Function.comp_apply]
    field_simp [(triangleEdgeLength_pos refTriangle i₀).ne',
      (triangleEdgeLength_pos T i₀).ne']
  · intro i hi q hq
    have hinner : (fun y ↦ ⟪τ y, triangleNormal T i⟫_ℝ * q y) =
        fun y ↦ c⁻¹ * (⟪τ₀ y, triangleNormal T i⟫_ℝ * q y) := funext fun y ↦ by
      dsimp only [τ]; rw [Pi.smul_apply, real_inner_smul_left]; ring
    rw [hinner, integral_const_mul, hpush_moment i q,
      hτ_ne i hi (q ∘ triangleChart T) (comp_affineEquiv_mem_polyFunSubmodule hq _), mul_zero]
  · intro hk w hw
    have hfun : (fun x ↦ ⟪τ x, w x⟫_ℝ) = fun x ↦ c⁻¹ * ⟪τ₀ x, w x⟫_ℝ := funext fun x ↦ by
      dsimp only [τ]; rw [Pi.smul_apply, real_inner_smul_left]
    have h0 := hM_int hk w hw
    rw [zero_mul, abs_nonpos_iff] at h0
    rw [hfun, integral_const_mul, h0, mul_zero]
  · have hnorm_sq : (fun x ↦ ‖τ x‖ ^ 2) = fun x ↦ (c⁻¹) ^ 2 * ‖τ₀ x‖ ^ 2 := funext fun x ↦ by
      dsimp only [τ]; rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm_sq, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)]
    calc c⁻¹ * Real.sqrt (∫ x in openTriangle T, ‖τ₀ x‖ ^ 2)
        ≤ c⁻¹ * (C_BF * (Real.sqrt (triangleDiam T) * (c * N₀))) :=
          mul_le_mul_of_nonneg_left hBF_tau (inv_nonneg.mpr hc_pos.le)
      _ = C_BF * Real.sqrt (triangleDiam T) * N₀ := by field_simp [hc_pos.ne']

end PhysicalLift

end FiniteElement.SimplicialSobolev

end
