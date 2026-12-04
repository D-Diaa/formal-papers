module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.BubbleStability

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cell-Wise Discrete Weak Gradient Norm Equivalence on Nonconvex Polygonal Elements

This module establishes the two-sided cell-wise equivalence between the discrete weak gradient norm
`‖∇_{w,r,T} v‖_{T°}^2` and the discrete $H^1$ seminorm
`‖∇v_0‖_{T°}^2 + h_T^{-1} ‖v_0 - v_b‖_{∂T}^2` on simple planar polygonal finite elements
`T : PolygonalElement N` (`3 ≤ N`) without convexity constraints (Wang 2025, Lemma 4.2):

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_cell_discreteWeakGrad_equiv`:
  assuming `IsStarBallRegular` and `HasSeparatedEdgeLines T.poly hT δ`, for every `0 ≤ q ≤ k` and
  `r ≥ 2 * N + k - 1`, there exist constants `C₁ > 0` and `C₂ > 0` depending only on
  `N, k, ρ, δ, r` such that
  `C₁ (‖∇v_0‖_{T°}^2 + h_T^{-1} ‖v_0 - v_b‖_{∂T}^2) ≤ ‖∇_{w,r,T} v‖_{T°}^2 ≤
   C₂ (‖∇v_0‖_{T°}^2 + h_T^{-1} ‖v_0 - v_b‖_{∂T}^2)` for all `v = {v_0, v_b}` with
  `v_0 ∈ P_k(ℝ²)` and `v_b|_{e_i} ∈ P_q(e_i)`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_cell_discreteWeakGrad_equiv`.
-/

public section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open MeasureTheory Set
open scoped InnerProductSpace

section DiscreteGradientNorm

variable {N : ℕ}

private lemma setIntegral_add_fun {s : Set Vec2} {f g : Vec2 → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) :
    (∫ x in s, (f x + g x)) = (∫ x in s, f x) + ∫ x in s, g x :=
  integral_add hf hg

private lemma intervalIntegral_add_fun {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, (f t + g t)) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  intervalIntegral.integral_add hf hg

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integrableOn_cell_of_continuous (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f T.interiorSet volume :=
  hf.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure

private lemma continuous_of_mem_poly {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) : Continuous p :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous

private lemma continuous_vecPolyCell {T : PolygonalElement N} {hne : T.interiorSet.Nonempty}
    {r : ℕ} (χ : VecPolyCell T hne r) : Continuous χ.toFun := by
  have hmem := mem_vecPolySubmodule_iff.mp χ.mem_vecPoly
  have heq : χ.toFun = fun x ↦ (χ.toFun x 0) • EuclideanSpace.single 0 1 +
      (χ.toFun x 1) • EuclideanSpace.single 1 1 := funext fun x ↦ by
    ext i; fin_cases i <;> simp
  rw [heq]; exact ((continuous_of_mem_poly hmem.1).smul continuous_const).add
    ((continuous_of_mem_poly hmem.2).smul continuous_const)

private lemma continuous_gradVec {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradVec u) := by
  have h0 : Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single 0 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single 1 1)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have heq : gradVec u = fun x ↦
      (fderiv ℝ u x (EuclideanSpace.single 0 1)) • EuclideanSpace.single 0 1 +
      (fderiv ℝ u x (EuclideanSpace.single 1 1)) • EuclideanSpace.single 1 1 := funext fun x ↦ by
    ext i; fin_cases i <;> simp [gradVec_def]
  rw [heq]; exact (h0.smul continuous_const).add (h1.smul continuous_const)

private lemma norm_edgeTangent_of_isSimple {poly : Polygon Vec2 N} (hs : poly.IsSimple ℝ)
    (i : Fin N) : ‖edgeTangent poly i‖ = 1 := by
  have hlen : 0 < edgeLength poly i := edgeLength_pos_of_isSimple hs i
  rw [edgeTangent_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlen.le),
    ← edgeLength_def, inv_mul_cancel₀ hlen.ne']

private lemma mem_edgeSet_segment (poly : Polygon Vec2 N) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • poly i + t • poly (finRotate N i) ∈ poly.edgeSet ℝ i := by
  rw [Polygon.edgeSet]; refine ⟨t, ht, ?_⟩; rw [AffineMap.lineMap_apply_module']; module

private lemma homothety_image_closedBall (x₀ : Vec2) {hT : ℝ} (hhT : 0 < hT) {R : ℝ} :
    homothetyAffineEquiv x₀ hhT.ne' '' Metric.closedBall 0 R = Metric.closedBall x₀ (R * hT) := by
  ext x; simp only [mem_image, Metric.mem_closedBall, dist_eq_norm, homothetyAffineEquiv_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [sub_zero] at hu
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhT.le, mul_comm R]
    exact mul_le_mul_of_nonneg_left hu hhT.le
  · intro hx; refine ⟨hT⁻¹ • (x - x₀), ?_, ?_⟩
    · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hhT.le)]
      calc hT⁻¹ * ‖x - x₀‖ ≤ hT⁻¹ * (R * hT) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hhT.le)
        _ = R := by field_simp [hhT.ne']
    · rw [smul_smul, mul_inv_cancel₀ hhT.ne', one_smul, add_sub_cancel]

private lemma volume_real_homothety_image (x₀ : Vec2) {hT : ℝ} (hhT : 0 < hT) (s : Set Vec2) :
    volume.real (homothetyAffineEquiv x₀ hhT.ne' '' s) = hT ^ 2 * volume.real s := by
  let A := homothetyAffineEquiv x₀ hhT.ne'
  rw [Measure.real, Measure.real]
  have htr : A '' s = (fun y ↦ -(A 0) + y) ⁻¹' ((A.linear : Vec2 →ₗ[ℝ] Vec2) '' s) := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + A u; rw [hv]; abel
    · rintro ⟨u, hu, hzu⟩; refine ⟨u, hu, ?_⟩
      have hv := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
      change A.linear u = -(A 0) + z at hzu; rw [hv]
      have : A 0 + A.linear u = A 0 + (-(A 0) + z) := congrArg (A 0 + ·) hzu
      simpa [add_comm] using this
  have hdet : |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)| = hT ^ 2 := by
    have hlin : (A.linear : Vec2 →ₗ[ℝ] Vec2) = hT • LinearMap.id := by
      ext u i
      have h0 := A.map_vadd (0 : Vec2) u; rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
      have h2 : A.linear u = A u - A 0 := by rw [h0, add_sub_cancel_right]
      simpa [A, homothetyAffineEquiv_apply] using congrArg (fun v : Vec2 ↦ v i) h2
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hhT.le 2)]
  rw [htr, measure_preimage_add, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hdet]

private lemma lineMap_eq_convexCombo (a b : Vec2) (t : ℝ) :
    AffineMap.lineMap a b t = (1 - t) • a + t • b := by
  rw [AffineMap.lineMap_apply_module']; module

private lemma seg_mem_edgeSet_uIcc (poly : Polygon Vec2 N) (i : Fin N) {t : ℝ}
    (ht : t ∈ uIcc (0 : ℝ) 1) :
    (1 - t) • poly i + t • poly (finRotate N i) ∈ poly.edgeSet ℝ i :=
  mem_edgeSet_segment poly i (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)

private lemma continuous_edge_seg (T : PolygonalElement N) (i : Fin N) :
    Continuous (fun t : ℝ ↦ (1 - t) • T.poly i + t • T.poly (finRotate N i)) :=
  ((continuous_const.sub continuous_id').smul (continuous_const (y := T.poly i))).add
    (continuous_id'.smul (continuous_const (y := T.poly (finRotate N i))))

private lemma vecPolyCell_inner_le_sqrt_mul_sqrt {T : PolygonalElement N}
    {hne : T.interiorSet.Nonempty} {r : ℕ} (φ ψ : VecPolyCell T hne r) :
    cellVecInner T φ.toFun ψ.toFun ≤
      Real.sqrt (cellVecNormSq T φ.toFun) * Real.sqrt (cellVecNormSq T ψ.toFun) := by
  have hinner := real_inner_le_norm φ ψ
  have hnorm_eq : ∀ χ : VecPolyCell T hne r, ‖χ‖ = Real.sqrt (cellVecNormSq T χ.toFun) := fun χ ↦ by
    rw [norm_eq_sqrt_real_inner, VecPolyCell.inner_eq_cellVecInner, cellVecInner_self_eq_normSq]
  rwa [VecPolyCell.inner_eq_cellVecInner, hnorm_eq, hnorm_eq] at hinner

private noncomputable def unitIntervalInner (f g : Polynomial ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f.eval t * g.eval t

private lemma continuous_eq_zero_on_Icc_of_intervalIntegral_sq_eq_zero {g : ℝ → ℝ}
    (hg : Continuous g) (hint : (∫ t in (0 : ℝ)..1, g t ^ 2) = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : g t = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one] at hint
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((hg.pow 2).intervalIntegrable 0 1).1).mp hint
  have hzero_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, g s = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    intro s hs; by_contra hne0
    have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {u | 0 < g u ^ 2}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (hg.pow 2))
    have hsub : Ioo (0 : ℝ) 1 ∩ {u | 0 < g u ^ 2} ⊆
        {y | ¬(y ∈ Ioc (0 : ℝ) 1 → g y ^ 2 = 0)} := fun y hy h ↦
      hy.2.ne' (h (Ioo_subset_Ioc_self hy.1))
    exact (hopen.measure_pos volume ⟨s, hs, sq_pos_of_ne_zero hne0⟩).ne'
      (measure_mono_null hsub (ae_iff.mp hae))
  have hmem_cl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  exact (isClosed_eq hg continuous_const).closure_subset_iff.mpr hzero_Ioo hmem_cl

private lemma unitIntervalInner_eq_zero_iff {q : ℕ} {f : Polynomial.degreeLE ℝ q} :
    unitIntervalInner f.1 f.1 = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp [unitIntervalInner]⟩
  have hsq : (∫ t in (0 : ℝ)..1, (f.1.eval t) ^ 2) = 0 := by
    simpa [unitIntervalInner, sq] using h0
  have hzero_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, f.1.eval t = 0 := fun t ht ↦
    continuous_eq_zero_on_Icc_of_intervalIntegral_sq_eq_zero f.1.continuous hsq
      (Ioo_subset_Icc_self ht)
  have hfun0 : (fun t ↦ f.1.eval t) = 0 :=
    polyFunSubmodule_eq_zero_of_eqOn_zero (by rw [interior_Ioo]; exact ⟨1 / 2, by norm_num⟩)
      (Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨f.1, f.2, fun _ ↦ rfl⟩) hzero_Ioo
  exact Subtype.ext (Polynomial.funext fun t ↦ by simpa using congrFun hfun0 t)

@[instance_reducible]
private noncomputable def unitIntervalInnerCore (q : ℕ) :
    InnerProductSpace.Core ℝ (Polynomial.degreeLE ℝ q) where
  inner f g := unitIntervalInner f.1 g.1
  conj_inner_symm _ _ := by simp [unitIntervalInner, mul_comm]
  re_inner_nonneg f := by
    simpa [unitIntervalInner] using
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ mul_self_nonneg (f.1.eval t)
  definite _ h0 := unitIntervalInner_eq_zero_iff.mp h0
  add_left f₁ f₂ g := by
    simp only [unitIntervalInner, Submodule.coe_add, Polynomial.eval_add, add_mul]
    exact intervalIntegral_add_fun
      ((f₁.1.continuous.mul g.1.continuous).intervalIntegrable 0 1)
      ((f₂.1.continuous.mul g.1.continuous).intervalIntegrable 0 1)
  smul_left _ _ c := by
    simp only [unitIntervalInner, Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul,
      conj_trivial, mul_assoc, intervalIntegral.integral_const_mul]

private noncomputable instance instNormedAddCommGroupDegreeLE (q : ℕ) :
    NormedAddCommGroup (Polynomial.degreeLE ℝ q) :=
  (unitIntervalInnerCore q).toNormedAddCommGroup

private noncomputable instance instInnerProductSpaceDegreeLE (q : ℕ) :
    InnerProductSpace ℝ (Polynomial.degreeLE ℝ q) :=
  InnerProductSpace.ofCore (unitIntervalInnerCore q).toCore

private noncomputable instance instFiniteDimensionalDegreeLE (q : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℝ q) := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℝ (q + 1)).symm

private lemma abs_normEdgeLinear_eq (T : PolygonalElement N) {hT : ℝ} (hhT : 0 < hT)
    (j : Fin N) (x : Vec2) :
    |T.normEdgeLinear hT j x| = hT⁻¹ * |edgeLineFunc T.poly j x| := by
  have h1 : |T.orientationSign| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, T.orientationSign_sq, one_pow])
  rw [PolygonalElement.normEdgeLinear_def, PolygonalElement.outNormal_def, edgeLineFunc_def,
    inner_smul_right, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hhT.le), h1, one_mul]

private lemma edgeLength_ge_of_hasSeparatedEdgeLines {N : ℕ} (hN : 3 ≤ N)
    {poly : Polygon Vec2 N} {hT δ : ℝ} (hhT : 0 < hT) (hsep : HasSeparatedEdgeLines poly hT δ)
    (i : Fin N) :
    δ * hT ≤ edgeLength poly i := by
  let m : Fin N := (finRotate N).symm i
  have hmi : m ≠ i := by
    intro h
    have hrot : finRotate N i = i := by calc finRotate N i = finRotate N m := by rw [h]
      _ = i := (finRotate N).apply_symm_apply i
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
    rcases i with ⟨iv, hiv⟩
    by_cases hlast : iv < n + 2
    · have h1 := congrArg Fin.val (finRotate_of_lt (n := n + 2) (k := iv) (by omega : iv < n + 2))
      rw [hrot] at h1; simp at h1
    · have hi_eq : (⟨iv, hiv⟩ : Fin (n + 3)) = Fin.last (n + 2) :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hi_eq, finRotate_last] at hrot
      have h1 := congrArg Fin.val hrot; simp [Fin.last] at h1
  have hendpoint : poly (finRotate N m) = poly i := congrArg poly ((finRotate N).apply_symm_apply i)
  have hline0 : edgeLineFunc poly m (poly i) = 0 := by
    rw [← hendpoint]; simpa using edgeLineFunc_apply_segment poly m 1
  have hnorm_raw_le : ‖edgeRawNormal poly m‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [edgeRawNormal_def, edgeTangent_def, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hsq : ‖poly (finRotate N m) - poly m‖ ^ 2 = edgeLength poly m ^ 2 := by rw [edgeLength_def]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rcases eq_or_ne (edgeLength poly m) 0 with h0 | hne
    · simp [h0]
    · calc ((edgeLength poly m)⁻¹ * (poly (finRotate N m) - poly m) 1) ^ 2 +
            (-((edgeLength poly m)⁻¹ * (poly (finRotate N m) - poly m) 0)) ^ 2
        _ = ((edgeLength poly m) ^ 2)⁻¹ *
              ((poly (finRotate N m) - poly m) 0 ^ 2 +
                (poly (finRotate N m) - poly m) 1 ^ 2) := by
            rw [mul_pow, neg_sq, mul_pow, inv_pow]; ring
        _ = ((edgeLength poly m) ^ 2)⁻¹ * (edgeLength poly m) ^ 2 := by rw [hsq]
        _ ≤ 1 := (inv_mul_cancel₀ (pow_ne_zero 2 hne)).le
  have hsup_le : supNormOn (poly.edgeSet ℝ i) (fun x ↦ hT⁻¹ * |edgeLineFunc poly m x|) ≤
      hT⁻¹ * edgeLength poly i := by
    refine supNormOn_le_of_forall ⟨poly i,
      by simpa using mem_edgeSet_segment poly i (left_mem_Icc.mpr zero_le_one)⟩ fun x hx ↦ ?_
    rw [Polygon.edgeSet] at hx; rcases hx with ⟨t, ht, rfl⟩
    have hdiff : AffineMap.lineMap (poly i) (poly (finRotate N i)) t - poly i =
        t • (poly (finRotate N i) - poly i) := by rw [lineMap_eq_convexCombo]; module
    have hline_eq : edgeLineFunc poly m (AffineMap.lineMap (poly i) (poly (finRotate N i)) t) =
        ⟪t • (poly (finRotate N i) - poly i), edgeRawNormal poly m⟫_ℝ := by
      have hv : AffineMap.lineMap (poly i) (poly (finRotate N i)) t - poly m =
          (AffineMap.lineMap (poly i) (poly (finRotate N i)) t - poly i) +
            (poly i - poly m) := by abel
      rw [edgeLineFunc_def, hv, inner_add_left, hdiff]
      have h0 : ⟪poly i - poly m, edgeRawNormal poly m⟫_ℝ = 0 :=
        edgeLineFunc_def poly m (poly i) ▸ hline0
      linarith
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hhT.le) (abs_nonneg _)), hline_eq,
      inner_smul_left, conj_trivial, abs_mul]
    calc hT⁻¹ * (|t| * |⟪poly (finRotate N i) - poly i, edgeRawNormal poly m⟫_ℝ|)
      _ ≤ hT⁻¹ * (1 * (‖poly (finRotate N i) - poly i‖ * ‖edgeRawNormal poly m‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (abs_real_inner_le_norm _ _)
            (abs_nonneg _) zero_le_one) (inv_nonneg.mpr hhT.le)
          rw [abs_of_nonneg ht.1]; exact ht.2
      _ ≤ hT⁻¹ * (1 * (edgeLength poly i * 1)) := by
          rw [← edgeLength_def]; gcongr; exact edgeLength_nonneg poly i
      _ = hT⁻¹ * edgeLength poly i := by ring
  calc δ * hT ≤ (hT⁻¹ * edgeLength poly i) * hT :=
        mul_le_mul_of_nonneg_right ((hsep.2 i m hmi.symm).trans hsup_le) hhT.le
    _ = edgeLength poly i := by field_simp [hhT.ne']

private lemma exists_unit_affine_prod_poly_coercive (m k : ℕ) :
    ∃ c > 0, ∀ (a b : Fin m → ℝ),
      (∀ j : Fin m, max |a j| |a j + b j| = 1) →
      ∀ f ∈ Polynomial.degreeLE ℝ k,
        c * (∫ t in (0 : ℝ)..1, (f.eval t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (∏ j : Fin m, (a j + b j * t) ^ 2) * (f.eval t) ^ 2 := by
  let W : Set (Fin m → ℝ × ℝ) := {p | ∀ j : Fin m, max |(p j).1| |(p j).1 + (p j).2| = 1}
  have hW_closed : IsClosed W := by
    have heq : W = ⋂ j : Fin m,
        {p : Fin m → ℝ × ℝ | max |(p j).1| |(p j).1 + (p j).2| = 1} := by ext p; simp [W]
    rw [heq]; refine isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    exact ((continuous_abs.comp (continuous_fst.comp (continuous_apply j))).max
      (continuous_abs.comp ((continuous_fst.comp (continuous_apply j)).add
        (continuous_snd.comp (continuous_apply j)))))
  have hW_sub : W ⊆ Set.pi univ fun _ : Fin m ↦ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
    intro p hp j _; have hj := hp j
    have ha : |(p j).1| ≤ 1 := hj ▸ le_max_left _ _
    have hab : |(p j).1 + (p j).2| ≤ 1 := hj ▸ le_max_right _ _
    have hb : |(p j).2| ≤ 2 := by
      have h1 := abs_sub ((p j).1 + (p j).2) (p j).1; rw [add_sub_cancel_left] at h1; linarith
    exact ⟨abs_le.mp ha, abs_le.mp hb⟩
  have hW_comp : IsCompact W :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hW_closed hW_sub
  have hW_ne : W.Nonempty := ⟨fun _ ↦ ((1 : ℝ), (0 : ℝ)), fun _ ↦ by norm_num⟩
  let S : Set (Polynomial.degreeLE ℝ k) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    have h1_deg : (1 : Polynomial ℝ) ∈ Polynomial.degreeLE ℝ k :=
      Polynomial.mem_degreeLE.mpr ((Polynomial.degree_C_le : (1 : Polynomial ℝ).degree ≤ 0).trans
        (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
    let g0 : Polynomial.degreeLE ℝ k := ⟨1, h1_deg⟩
    have hg0_ne : g0 ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun g : Polynomial.degreeLE ℝ k ↦ g.1.eval 0) h; simp [g0] at h0
    refine ⟨‖g0‖⁻¹ • g0, ?_⟩
    simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hg0_ne).ne']
  let evalLM : Polynomial.degreeLE ℝ k →ₗ[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    { toFun := fun g ↦ ⟨fun t ↦ g.1.eval t.1, g.1.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  obtain ⟨M, hM_pos, hM_bound⟩ := evalLM.toContinuousLinearMap.bound
  let Φ : (Fin m → ℝ × ℝ) × Polynomial.degreeLE ℝ k → ℝ := fun q ↦
    ∫ t in Ioc (0 : ℝ) 1, (∏ j : Fin m, ((q.1 j).1 + (q.1 j).2 * t) ^ 2) * (q.2.1.eval t) ^ 2
  have hΦ_cont : ContinuousOn Φ (W ×ˢ S) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ ↦ M ^ 2) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · rintro ⟨p, f⟩ _
      have hc : Continuous (fun t : ℝ ↦
          (∏ j : Fin m, ((p j).1 + (p j).2 * t) ^ 2) * (f.1.eval t) ^ 2) := by continuity
      exact hc.aestronglyMeasurable
    · rintro ⟨p, f⟩ ⟨hp, hf⟩; rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun t ht ↦ ?_
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hprod_le : ∏ j : Fin m, ((p j).1 + (p j).2 * t) ^ 2 ≤ 1 := by
        refine (finset_prod_le_prod Finset.univ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ ?_).trans
          (by rw [Finset.prod_const_one])
        have hj := hp j
        have ha : |(p j).1| ≤ 1 := hj ▸ le_max_left _ _
        have hab : |(p j).1 + (p j).2| ≤ 1 := hj ▸ le_max_right _ _
        have habs : |(p j).1 + (p j).2 * t| ≤ 1 := by
          rw [show (p j).1 + (p j).2 * t = (1 - t) * (p j).1 + t * ((p j).1 + (p j).2) by ring]
          calc |(1 - t) * (p j).1 + t * ((p j).1 + (p j).2)|
            _ ≤ |(1 - t) * (p j).1| + |t * ((p j).1 + (p j).2)| := abs_add_le _ _
            _ = (1 - t) * |(p j).1| + t * |(p j).1 + (p j).2| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht_icc.2),
                  abs_of_nonneg ht_icc.1]
            _ ≤ (1 - t) * 1 + t * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht_icc.2))
                  (mul_le_mul_of_nonneg_left hab ht_icc.1)
            _ = 1 := by ring
        calc ((p j).1 + (p j).2 * t) ^ 2 = |(p j).1 + (p j).2 * t| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 := one_pow 2
      have hf_norm : ‖f‖ = 1 := by simpa [S, Metric.mem_sphere] using hf
      have hf_eval : |f.1.eval t| ≤ M := by
        have h2 : ‖evalLM f‖ ≤ M * ‖f‖ := by simpa using hM_bound f
        rw [hf_norm, mul_one] at h2
        simpa [evalLM, Real.norm_eq_abs] using
          (ContinuousMap.norm_coe_le_norm (evalLM f) ⟨t, ht_icc⟩).trans h2
      rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))]
      calc (∏ j : Fin m, ((p j).1 + (p j).2 * t) ^ 2) * (f.1.eval t) ^ 2
        _ ≤ 1 * (f.1.eval t) ^ 2 := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
        _ = |f.1.eval t| ^ 2 := by rw [one_mul, sq_abs]
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hf_eval 2
    · refine ae_of_all _ fun t ↦ ?_
      have hcont1 : Continuous (fun q : (Fin m → ℝ × ℝ) × Polynomial.degreeLE ℝ k ↦
          ∏ j : Fin m, ((q.1 j).1 + (q.1 j).2 * t) ^ 2) := by
        have hpeq : (fun q : (Fin m → ℝ × ℝ) × Polynomial.degreeLE ℝ k ↦
            ∏ j : Fin m, ((q.1 j).1 + (q.1 j).2 * t) ^ 2) =
            ∏ j : Fin m, fun q : (Fin m → ℝ × ℝ) × Polynomial.degreeLE ℝ k ↦
              ((q.1 j).1 + (q.1 j).2 * t) ^ 2 := by ext q; simp
        rw [hpeq]
        exact Finset.prod_induction
          (fun j : Fin m ↦ fun q : (Fin m → ℝ × ℝ) × Polynomial.degreeLE ℝ k ↦
            ((q.1 j).1 + (q.1 j).2 * t) ^ 2)
          (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun j _ ↦
          (((continuous_fst.comp ((continuous_apply j).comp continuous_fst)).add
            ((continuous_snd.comp ((continuous_apply j).comp continuous_fst)).mul
              continuous_const)).pow 2)
      let ev : Polynomial.degreeLE ℝ k →ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ f.1.eval t, map_add' := fun _ _ ↦ by simp,
          map_smul' := fun _ _ ↦ by simp }
      exact (hcont1.mul
        ((ev.continuous_of_finiteDimensional.comp continuous_snd).pow 2)).continuousOn
  obtain ⟨⟨p_min, f_min⟩, hmem_min, hmin⟩ :=
    (hW_comp.prod hS_comp).exists_isMinOn (hW_ne.prod hS_ne) hΦ_cont
  have hc_pos : 0 < Φ (p_min, f_min) := by
    have hc_nn : 0 ≤ Φ (p_min, f_min) := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    rcases eq_or_lt_of_le hc_nn with hc0 | hc_gt
    · exfalso
      have hcont_min : Continuous (fun t : ℝ ↦
          (∏ j : Fin m, ((p_min j).1 + (p_min j).2 * t) ^ 2) * (f_min.1.eval t) ^ 2) := by
        have hp_c : Continuous (fun t : ℝ ↦ ∏ j : Fin m, ((p_min j).1 + (p_min j).2 * t) ^ 2) := by
          have hpeq : (fun t : ℝ ↦ ∏ j : Fin m, ((p_min j).1 + (p_min j).2 * t) ^ 2) =
              ∏ j : Fin m, fun t : ℝ ↦ ((p_min j).1 + (p_min j).2 * t) ^ 2 := by ext t; simp
          rw [hpeq]
          exact Finset.prod_induction
            (fun j : Fin m ↦ fun t : ℝ ↦ ((p_min j).1 + (p_min j).2 * t) ^ 2)
            (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.mul hb) continuous_const fun j _ ↦
            ((continuous_const.add (continuous_const.mul continuous_id')).pow 2)
        exact hp_c.mul (f_min.1.continuous.pow 2)
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (hcont_min.intervalIntegrable 0 1))).mp hc0.symm
      let Z : Set ℝ := ⋃ j : Fin m, {t : ℝ | (p_min j).1 + (p_min j).2 * t = 0}
      have hZ_null : volume Z = 0 := by
        refine measure_iUnion_null fun j ↦ ?_; have hj := hmem_min.1 j
        rcases eq_or_ne (p_min j).2 0 with hb0 | hb_ne
        · have ha_ne : (p_min j).1 ≠ 0 := fun ha0 ↦ by simp [ha0, hb0] at hj
          have hemp : {t : ℝ | (p_min j).1 + (p_min j).2 * t = 0} = ∅ := by
            ext t; simp [hb0, ha_ne]
          simp [hemp]
        · refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton (-(p_min j).1 / (p_min j).2))
          simp only [mem_ofPred_eq, mem_singleton_iff] at ht ⊢; field_simp [hb_ne]; linarith
      have hzero_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, f_min.1.eval t = 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
        intro t ht; by_contra hf_ne
        have hZ_closed : IsClosed Z := isClosed_iUnion_of_finite fun j ↦
          isClosed_eq (continuous_const.add (continuous_const.mul continuous_id')) continuous_const
        have hopen : IsOpen ((Ioo (0 : ℝ) 1 \ Z) ∩ {s | 0 < f_min.1.eval s ^ 2}) :=
          (isOpen_Ioo.sdiff hZ_closed).inter (isOpen_lt continuous_const (f_min.1.continuous.pow 2))
        have hne_open : ((Ioo (0 : ℝ) 1 \ Z) ∩ {s | 0 < f_min.1.eval s ^ 2}).Nonempty := by
          have hsub_open : IsOpen (Ioo (0 : ℝ) 1 ∩ {s | 0 < f_min.1.eval s ^ 2}) :=
            isOpen_Ioo.inter (isOpen_lt continuous_const (f_min.1.continuous.pow 2))
          have hpos_m := hsub_open.measure_pos volume ⟨t, ht, sq_pos_of_ne_zero hf_ne⟩
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hsubZ : Ioo (0 : ℝ) 1 ∩ {s | 0 < f_min.1.eval s ^ 2} ⊆ Z := by
            intro s hs; by_contra hsZ
            have : s ∈ (Ioo (0 : ℝ) 1 \ Z) ∩ {s | 0 < f_min.1.eval s ^ 2} := ⟨⟨hs.1, hsZ⟩, hs.2⟩
            rw [hemp] at this; exact this
          exact hpos_m.ne' (measure_mono_null hsubZ hZ_null)
        obtain ⟨s, ⟨hs_ioo, hs_notZ⟩, hs_fpos⟩ := hne_open
        have hsub_null : (Ioo (0 : ℝ) 1 \ Z) ∩ {s | 0 < f_min.1.eval s ^ 2} ⊆
            {s | ¬(s ∈ Ioc (0 : ℝ) 1 →
              (∏ j : Fin m, ((p_min j).1 + (p_min j).2 * s) ^ 2) * f_min.1.eval s ^ 2 = 0)} := by
          rintro u ⟨⟨hu_ioo, hu_notZ⟩, hu_fpos⟩ h0
          have hp_pos : 0 < ∏ j : Fin m, ((p_min j).1 + (p_min j).2 * u) ^ 2 :=
            Finset.prod_pos fun j _ ↦
              sq_pos_of_ne_zero fun hzero ↦ hu_notZ (mem_iUnion.mpr ⟨j, hzero⟩)
          exact (mul_pos hp_pos hu_fpos).ne' (h0 (Ioo_subset_Ioc_self hu_ioo))
        exact (hopen.measure_pos volume ⟨s, ⟨hs_ioo, hs_notZ⟩, hs_fpos⟩).ne'
          (measure_mono_null hsub_null (ae_iff.mp hae))
      have hfun0 : (fun t ↦ f_min.1.eval t) = 0 :=
        polyFunSubmodule_eq_zero_of_eqOn_zero (by rw [interior_Ioo]; exact ⟨1 / 2, by norm_num⟩)
          (Polynomial.mem_polyFunSubmodule_real_iff.mpr ⟨f_min.1, f_min.2, fun _ ↦ rfl⟩) hzero_Ioo
      have hf0 : f_min = 0 :=
        Subtype.ext (Polynomial.funext fun t ↦ by simpa using congrFun hfun0 t)
      have hnorm1 : ‖f_min‖ = 1 := by simpa [S, Metric.mem_sphere] using hmem_min.2
      rw [hf0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    · exact hc_gt
  refine ⟨Φ (p_min, f_min), hc_pos, fun a b hab f hf ↦ ?_⟩
  let g : Polynomial.degreeLE ℝ k := ⟨f, hf⟩
  by_cases hg0 : g = 0
  · have hf0 : f = 0 := congrArg Subtype.val hg0; subst hf0; simp
  · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let ghat : Polynomial.degreeLE ℝ k := ‖g‖⁻¹ • g
    have hghat_mem : ghat ∈ S := by
      simp [S, ghat, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hle := hmin (a := (fun j ↦ (a j, b j), ghat)) ⟨hab, hghat_mem⟩
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hnorm_sq : ‖g‖ ^ 2 = ∫ t in Ioc (0 : ℝ) 1, (f.eval t) ^ 2 := by
      rw [@norm_sq_eq_re_inner ℝ]; change unitIntervalInner f f = _
      rw [unitIntervalInner, intervalIntegral.integral_of_le zero_le_one]; simp [sq]
    have hscale : Φ (fun j ↦ (a j, b j), ghat) = (‖g‖ ^ 2)⁻¹ *
        ∫ t in Ioc (0 : ℝ) 1, (∏ j : Fin m, (a j + b j * t) ^ 2) * (f.eval t) ^ 2 := by
      simp only [Φ, ghat, Submodule.coe_smul, Polynomial.eval_smul, smul_eq_mul]
      have hpull : (fun t : ℝ ↦ (∏ j : Fin m, (a j + b j * t) ^ 2) * (‖g‖⁻¹ * f.eval t) ^ 2) =
          fun t ↦ (‖g‖ ^ 2)⁻¹ * ((∏ j : Fin m, (a j + b j * t) ^ 2) * (f.eval t) ^ 2) := by
        ext t; rw [mul_pow, inv_pow]; ring
      rw [hpull, integral_const_mul]
    change Φ (p_min, f_min) ≤ Φ (fun j ↦ (a j, b j), ghat) at hle; rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖g‖)
    rw [mul_comm ((‖g‖ ^ 2)⁻¹), inv_mul_cancel_right₀ (pow_ne_zero 2 hnorm_pos.ne')] at hmul
    rwa [← hnorm_sq]

private lemma exists_poly_eval_sq_le_interval_integral (k : ℕ) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C_1d > 0, ∀ f ∈ Polynomial.degreeLE ℝ k, ∀ s ∈ Icc (-R) R,
      (f.eval s) ^ 2 ≤ C_1d * ∫ t in (0 : ℝ)..1, (f.eval t) ^ 2 := by
  let evalR : Polynomial.degreeLE ℝ k →ₗ[ℝ] C(Icc (-R) R, ℝ) :=
    { toFun := fun g ↦ ⟨fun s ↦ g.1.eval s.1, g.1.continuous.comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  obtain ⟨M, hM_pos, hM_bound⟩ := evalR.toContinuousLinearMap.bound
  refine ⟨M ^ 2, sq_pos_of_pos hM_pos, fun f hf s hs ↦ ?_⟩
  let g : Polynomial.degreeLE ℝ k := ⟨f, hf⟩
  have h1 : |f.eval s| ≤ M * ‖g‖ := by
    have hb : ‖evalR g‖ ≤ M * ‖g‖ := by simpa using hM_bound g
    simpa [evalR, g, Real.norm_eq_abs] using
      (ContinuousMap.norm_coe_le_norm (evalR g) ⟨s, hs⟩).trans hb
  have hnorm_sq : ‖g‖ ^ 2 = ∫ t in (0 : ℝ)..1, (f.eval t) ^ 2 := by
    rw [@norm_sq_eq_re_inner ℝ]; change unitIntervalInner f f = _
    rw [unitIntervalInner]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp [sq]
  calc (f.eval s) ^ 2 = |f.eval s| ^ 2 := (sq_abs _).symm
    _ ≤ (M * ‖g‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = M ^ 2 * ‖g‖ ^ 2 := by ring
    _ = M ^ 2 * ∫ t in (0 : ℝ)..1, (f.eval t) ^ 2 := by rw [hnorm_sq]

private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ → ℝ}
    (ha2 : IntervalIntegrable (fun t ↦ a t ^ 2) volume 0 1)
    (hb2 : IntervalIntegrable (fun t ↦ b t ^ 2) volume 0 1)
    (hab : IntervalIntegrable (fun t ↦ a t * b t) volume 0 1) :
    (∫ t in (0 : ℝ)..1, a t * b t) ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, a t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, b t ^ 2) := by
  have ha_nn : 0 ≤ ∫ t in (0 : ℝ)..1, a t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ ∫ t in (0 : ℝ)..1, b t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hdisc : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ t in (0 : ℝ)..1, a t ^ 2) +
      2 * s * (∫ t in (0 : ℝ)..1, a t * b t) + (∫ t in (0 : ℝ)..1, b t ^ 2) := by
    intro s
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (s * a t + b t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hexp : ∀ t ∈ uIcc (0 : ℝ) 1, (s * a t + b t) ^ 2 =
        (s ^ 2 * a t ^ 2 + b t ^ 2) + 2 * s * (a t * b t) := fun _ _ ↦ by ring
    rw [intervalIntegral.integral_congr hexp,
      intervalIntegral_add_fun ((ha2.const_mul _).add hb2) (hab.const_mul _),
      intervalIntegral_add_fun (ha2.const_mul _) hb2] at hnn
    simp only [intervalIntegral.integral_const_mul] at hnn
    linarith
  by_cases ha0 : (∫ t in (0 : ℝ)..1, a t ^ 2) = 0
  · rcases le_or_gt (∫ t in (0 : ℝ)..1, a t * b t) 0 with hle0 | hgt0
    · exact hle0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have hpos_d : 0 < 2 * (∫ t in (0 : ℝ)..1, a t * b t) := by linarith
      have h2 := hdisc (-((∫ t in (0 : ℝ)..1, b t ^ 2) + 1) / (2 * (∫ t in (0 : ℝ)..1, a t * b t)))
      rw [ha0, mul_zero, zero_add] at h2
      have hsimp : 2 * (-((∫ t in (0 : ℝ)..1, b t ^ 2) + 1) /
          (2 * (∫ t in (0 : ℝ)..1, a t * b t))) * (∫ t in (0 : ℝ)..1, a t * b t) =
          -((∫ t in (0 : ℝ)..1, b t ^ 2) + 1) := by field_simp [hpos_d.ne']
      rw [hsimp] at h2; linarith
  · have ha_pos : 0 < ∫ t in (0 : ℝ)..1, a t ^ 2 := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have h1 := hdisc (-(∫ t in (0 : ℝ)..1, a t * b t) / (∫ t in (0 : ℝ)..1, a t ^ 2))
    have hmul := mul_nonneg ha_pos.le h1
    have hsimp : (∫ t in (0 : ℝ)..1, a t ^ 2) *
        ((-(∫ t in (0 : ℝ)..1, a t * b t) / (∫ t in (0 : ℝ)..1, a t ^ 2)) ^ 2 *
          (∫ t in (0 : ℝ)..1, a t ^ 2) +
          2 * (-(∫ t in (0 : ℝ)..1, a t * b t) / (∫ t in (0 : ℝ)..1, a t ^ 2)) *
          (∫ t in (0 : ℝ)..1, a t * b t) + (∫ t in (0 : ℝ)..1, b t ^ 2)) =
        (∫ t in (0 : ℝ)..1, a t ^ 2) * (∫ t in (0 : ℝ)..1, b t ^ 2) -
          (∫ t in (0 : ℝ)..1, a t * b t) ^ 2 := by field_simp [ha_pos.ne']; ring
    rw [hsimp] at hmul
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; linarith

private lemma cellVecInner_gradVec_le_sqrt_mul_sqrt {T : PolygonalElement N}
    (hne : T.interiorSet.Nonempty) (r : ℕ) {u : Vec2 → ℝ} (hu : ContDiff ℝ 1 u)
    (ψ : VecPolyCell T hne r) :
    cellVecInner T (gradVec u) ψ.toFun ≤
      Real.sqrt (cellVecNormSq T (gradVec u)) * Real.sqrt (cellVecNormSq T ψ.toFun) := by
  have hc := continuous_gradVec hu
  have hint_g : IntegrableOn (gradVec u) T.interiorSet volume :=
    hc.continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
      |>.mono_set subset_closure
  rw [← inner_vecProjCell_eq hne r hint_g ψ]
  refine (vecPolyCell_inner_le_sqrt_mul_sqrt (vecProjCell hne r (gradVec u)) ψ).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  let q := vecProjCell hne r (gradVec u)
  have horth := inner_vecProjCell_eq hne r hint_g q
  have hq_cont := continuous_vecPolyCell q
  have hq_sq_int : IntegrableOn (fun x ↦ ‖q.toFun x‖ ^ 2) T.interiorSet volume :=
    integrableOn_cell_of_continuous T (hq_cont.norm.pow 2)
  have hsub_sq_int : IntegrableOn (fun x ↦ ‖gradVec u x - q.toFun x‖ ^ 2) T.interiorSet volume :=
    integrableOn_cell_of_continuous T ((hc.sub hq_cont).norm.pow 2)
  have hcross_int : IntegrableOn (fun x ↦ 2 * ⟪gradVec u x - q.toFun x, q.toFun x⟫_ℝ)
      T.interiorSet volume :=
    integrableOn_cell_of_continuous T (continuous_const.mul ((hc.sub hq_cont).inner hq_cont))
  have hpyth : cellVecNormSq T (gradVec u) =
      cellVecNormSq T q.toFun + cellVecNormSq T (gradVec u - q.toFun) := by
    rw [cellVecNormSq_def, cellVecNormSq_def, cellVecNormSq_def]
    have hfun : (fun x ↦ ‖gradVec u x‖ ^ 2) =
        fun x ↦ (‖q.toFun x‖ ^ 2 + ‖gradVec u x - q.toFun x‖ ^ 2) +
          2 * ⟪gradVec u x - q.toFun x, q.toFun x⟫_ℝ := by
      ext x; have hadd : gradVec u x = (gradVec u x - q.toFun x) + q.toFun x := by abel
      conv_lhs => rw [hadd, norm_add_sq_real]
      ring
    have hfg_int : IntegrableOn (fun x ↦ ‖q.toFun x‖ ^ 2 + ‖gradVec u x - q.toFun x‖ ^ 2)
        T.interiorSet volume := hq_sq_int.add hsub_sq_int
    rw [hfun, setIntegral_add_fun hfg_int hcross_int,
      setIntegral_add_fun hq_sq_int hsub_sq_int]
    have horth0 : (∫ x in T.interiorSet, 2 * ⟪gradVec u x - q.toFun x, q.toFun x⟫_ℝ) = 0 := by
      rw [integral_const_mul]
      have hsub_in : (fun x ↦ ⟪gradVec u x - q.toFun x, q.toFun x⟫_ℝ) =
          fun x ↦ ⟪gradVec u x, q.toFun x⟫_ℝ - ⟪q.toFun x, q.toFun x⟫_ℝ :=
        funext fun x ↦ inner_sub_left _ _ _
      rw [hsub_in, integral_sub
        (integrableOn_cell_of_continuous T (hc.inner hq_cont))
        (integrableOn_cell_of_continuous T (hq_cont.inner hq_cont)),
        ← cellVecInner_def, ← cellVecInner_def, horth]; ring
    rw [horth0, add_zero]; rfl
  have hnn : 0 ≤ cellVecNormSq T (gradVec u - q.toFun) :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

private lemma intervalIntegral_eq_of_eqOn_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ t ∈ Ioo (0 : ℝ) 1, f t = g t) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

private lemma cellVecNormSq_discreteWeakGrad_le {T : PolygonalElement N} {x₀ : Vec2} {hT ρ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ) (hne : T.interiorSet.Nonempty) {k q r : ℕ} (hqk : q ≤ k)
    {C_tr : ℝ} (hC_tr_pos : 0 ≤ C_tr)
    (hC_tr : ∀ p ∈ Module.polyFunSubmodule Vec2 r,
      frontierNormSq T.poly p ≤ C_tr * hT⁻¹ * ∫ x in T.interiorSet, p x ^ 2)
    {v : WeakFunction} (hv₀ : v.val₀ ∈ Module.polyFunSubmodule Vec2 k)
    (hvB : ∀ i : Fin N, ∃ p ∈ Module.polyFunSubmodule Vec2 q,
      ∀ t ∈ Ioo (0 : ℝ) 1,
        v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) =
          p ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
    (hvB_int : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
        volume 0 1) :
    cellVecNormSq T (discreteWeakGrad hne r v).toFun ≤
      (2 * (1 + C_tr) + 1) * (cellVecNormSq T (gradVec v.val₀) +
        hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) := by
  have hhT : 0 < hT := hreg.hT_pos
  have hv₀_cd : ContDiff ℝ 1 v.val₀ := (analyticOnNhd_of_mem_polyFunSubmodule hv₀).contDiff
  let φ := discreteWeakGrad hne r v
  have hibp := inner_discreteWeakGrad_eq_grad_add_boundary hne r hv₀_cd hvB_int φ
  have h1 := cellVecInner_gradVec_le_sqrt_mul_sqrt hne r hv₀_cd φ
  have hbdry_bound : ∑ i : Fin N, edgeIntegral T.poly i
      (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) ≤
      Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) *
        Real.sqrt (cellVecNormSq T φ.toFun) := by
    have hterm : ∀ i : Fin N,
        edgeIntegral T.poly i (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) ≤
          Real.sqrt (edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2)) *
            Real.sqrt (edgeIntegral T.poly i (fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2)) := by
      intro i; obtain ⟨p_i, hp_i, hvp_i⟩ := hvB i
      have hp_k := Module.polyFunSubmodule_mono hqk hp_i
      have hdiff_cont : Continuous (fun t : ℝ ↦
          (v.val₀ - p_i) ((1 - t) • T.poly i + t • T.poly (finRotate N i))) :=
        (continuous_of_mem_poly ((Module.polyFunSubmodule Vec2 k).sub_mem hv₀ hp_k)).comp
          (continuous_edge_seg T i)
      have hφ_cont := continuous_vecPolyCell φ
      have hφ_seg_cont : Continuous (fun t : ℝ ↦
          ‖φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i))‖) :=
        hφ_cont.norm.comp (continuous_edge_seg T i)
      rw [edgeIntegral_def, edgeIntegral_def, edgeIntegral_def]
      have hlen_nn := edgeLength_nonneg T.poly i
      rw [Real.sqrt_mul hlen_nn, Real.sqrt_mul hlen_nn, mul_mul_mul_comm,
        Real.mul_self_sqrt hlen_nn]
      refine mul_le_mul_of_nonneg_left ?_ hlen_nn
      have hcongr_l : (∫ t in (0 : ℝ)..1,
          (v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
            v.val₀ ((1 - t) • T.poly i + t • T.poly (finRotate N i))) *
          ⟪φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i)), T.outNormal i⟫_ℝ) ≤
          ∫ t in (0 : ℝ)..1,
            |(v.val₀ - p_i) ((1 - t) • T.poly i + t • T.poly (finRotate N i))| *
            ‖φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i))‖ := by
        rw [intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ by rw [hvp_i t ht]]
        refine intervalIntegral.integral_mono_on zero_le_one
          (((continuous_of_mem_poly ((Module.polyFunSubmodule Vec2 k).sub_mem hp_k hv₀)).comp
            (continuous_edge_seg T i)).mul
            ((hφ_cont.comp (continuous_edge_seg T i)).inner continuous_const)
            |>.intervalIntegrable 0 1)
          ((hdiff_cont.abs.mul hφ_seg_cont).intervalIntegrable 0 1) fun t _ ↦ ?_
        simp only [Pi.sub_apply]
        calc (p_i _ - v.val₀ _) * ⟪φ.toFun _, T.outNormal i⟫_ℝ
          _ ≤ |(p_i _ - v.val₀ _) * ⟪φ.toFun _, T.outNormal i⟫_ℝ| := le_abs_self _
          _ = |v.val₀ _ - p_i _| * |⟪φ.toFun _, T.outNormal i⟫_ℝ| := by rw [abs_mul, abs_sub_comm]
          _ ≤ |v.val₀ _ - p_i _| * (‖φ.toFun _‖ * ‖T.outNormal i‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ = |v.val₀ _ - p_i _| * ‖φ.toFun _‖ := by rw [T.norm_outNormal i, mul_one]
      have hcongr_a : (∫ t in (0 : ℝ)..1,
          (v.val₀ ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
            v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) =
          ∫ t in (0 : ℝ)..1,
            |(v.val₀ - p_i) ((1 - t) • T.poly i + t • T.poly (finRotate N i))| ^ 2 :=
        intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ by
          rw [hvp_i t ht, ← Pi.sub_apply, sq_abs]
      have hcongr_b : (∫ t in (0 : ℝ)..1,
          φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i)) 0 ^ 2 +
            φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i)) 1 ^ 2) =
          ∫ t in (0 : ℝ)..1, ‖φ.toFun ((1 - t) • T.poly i + t • T.poly (finRotate N i))‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
      rw [hcongr_a, hcongr_b]
      exact hcongr_l.trans (intervalIntegral_mul_le_sqrt_mul_sqrt
        ((hdiff_cont.abs.pow 2).intervalIntegrable 0 1)
        ((hφ_seg_cont.pow 2).intervalIntegrable 0 1)
        ((hdiff_cont.abs.mul hφ_seg_cont).intervalIntegrable 0 1))
    have hsum_cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
      (fun i ↦ Real.sqrt (edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2)))
      (fun i ↦ Real.sqrt (edgeIntegral T.poly i (fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2)))
    have hsq_a : (∑ i : Fin N,
        (Real.sqrt (edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2))) ^ 2) =
        frontierNormSq T.poly (v.val₀ - v.valB) := by
      simp_rw [Real.sq_sqrt (edgeIntegral_nonneg T.poly _ fun _ _ ↦ sq_nonneg _)]
      simp [frontierNormSq_def, frontierInner_def, frontierIntegral_def, sq]
    have hsq_b_nn : ∀ i : Fin N,
        0 ≤ edgeIntegral T.poly i (fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2) := fun i ↦
      edgeIntegral_nonneg T.poly i fun _ _ ↦ by positivity
    have hφ_mem := mem_vecPolySubmodule_iff.mp φ.mem_vecPoly
    have hsq_b : (∑ i : Fin N,
        (Real.sqrt (edgeIntegral T.poly i (fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2))) ^ 2) =
        frontierNormSq T.poly (fun x ↦ φ.toFun x 0) +
          frontierNormSq T.poly (fun x ↦ φ.toFun x 1) := by
      simp_rw [Real.sq_sqrt (hsq_b_nn _)]
      simp only [frontierNormSq_def, frontierInner_def, frontierIntegral_def, sq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ edgeIntegral_add T.poly i
        (((continuous_of_mem_poly hφ_mem.1).comp (continuous_edge_seg T i)).mul
          ((continuous_of_mem_poly hφ_mem.1).comp (continuous_edge_seg T i))
          |>.intervalIntegrable 0 1)
        (((continuous_of_mem_poly hφ_mem.2).comp (continuous_edge_seg T i)).mul
          ((continuous_of_mem_poly hφ_mem.2).comp (continuous_edge_seg T i))
          |>.intervalIntegrable 0 1)
    rw [hsq_a, hsq_b] at hsum_cs
    have hsplit_v : (∫ x in T.interiorSet, φ.toFun x 0 ^ 2) +
        (∫ x in T.interiorSet, φ.toFun x 1 ^ 2) = cellVecNormSq T φ.toFun := by
      rw [cellVecNormSq_def]
      have heq : (fun x ↦ ‖φ.toFun x‖ ^ 2) = fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2 := by
        ext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq]
      have hi0 : IntegrableOn (fun x ↦ φ.toFun x 0 ^ 2) T.interiorSet volume :=
        integrableOn_cell_of_continuous T ((continuous_of_mem_poly hφ_mem.1).pow 2)
      have hi1 : IntegrableOn (fun x ↦ φ.toFun x 1 ^ 2) T.interiorSet volume :=
        integrableOn_cell_of_continuous T ((continuous_of_mem_poly hφ_mem.2).pow 2)
      rw [heq, setIntegral_add_fun hi0 hi1]
    have hfr_φ : frontierNormSq T.poly (fun x ↦ φ.toFun x 0) +
        frontierNormSq T.poly (fun x ↦ φ.toFun x 1) ≤ C_tr * hT⁻¹ * cellVecNormSq T φ.toFun := by
      rw [← hsplit_v, mul_add]
      exact add_le_add (hC_tr _ hφ_mem.1) (hC_tr _ hφ_mem.2)
    have hnn3 : 0 ≤ C_tr * hT⁻¹ := by positivity
    calc ∑ i : Fin N, edgeIntegral T.poly i
          (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ)
      _ ≤ ∑ i : Fin N, Real.sqrt (edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2)) *
            Real.sqrt (edgeIntegral T.poly i (fun x ↦ φ.toFun x 0 ^ 2 + φ.toFun x 1 ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ Real.sqrt (frontierNormSq T.poly (v.val₀ - v.valB)) *
            Real.sqrt (C_tr * hT⁻¹ * cellVecNormSq T φ.toFun) :=
          hsum_cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfr_φ) (Real.sqrt_nonneg _))
      _ = Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) *
            Real.sqrt (cellVecNormSq T φ.toFun) := by
          rw [Real.sqrt_mul hnn3, Real.sqrt_mul hnn3]; ring
  have hφ_eq : cellVecNormSq T φ.toFun = cellVecInner T (gradVec v.val₀) φ.toFun +
      ∑ i : Fin N,
        edgeIntegral T.poly i (fun x ↦ (v.valB x - v.val₀ x) * ⟪φ.toFun x, T.outNormal i⟫_ℝ) := by
    rw [← cellVecInner_self_eq_normSq]; exact hibp
  have hφ_nn : 0 ≤ cellVecNormSq T φ.toFun :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ cellVecNormSq T (gradVec v.val₀) :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  have hf_nn : 0 ≤ C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB) := by
    have := frontierNormSq_nonneg T.poly (v.val₀ - v.valB); positivity
  rcases eq_or_lt_of_le hφ_nn with hφ0 | hφ_pos
  · rw [← hφ0]; have := frontierNormSq_nonneg T.poly (v.val₀ - v.valB); positivity
  · have hdiv : Real.sqrt (cellVecNormSq T φ.toFun) ≤
        Real.sqrt (cellVecNormSq T (gradVec v.val₀)) +
          Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) := by
      have hsqrt_pos := Real.sqrt_pos.mpr hφ_pos
      nlinarith [hφ_eq, Real.sq_sqrt hφ_nn, add_mul (Real.sqrt (cellVecNormSq T (gradVec v.val₀)))
        (Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)))
        (Real.sqrt (cellVecNormSq T φ.toFun))]
    have hsq_le : cellVecNormSq T φ.toFun ≤
        (Real.sqrt (cellVecNormSq T (gradVec v.val₀)) +
          Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB))) ^ 2 := by
      calc cellVecNormSq T φ.toFun = (Real.sqrt (cellVecNormSq T φ.toFun)) ^ 2 :=
            (Real.sq_sqrt hφ_nn).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
    have h2ab : (Real.sqrt (cellVecNormSq T (gradVec v.val₀)) +
          Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB))) ^ 2 ≤
        2 * (cellVecNormSq T (gradVec v.val₀) +
          C_tr * (hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB))) := by
      have hassoc : C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB) =
          C_tr * (hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) := by ring
      nlinarith [sq_nonneg (Real.sqrt (cellVecNormSq T (gradVec v.val₀)) -
        Real.sqrt (C_tr * hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB))),
        Real.sq_sqrt hg_nn, Real.sq_sqrt hf_nn, hassoc]
    have hfr_nn : 0 ≤ hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB) :=
      mul_nonneg (inv_nonneg.mpr hhT.le) (frontierNormSq_nonneg T.poly (v.val₀ - v.valB))
    nlinarith [mul_le_mul_of_nonneg_right hC_tr_pos hfr_nn]

private lemma edge_jump_le_of_separated {N : ℕ} (hN : 3 ≤ N)
    {T : PolygonalElement N} {x₀ : Vec2} {hT ρ δ : ℝ}
    (hreg : IsStarBallRegular T x₀ hT ρ) (hsep : HasSeparatedEdgeLines T.poly hT δ)
    (hne : T.interiorSet.Nonempty) {k q r : ℕ} (hqk : q ≤ k) (hr : 2 * N + k - 1 ≤ r)
    {c_edge C_1d : ℝ} (hc_edge_pos : 0 < c_edge)
    (hc_edge : ∀ (a b : Fin (N - 1) → ℝ), (∀ j : Fin (N - 1), max |a j| |a j + b j| = 1) →
      ∀ f ∈ Polynomial.degreeLE ℝ k,
        c_edge * (∫ t in (0 : ℝ)..1, (f.eval t) ^ 2) ≤
          ∫ t in (0 : ℝ)..1, (∏ j : Fin (N - 1), (a j + b j * t) ^ 2) * (f.eval t) ^ 2)
    (hC_1d : ∀ f ∈ Polynomial.degreeLE ℝ k, ∀ s ∈ Icc (-(2 / δ)) (2 / δ),
      (f.eval s) ^ 2 ≤ C_1d * ∫ t in (0 : ℝ)..1, (f.eval t) ^ 2)
    {v : WeakFunction} (hv₀ : v.val₀ ∈ Module.polyFunSubmodule Vec2 k)
    (hvB : ∀ i : Fin N, ∃ p ∈ Module.polyFunSubmodule Vec2 q,
      ∀ t ∈ Ioo (0 : ℝ) 1,
        v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) =
          p ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
    (hvB_int : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
        volume 0 1) (i : Fin N) :
    hT⁻¹ * edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2) ≤
      (2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) /
        (δ ^ (2 * (N - 1)) * c_edge) ^ 2) *
        (cellVecNormSq T (discreteWeakGrad hne r v).toFun + cellVecNormSq T (gradVec v.val₀)) := by
  have hhT : 0 < hT := hreg.hT_pos; have hδ : 0 < δ := hsep.1
  have hv₀_cd : ContDiff ℝ 1 v.val₀ := (analyticOnNhd_of_mem_polyFunSubmodule hv₀).contDiff
  obtain ⟨p_i, hp_i, hvp_i⟩ := hvB i
  have hp_k := Module.polyFunSubmodule_mono hqk hp_i
  let w_i : Vec2 → ℝ := edgeProj T i k (v.valB - v.val₀)
  have hw_i_mem : w_i ∈ Module.polyFunSubmodule Vec2 k := edgeProj_mem_polyFunSubmodule T i k _
  obtain ⟨f_i_poly, hf_i_deg, hwi_eval⟩ :=
    exists_degreeLE_edgeProj T i k (v.valB - v.val₀)
  have hwi_seg : ∀ t : ℝ,
      w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i)) = f_i_poly.eval t := fun t ↦ by
    dsimp only [w_i]; rw [hwi_eval, edgeCoord_apply_segment]
  let f_i : Polynomial.degreeLE ℝ k := ⟨f_i_poly, hf_i_deg⟩
  have hp_diff_mem : p_i - v.val₀ ∈ Module.polyFunSubmodule Vec2 k :=
    (Module.polyFunSubmodule Vec2 k).sub_mem hp_k hv₀
  have hp_diff_cont : Continuous (p_i - v.val₀) :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp_diff_mem).1.continuous
  have hdiff_int : IntervalIntegrable
      (fun t ↦ (v.valB - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
      volume 0 1 :=
    ((hp_diff_cont.comp (continuous_edge_seg T i)).intervalIntegrable 0 1).congr_ae
      (by rw [uIoc_of_le (zero_le_one (α := ℝ)), Filter.EventuallyEq,
            ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 1)] with
            t ht1 htioc
          have hp_val := hvp_i t ⟨htioc.1, lt_of_le_of_ne htioc.2 ht1⟩
          rw [Function.comp_apply, Pi.sub_apply, Pi.sub_apply, hp_val])
  have hdiff_sq : IntervalIntegrable
      (fun t ↦ (v.valB - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) ^ 2)
      volume 0 1 :=
    (((hp_diff_cont.pow 2).comp (continuous_edge_seg T i)).intervalIntegrable 0 1).congr_ae
      (by rw [uIoc_of_le (zero_le_one (α := ℝ)), Filter.EventuallyEq,
            ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 1)] with
            t ht1 htioc
          have hp_val := hvp_i t ⟨htioc.1, lt_of_le_of_ne htioc.2 ht1⟩
          rw [Function.comp_apply, Pi.pow_apply, Pi.sub_apply, Pi.sub_apply, hp_val])
  have hle0 := edgeIntegral_sub_edgeProj_sq_le T i k hdiff_int hdiff_sq hp_diff_mem
  have hrhs0 :
      edgeIntegral T.poly i (fun x ↦ ((v.valB - v.val₀) x - (p_i - v.val₀) x) ^ 2) = 0 := by
    rw [edgeIntegral_def]
    have h0 : (∫ t in (0 : ℝ)..1,
        ((v.valB - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
          (p_i - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) = 0 := by
      rw [intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ by
            have hp_val := hvp_i t ht
            rw [Pi.sub_apply, Pi.sub_apply, hp_val, sub_self, sq, mul_zero],
        intervalIntegral.integral_zero]
    rw [h0, mul_zero]
  rw [hrhs0, edgeIntegral_def] at hle0
  have hint0 : (∫ t in (0 : ℝ)..1,
      ((p_i - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2) = 0 := by
    rw [← intervalIntegral_eq_of_eqOn_Ioo
      (f := fun t ↦ ((v.valB - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2)
      (g := fun t ↦ ((p_i - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2)
      fun t ht ↦ by
        have hp_val := hvp_i t ht
        rw [Pi.sub_apply, Pi.sub_apply, hp_val]]
    exact le_antisymm (nonpos_of_mul_nonpos_right hle0 (edgeLength_pos_of_isSimple T.isSimple i))
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hw_agree : ∀ t ∈ Ioo (0 : ℝ) 1,
      w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i)) =
        v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
          v.val₀ ((1 - t) • T.poly i + t • T.poly (finRotate N i)) := by
    intro t ht
    have hcont_sq : Continuous (fun s : ℝ ↦
        ((p_i - v.val₀) ((1 - s) • T.poly i + s • T.poly (finRotate N i)) -
          w_i ((1 - s) • T.poly i + s • T.poly (finRotate N i))) ^ 2) :=
      (((hp_diff_cont.sub (continuous_of_mem_poly hw_i_mem)).comp (continuous_edge_seg T i)).pow 2)
    have h0_pt : ((p_i - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
        w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2 = 0 := by
      by_contra hne0
      have hpos : 0 < ((p_i - v.val₀) ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
          w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
      rw [intervalIntegral.integral_of_le zero_le_one] at hint0
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hcont_sq.intervalIntegrable 0 1).1).mp hint0
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ {s | 0 < ((p_i - v.val₀)
          ((1 - s) • T.poly i + s • T.poly (finRotate N i)) -
          w_i ((1 - s) • T.poly i + s • T.poly (finRotate N i))) ^ 2}) :=
        isOpen_Ioo.inter (isOpen_lt continuous_const hcont_sq)
      have hsub : Ioo (0 : ℝ) 1 ∩ {s | 0 < ((p_i - v.val₀)
          ((1 - s) • T.poly i + s • T.poly (finRotate N i)) -
          w_i ((1 - s) • T.poly i + s • T.poly (finRotate N i))) ^ 2} ⊆
          {s | ¬(s ∈ Ioc (0 : ℝ) 1 → ((p_i - v.val₀)
            ((1 - s) • T.poly i + s • T.poly (finRotate N i)) -
            w_i ((1 - s) • T.poly i + s • T.poly (finRotate N i))) ^ 2 = 0)} := fun s hs h ↦
        hs.2.ne' (h (Ioo_subset_Ioc_self hs.1))
      exact (hopen.measure_pos volume ⟨t, ht, hpos⟩).ne' (measure_mono_null hsub (ae_iff.mp hae))
    have hdiff0 := sq_eq_zero_iff.mp h0_pt
    have hp_val := hvp_i t ht
    simp only [Pi.sub_apply] at hdiff0
    linarith
  have hdeg_ψw : 2 * N - 2 + k ≤ r := by omega
  have hprod_mem := Module.polyFunSubmodule_mono hdeg_ψw
    (mul_mem_polyFunSubmodule (nonconvexEdgeBubble_mem_polyFunSubmodule T hT i) hw_i_mem)
  let ψ_i : VecPolyCell T hne r :=
    ⟨fun x ↦ (nonconvexEdgeBubble T hT i x * w_i x) • T.outNormal i,
      mem_vecPolySubmodule_iff.mpr ⟨
        by have heq : (fun x ↦ ((nonconvexEdgeBubble T hT i x * w_i x) • T.outNormal i) 0) =
              T.outNormal i 0 • (fun x ↦ nonconvexEdgeBubble T hT i x * w_i x) :=
                funext fun x ↦ by simp [mul_comm]
           rw [heq]; exact (Module.polyFunSubmodule Vec2 r).smul_mem _ hprod_mem,
        by have heq : (fun x ↦ ((nonconvexEdgeBubble T hT i x * w_i x) • T.outNormal i) 1) =
              T.outNormal i 1 • (fun x ↦ nonconvexEdgeBubble T hT i x * w_i x) :=
                funext fun x ↦ by simp [mul_comm]
           rw [heq]; exact (Module.polyFunSubmodule Vec2 r).smul_mem _ hprod_mem⟩⟩
  let φ := discreteWeakGrad hne r v
  have hibp_i := inner_discreteWeakGrad_eq_grad_add_boundary hne r hv₀_cd hvB_int ψ_i
  have hbdry_i : ∑ j : Fin N, edgeIntegral T.poly j
      (fun x ↦ (v.valB x - v.val₀ x) * ⟪ψ_i.toFun x, T.outNormal j⟫_ℝ) =
      edgeIntegral T.poly i (fun x ↦ nonconvexEdgeBubble T hT i x * (v.val₀ x - v.valB x) ^ 2) := by
    rw [Finset.sum_eq_single i]
    · rw [edgeIntegral_def, edgeIntegral_def]; congr 1
      refine intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ ?_
      dsimp only [ψ_i]
      simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        T.norm_outNormal i, one_pow, mul_one, hw_agree t ht]; ring
    · intro j _ hji; rw [edgeIntegral_def]
      have hint0 : (∫ t in (0 : ℝ)..1,
          (fun x ↦ (v.valB x - v.val₀ x) * ⟪ψ_i.toFun x, T.outNormal j⟫_ℝ)
            ((1 - t) • T.poly j + t • T.poly (finRotate N j))) = 0 := by
        rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
        have hbub0 := nonconvexEdgeBubble_eq_zero_on_edge_of_ne T hT (i := i) (j := j) hji
          (mem_edgeSet_segment T.poly j (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht))
        change (v.valB _ - v.val₀ _) *
          ⟪(nonconvexEdgeBubble T hT i _ * w_i _) • T.outNormal i, T.outNormal j⟫_ℝ = 0
        rw [hbub0, zero_mul, zero_smul, inner_zero_left, mul_zero]
      rw [hint0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let E_i : ℝ := edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2)
  have hE_eq : E_i = edgeLength T.poly i * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2 := by
    simp only [E_i, edgeIntegral_def]; congr 1
    refine intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ ?_
    have hw_t : w_i ((1 - t) • T.poly i + t • T.poly (finRotate N i)) = f_i.1.eval t := hwi_seg t
    rw [hw_agree t ht] at hw_t
    calc (v.val₀ ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
          v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2
      _ = (v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) -
            v.val₀ ((1 - t) • T.poly i + t • T.poly (finRotate N i))) ^ 2 := by ring
      _ = (f_i.1.eval t) ^ 2 := by rw [hw_t]
  obtain ⟨M, hNM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hcoerc_i : δ ^ (2 * (N - 1)) * c_edge * E_i ≤
      edgeIntegral T.poly i (fun x ↦ nonconvexEdgeBubble T hT i x * (v.val₀ x - v.valB x) ^ 2) := by
    subst hNM; simp only [Nat.add_sub_cancel]
    let i' : Fin (M + 1) := i
    let α : Fin M → ℝ := fun m ↦ T.normEdgeLinear hT (i'.succAbove m) (T.poly i')
    let β : Fin M → ℝ := fun m ↦
      T.normEdgeLinear hT (i'.succAbove m) (T.poly (finRotate (M + 1) i')) - α m
    let S_m : Fin M → ℝ := fun m ↦ max |α m| |α m + β m|
    have hS_ge : ∀ m : Fin M, δ ≤ S_m m := by
      intro m
      refine (hsep.2 i' (i'.succAbove m) (i'.succAbove_ne m).symm).trans
        (supNormOn_le_of_forall ⟨T.poly i',
          by simpa using mem_edgeSet_segment T.poly i' (left_mem_Icc.mpr zero_le_one)⟩
          fun x hx ↦ ?_)
      rw [Polygon.edgeSet] at hx; rcases hx with ⟨t, ht, rfl⟩
      have hline : AffineMap.lineMap (T.poly i') (T.poly (finRotate (M + 1) i')) t =
          (1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i') := by
        rw [AffineMap.lineMap_apply_module']; module
      rw [hline, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hhT.le) (abs_nonneg _)),
        ← abs_normEdgeLinear_eq T hhT]
      have haff : T.normEdgeLinear hT (i'.succAbove m)
          ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) =
          (1 - t) * α m + t * (α m + β m) := by
        simp only [α, β, PolygonalElement.normEdgeLinear_def]
        have hsub : ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
            T.poly (i'.succAbove m) =
            (1 - t) • (T.poly i' - T.poly (i'.succAbove m)) +
            t • (T.poly (finRotate (M + 1) i') - T.poly (i'.succAbove m)) := by module
        rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial,
          conj_trivial]; ring
      rw [haff]
      calc |(1 - t) * α m + t * (α m + β m)|
        _ ≤ |(1 - t) * α m| + |t * (α m + β m)| := abs_add_le _ _
        _ = (1 - t) * |α m| + t * |α m + β m| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * S_m m + t * S_m m := by
            have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have ht0 : 0 ≤ t := ht.1
            exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = S_m m := by ring
    let a : Fin M → ℝ := fun m ↦ (S_m m)⁻¹ * α m
    let b : Fin M → ℝ := fun m ↦ (S_m m)⁻¹ * β m
    have hab_unit : ∀ m : Fin M, max |a m| |a m + b m| = 1 := by
      intro m; have hSm_pos : 0 < S_m m := lt_of_lt_of_le hδ (hS_ge m)
      have h1 : |a m| = (S_m m)⁻¹ * |α m| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hSm_pos.le)]
      have h2 : |a m + b m| = (S_m m)⁻¹ * |α m + β m| := by
        rw [← mul_add, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSm_pos.le)]
      rw [h1, h2, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hSm_pos.le),
        inv_mul_cancel₀ hSm_pos.ne']
    have hprod_ge : ∀ t : ℝ, δ ^ (2 * M) * (∏ m : Fin M, (a m + b m * t) ^ 2) ≤
        nonconvexEdgeBubble T hT i' ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) := by
      intro t
      have hbij : nonconvexEdgeBubble T hT i'
          ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) =
          ∏ m : Fin M, (α m + β m * t) ^ 2 := by
        rw [nonconvexEdgeBubble_def]
        refine (Finset.prod_bij (fun (m : Fin M) _ ↦ i'.succAbove m)
          (fun m _ ↦ Finset.mem_erase.mpr ⟨i'.succAbove_ne m, Finset.mem_univ _⟩)
          (fun m₁ _ m₂ _ h ↦ i'.succAbove_right_injective h)
          (fun j hj ↦ ?_) (fun m _ ↦ ?_)).symm
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
          exact ⟨m, Finset.mem_univ m, rfl⟩
        · congr 1; simp only [α, β, PolygonalElement.normEdgeLinear_def]
          have hsub : ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
              T.poly (i'.succAbove m) =
              (T.poly i' - T.poly (i'.succAbove m)) +
              t • ((T.poly (finRotate (M + 1) i') - T.poly (i'.succAbove m)) -
                (T.poly i' - T.poly (i'.succAbove m))) := by module
          simp only [hsub, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]; ring
      rw [hbij, show 2 * M = M * 2 by ring, pow_mul]
      have hconst : (δ ^ M) ^ 2 = ∏ _m : Fin M, δ ^ 2 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      rw [hconst]
      have hmul_prod : (∏ _m : Fin M, δ ^ 2) * (∏ m : Fin M, (a m + b m * t) ^ 2) =
          ∏ m : Fin M, δ ^ 2 * (a m + b m * t) ^ 2 := Finset.prod_mul_distrib.symm
      rw [hmul_prod]
      refine finset_prod_le_prod Finset.univ
        (f := fun m : Fin M ↦ δ ^ 2 * (a m + b m * t) ^ 2)
        (g := fun m : Fin M ↦ (α m + β m * t) ^ 2)
        (fun _ _ ↦ mul_nonneg (sq_nonneg δ) (sq_nonneg _)) fun m _ ↦ ?_
      have hSm_pos : 0 < S_m m := lt_of_lt_of_le hδ (hS_ge m)
      have hfac : α m + β m * t = S_m m * (a m + b m * t) := by
        dsimp [a, b]; rw [mul_assoc (S_m m)⁻¹ (β m) t, ← mul_add, ← mul_assoc,
          mul_inv_cancel₀ hSm_pos.ne', one_mul]
      rw [hfac, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hS_ge m) 2) (sq_nonneg _)
    rw [hE_eq, edgeIntegral_def]
    calc δ ^ (2 * M) * c_edge * (edgeLength T.poly i' * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2)
      _ = edgeLength T.poly i' *
            (δ ^ (2 * M) * (c_edge * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2)) := by ring
      _ ≤ edgeLength T.poly i' * (δ ^ (2 * M) *
            ∫ t in (0 : ℝ)..1, (∏ m : Fin M, (a m + b m * t) ^ 2) * (f_i.1.eval t) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hc_edge a b hab_unit f_i.1 f_i.2) (by positivity)) (edgeLength_nonneg _ _)
      _ = edgeLength T.poly i' * ∫ t in (0 : ℝ)..1,
            δ ^ (2 * M) * (∏ m : Fin M, (a m + b m * t) ^ 2) * (f_i.1.eval t) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          exact congrArg (edgeLength T.poly i' * ·)
            (intervalIntegral.integral_congr fun _ _ ↦ by ring)
      _ ≤ edgeLength T.poly i' * ∫ t in (0 : ℝ)..1,
            nonconvexEdgeBubble T hT i' ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) *
              (v.val₀ ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
                v.valB ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i'))) ^ 2 := by
          have hcont_lhs : Continuous (fun t : ℝ ↦
              δ ^ (2 * M) * (∏ m : Fin M, (a m + b m * t) ^ 2) * (f_i.1.eval t) ^ 2) := by
            continuity
          have hrhs_eq : (∫ t in (0 : ℝ)..1,
              nonconvexEdgeBubble T hT i'
                ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) *
                (v.val₀ ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
                  v.valB ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i'))) ^ 2) =
              ∫ t in (0 : ℝ)..1,
                nonconvexEdgeBubble T hT i'
                  ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) *
                  (f_i.1.eval t) ^ 2 := by
            refine intervalIntegral_eq_of_eqOn_Ioo fun t ht ↦ ?_
            have hw_t : w_i ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) =
                f_i.1.eval t := hwi_seg t
            rw [hw_agree t ht] at hw_t
            have hsq_eq : (v.val₀ ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
                v.valB ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i'))) ^ 2 =
                (f_i.1.eval t) ^ 2 := by
              have : (v.val₀ ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
                  v.valB ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i'))) ^ 2 =
                  (v.valB ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i')) -
                    v.val₀ ((1 - t) • T.poly i' + t • T.poly (finRotate (M + 1) i'))) ^ 2 := by ring
              rw [this, hw_t]
            rw [hsq_eq]
          rw [hrhs_eq]
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
            (hcont_lhs.intervalIntegrable 0 1)
            (((continuous_of_mem_poly (nonconvexEdgeBubble_mem_polyFunSubmodule T hT i')).comp
              (continuous_edge_seg T i')).mul (f_i.1.continuous.pow 2)
              |>.intervalIntegrable 0 1)
            fun t _ ↦ mul_le_mul_of_nonneg_right (hprod_ge t) (sq_nonneg _))
            (edgeLength_nonneg _ _)
  have hC1d_nn : 0 ≤ C_1d := by
    have h0 := hC_1d 1 (Polynomial.mem_degreeLE.mpr
      ((Polynomial.degree_C_le (a := (1 : ℝ))).trans
        (WithBot.coe_le_coe.mpr (Nat.zero_le k)))) 0
      (mem_Icc.mpr ⟨by have h2d : 0 ≤ 2 / δ := div_nonneg (by norm_num) hδ.le; linarith,
        div_nonneg (by norm_num) hδ.le⟩)
    simp only [Polynomial.eval_one, one_pow, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] at h0; linarith
  have hlen_ge := edgeLength_ge_of_hasSeparatedEdgeLines hN hhT hsep i
  have hψi_norm : cellVecNormSq T ψ_i.toFun ≤
      (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) * hT * E_i := by
    have hvol_T : volume.real T.interiorSet ≤
        hT ^ 2 * volume.real (Metric.closedBall (0 : Vec2) 1) := by
      have hA_img : homothetyAffineEquiv x₀ hhT.ne' '' Metric.closedBall (0 : Vec2) 1 =
          Metric.closedBall x₀ hT := by simpa using homothety_image_closedBall x₀ hhT (R := 1)
      calc volume.real T.interiorSet
        _ ≤ volume.real (Metric.closedBall x₀ hT) :=
            measureReal_mono (hreg.subset_ball.trans Metric.ball_subset_closedBall)
              (isCompact_closedBall _ _).measure_lt_top.ne
        _ = hT ^ 2 * volume.real (Metric.closedBall (0 : Vec2) 1) := by
            rw [← hA_img]; exact volume_real_homothety_image x₀ hhT _
    have hp_i_cb : T.poly i ∈ Metric.closedBall x₀ hT :=
      edgeSet_subset_closedBall_of_starBallRegular hreg i
        (by simpa using mem_edgeSet_segment T.poly i (left_mem_Icc.mpr zero_le_one))
    have hpt_bound : ∀ x ∈ T.interiorSet, ‖ψ_i.toFun x‖ ^ 2 ≤
        (16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2 := by
      intro x hx
      have hxcb : x ∈ Metric.closedBall x₀ hT := Metric.ball_subset_closedBall (hreg.subset_ball hx)
      have hbub_le : nonconvexEdgeBubble T hT i x ≤ (4 : ℝ) ^ (N - 1) := by
        rw [nonconvexEdgeBubble_def]
        have h1 : ∏ j ∈ Finset.univ.erase i, (T.normEdgeLinear hT j x) ^ 2 ≤
            ∏ _j ∈ Finset.univ.erase i, (4 : ℝ) :=
          finset_prod_le_prod (Finset.univ.erase i) (fun _ _ ↦ sq_nonneg _) fun j _ ↦
            normEdgeLinear_sq_le_four_of_mem_closedBall hreg j hxcb
        simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hcoord_mem : edgeCoord T i x ∈ Icc (-(2 / δ)) (2 / δ) := by
        rw [mem_Icc, abs_le.symm, edgeCoord_def, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (edgeLength_nonneg T.poly i))]
        have hdiff_le : ‖x - T.poly i‖ ≤ 2 * hT := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hxcb hp_i_cb
          calc ‖x - T.poly i‖ = ‖(x - x₀) + (x₀ - T.poly i)‖ := by congr 1; abel
            _ ≤ ‖x - x₀‖ + ‖x₀ - T.poly i‖ := norm_add_le _ _
            _ ≤ hT + hT := by gcongr; rwa [norm_sub_rev]
            _ = 2 * hT := by ring
        have hlen_pos := edgeLength_pos_of_isSimple T.isSimple i
        have hinv_le : (edgeLength T.poly i)⁻¹ ≤ (δ * hT)⁻¹ := inv_anti₀ (by positivity) hlen_ge
        calc (edgeLength T.poly i)⁻¹ * |⟪x - T.poly i, edgeTangent T.poly i⟫_ℝ|
          _ ≤ (δ * hT)⁻¹ * (‖x - T.poly i‖ * ‖edgeTangent T.poly i‖) :=
              mul_le_mul hinv_le (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
          _ ≤ (δ * hT)⁻¹ * (2 * hT * 1) := by
              rw [norm_edgeTangent_of_isSimple T.isSimple i]; gcongr
          _ = 2 / δ := by field_simp [hδ.ne', hhT.ne']
      have hw_sq : w_i x ^ 2 ≤ C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2 := by
        dsimp only [w_i]; rw [hwi_eval]; exact hC_1d f_i.1 f_i.2 (edgeCoord T i x) hcoord_mem
      have hnorm_ψ : ‖ψ_i.toFun x‖ ^ 2 = nonconvexEdgeBubble T hT i x ^ 2 * w_i x ^ 2 := by
        simp only [ψ_i, norm_smul, Real.norm_eq_abs, T.norm_outNormal i, mul_one, mul_pow, sq_abs]
      rw [hnorm_ψ]
      calc nonconvexEdgeBubble T hT i x ^ 2 * w_i x ^ 2
        _ ≤ ((4 : ℝ) ^ (N - 1)) ^ 2 * (C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (nonconvexEdgeBubble_nonneg T hT i x) hbub_le 2) hw_sq
              (sq_nonneg _) (by positivity)
        _ = (16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2 := by
            rw [← pow_mul, mul_comm (N - 1) 2, pow_mul]; norm_num; ring
    have hint_f_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    rw [cellVecNormSq_def]
    calc ∫ x in T.interiorSet, ‖ψ_i.toFun x‖ ^ 2
      _ ≤ ∫ _ in T.interiorSet,
            ((16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) :=
          setIntegral_mono_on (integrableOn_cell_of_continuous T
              ((continuous_vecPolyCell ψ_i).norm.pow 2))
            (integrableOn_const T.isBounded_interiorSet.measure_lt_top.ne)
            T.isOpen_interiorSet.measurableSet hpt_bound
      _ = volume.real T.interiorSet *
            ((16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (hT ^ 2 * volume.real (Metric.closedBall (0 : Vec2) 1)) *
            ((16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) :=
          mul_le_mul_of_nonneg_right hvol_T (by positivity)
      _ ≤ (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
            hT * E_i := by
          rw [hE_eq]
          have h1 : hT ^ 2 ≤ δ⁻¹ * hT * edgeLength T.poly i := by
            calc hT ^ 2 = δ⁻¹ * hT * (δ * hT) := by field_simp [hδ.ne']
              _ ≤ δ⁻¹ * hT * edgeLength T.poly i :=
                mul_le_mul_of_nonneg_left hlen_ge (by positivity)
          calc (hT ^ 2 * volume.real (Metric.closedBall (0 : Vec2) 1)) *
                ((16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2)
            _ = hT ^ 2 * (volume.real (Metric.closedBall (0 : Vec2) 1) *
                  (16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) := by ring
            _ ≤ (δ⁻¹ * hT * edgeLength T.poly i) * (volume.real (Metric.closedBall (0 : Vec2) 1) *
                  (16 : ℝ) ^ (N - 1) * C_1d * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) * hT *
                  (edgeLength T.poly i * ∫ t in (0 : ℝ)..1, (f_i.1.eval t) ^ 2) := by ring
  have hE_nn : 0 ≤ E_i := edgeIntegral_nonneg T.poly i fun _ _ ↦ sq_nonneg _
  have hCext_nn : 0 ≤ (16 : ℝ) ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) *
      C_1d * δ⁻¹ := by positivity
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · dsimp [E_i] at hE0; rw [← hE0, mul_zero]
    have hφ_nn : 0 ≤ cellVecNormSq T φ.toFun :=
      setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
    have hg_nn : 0 ≤ cellVecNormSq T (gradVec v.val₀) :=
      setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
    positivity
  · have hcs1 := vecPolyCell_inner_le_sqrt_mul_sqrt φ ψ_i
    have hcs2 : -cellVecInner T (gradVec v.val₀) ψ_i.toFun ≤
        Real.sqrt (cellVecNormSq T (gradVec v.val₀)) * Real.sqrt (cellVecNormSq T ψ_i.toFun) := by
      have hneg : -cellVecInner T (gradVec v.val₀) ψ_i.toFun =
          cellVecInner T (gradVec v.val₀) (-ψ_i).toFun := by
        simp only [cellVecInner_def, VecPolyCell.neg_apply, inner_neg_right, integral_neg]
      rw [hneg]
      have hnorm_neg : cellVecNormSq T (-ψ_i).toFun = cellVecNormSq T ψ_i.toFun := by
        simp [cellVecNormSq_def]
      rw [← hnorm_neg]; exact cellVecInner_gradVec_le_sqrt_mul_sqrt hne r hv₀_cd (-ψ_i)
    have hcombined : δ ^ (2 * (N - 1)) * c_edge * E_i ≤
        (Real.sqrt (cellVecNormSq T φ.toFun) + Real.sqrt (cellVecNormSq T (gradVec v.val₀))) *
          Real.sqrt ((16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
            hT * E_i) := by
      have hlin : edgeIntegral T.poly i
          (fun x ↦ nonconvexEdgeBubble T hT i x * (v.val₀ x - v.valB x) ^ 2) ≤
          (Real.sqrt (cellVecNormSq T φ.toFun) + Real.sqrt (cellVecNormSq T (gradVec v.val₀))) *
            Real.sqrt (cellVecNormSq T ψ_i.toFun) := by
        have hibp_eq : edgeIntegral T.poly i
            (fun x ↦ nonconvexEdgeBubble T hT i x * (v.val₀ x - v.valB x) ^ 2) =
            cellVecInner T φ.toFun ψ_i.toFun + (-cellVecInner T (gradVec v.val₀) ψ_i.toFun) := by
          have h1 := hibp_i; rw [hbdry_i] at h1; linarith only [h1]
        rw [hibp_eq, add_mul]
        exact add_le_add hcs1 hcs2
      exact hcoerc_i.trans (hlin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hψi_norm)
        (by positivity)))
    have hsq := pow_le_pow_left₀ (by positivity) hcombined 2
    rw [mul_pow, mul_pow (Real.sqrt (cellVecNormSq T φ.toFun) +
      Real.sqrt (cellVecNormSq T (gradVec v.val₀))),
      Real.sq_sqrt (mul_nonneg (mul_nonneg hCext_nn hhT.le) hE_nn)] at hsq
    have h2sq : (Real.sqrt (cellVecNormSq T φ.toFun) +
          Real.sqrt (cellVecNormSq T (gradVec v.val₀))) ^ 2 ≤
        2 * (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) := by
      have hφ_nn : 0 ≤ cellVecNormSq T φ.toFun :=
        setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
      have hg_nn : 0 ≤ cellVecNormSq T (gradVec v.val₀) :=
        setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
      calc (Real.sqrt (cellVecNormSq T φ.toFun) +
              Real.sqrt (cellVecNormSq T (gradVec v.val₀))) ^ 2
        _ ≤ 2 * (Real.sqrt (cellVecNormSq T φ.toFun) ^ 2 +
              Real.sqrt (cellVecNormSq T (gradVec v.val₀)) ^ 2) := add_sq_le
        _ = 2 * (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) := by
            rw [Real.sq_sqrt hφ_nn, Real.sq_sqrt hg_nn]
    have hcancel_E : (δ ^ (2 * (N - 1)) * c_edge) ^ 2 * E_i ≤
        2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) * hT *
          (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) := by
      have h1 : (δ ^ (2 * (N - 1)) * c_edge) ^ 2 * E_i * E_i ≤
          2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) * hT *
            (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) * E_i := by
        calc (δ ^ (2 * (N - 1)) * c_edge) ^ 2 * E_i * E_i
          _ = (δ ^ (2 * (N - 1)) * c_edge) ^ 2 * E_i ^ 2 := by ring
          _ ≤ (Real.sqrt (cellVecNormSq T φ.toFun) +
                Real.sqrt (cellVecNormSq T (gradVec v.val₀))) ^ 2 *
              ((16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
                hT * E_i) := hsq
          _ ≤ (2 * (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀))) *
              ((16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
                hT * E_i) := mul_le_mul_of_nonneg_right h2sq (by positivity)
          _ = 2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) * hT *
                (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) * E_i := by ring
      exact le_of_mul_le_mul_right h1 hE_pos
    have hden_pos : 0 < (δ ^ (2 * (N - 1)) * c_edge) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc hT⁻¹ * E_i * (δ ^ (2 * (N - 1)) * c_edge) ^ 2
      _ = hT⁻¹ * ((δ ^ (2 * (N - 1)) * c_edge) ^ 2 * E_i) := by ring
      _ ≤ hT⁻¹ * (2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
            hT * (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀))) :=
          mul_le_mul_of_nonneg_left hcancel_E (inv_nonneg.mpr hhT.le)
      _ = (hT⁻¹ * hT) * (2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) *
            C_1d * δ⁻¹) * (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀))) := by ring
      _ = 2 * (16 ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) * C_1d * δ⁻¹) *
            (cellVecNormSq T φ.toFun + cellVecNormSq T (gradVec v.val₀)) := by
          rw [inv_mul_cancel₀ hhT.ne', one_mul]

/-- **Cell-wise discrete weak gradient norm equivalence (Wang 2025, Lemma 4.2)**:
for every `N ≥ 3`, `k q : ℕ` (`q ≤ k`), `ρ > 0`, `δ > 0`, and `r ≥ 2 * N + k - 1`, there exist
constants `C₁ > 0` and `C₂ > 0` depending only on `N, k, ρ, δ, r` such that on every
star-ball-regular polygonal element `T` with separated edge lines
`HasSeparatedEdgeLines T.poly hT δ`
and every weak function `v = {v_0, v_b}` with `v_0 ∈ P_k(ℝ²)` and `v_b|_{e_i} ∈ P_q(e_i)`,
`C₁ (‖∇v_0‖_{T°}^2 + h_T^{-1} ‖v_0 - v_b‖_{∂T}^2) ≤ ‖∇_{w,r,T} v‖_{T°}^2 ≤
C₂ (‖∇v_0‖_{T°}^2 + h_T^{-1} ‖v_0 - v_b‖_{∂T}^2)`. -/
theorem exists_cell_discreteWeakGrad_equiv {N : ℕ} (hN : 3 ≤ N) (k q : ℕ) (hqk : q ≤ k)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {r : ℕ} (hr : 2 * N + k - 1 ≤ r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallRegular T x₀ hT ρ →
      HasSeparatedEdgeLines T.poly hT δ →
      ∀ (hne : T.interiorSet.Nonempty) {v : WeakFunction},
        v.val₀ ∈ Module.polyFunSubmodule Vec2 k →
        (∀ i : Fin N, ∃ p ∈ Module.polyFunSubmodule Vec2 q,
          ∀ t ∈ Ioo (0 : ℝ) 1,
            v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)) =
              p ((1 - t) • T.poly i + t • T.poly (finRotate N i))) →
        C₁ * (cellVecNormSq T (gradVec v.val₀) +
          hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) ≤
          cellVecNormSq T (discreteWeakGrad hne r v).toFun ∧
        cellVecNormSq T (discreteWeakGrad hne r v).toFun ≤
          C₂ * (cellVecNormSq T (gradVec v.val₀) +
            hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)) := by
  obtain ⟨C_grad, hC_grad_pos, hC_grad⟩ := exists_cell_grad_le_discreteWeakGrad hN k hρ
  obtain ⟨_, _, C_tr, hC_tr_pos, hC_tr⟩ := exists_poly_grad_and_frontier_bound r hρ
  obtain ⟨c_edge, hc_edge_pos, hc_edge⟩ := exists_unit_affine_prod_poly_coercive (N - 1) k
  obtain ⟨C_1d, hC_1d_pos, hC_1d⟩ :=
    exists_poly_eval_sq_le_interval_integral k (div_nonneg zero_le_two hδ.le)
  let C_ext : ℝ := (16 : ℝ) ^ (N - 1) * volume.real (Metric.closedBall (0 : Vec2) 1) *
    C_1d * δ⁻¹
  let C_jump : ℝ := 2 * (N : ℝ) * C_ext * (1 + C_grad) / (δ ^ (2 * (N - 1)) * c_edge) ^ 2
  let C₁ : ℝ := (C_grad + C_jump + 1)⁻¹
  let C₂ : ℝ := 2 * (1 + C_tr) + 1
  refine ⟨C₁, by positivity, C₂, by positivity, fun {T} {x₀} {hT} hreg hsep hne {v} hv₀ hvB ↦ ?_⟩
  have hhT : 0 < hT := hreg.hT_pos
  have hvB_int : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ v.valB ((1 - t) • T.poly i + t • T.poly (finRotate N i)))
        volume 0 1 := by
    intro i; obtain ⟨p, hp, hvp⟩ := hvB i
    refine (((continuous_of_mem_poly hp).comp (continuous_edge_seg T i)).intervalIntegrable 0 1)
      |>.congr_ae ?_
    rw [uIoc_of_le (zero_le_one (α := ℝ)), Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 1)] with
      t ht1 htioc
    exact (hvp t ⟨htioc.1, lt_of_le_of_ne htioc.2 ht1⟩).symm
  refine ⟨?_, cellVecNormSq_discreteWeakGrad_le hreg hne hqk hC_tr_pos
    (fun p hp ↦ (hC_tr hreg p hp).2) hv₀ hvB hvB_int⟩
  have hgrad_bound := hC_grad hr hreg hne hv₀ hvB_int
  have hjump_sum : hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB) ≤
      C_jump * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
    have hfr_eq : frontierNormSq T.poly (v.val₀ - v.valB) =
        ∑ i : Fin N, edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2) := by
      simp [frontierNormSq_def, frontierInner_def, frontierIntegral_def, sq]
    rw [hfr_eq, Finset.mul_sum]
    have hsum_step : (cellVecNormSq T (discreteWeakGrad hne r v).toFun +
          cellVecNormSq T (gradVec v.val₀)) ≤
        (1 + C_grad) * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
      calc cellVecNormSq T (discreteWeakGrad hne r v).toFun + cellVecNormSq T (gradVec v.val₀)
        _ ≤ 1 * cellVecNormSq T (discreteWeakGrad hne r v).toFun +
              C_grad * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by
            rw [one_mul]; exact add_le_add_right hgrad_bound _
        _ = (1 + C_grad) * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by ring
    calc ∑ i : Fin N, hT⁻¹ * edgeIntegral T.poly i (fun x ↦ (v.val₀ x - v.valB x) ^ 2)
      _ ≤ ∑ _i : Fin N, (2 * C_ext / (δ ^ (2 * (N - 1)) * c_edge) ^ 2) *
            (cellVecNormSq T (discreteWeakGrad hne r v).toFun + cellVecNormSq T (gradVec v.val₀)) :=
          Finset.sum_le_sum fun i _ ↦ edge_jump_le_of_separated hN hreg hsep hne hqk hr
            hc_edge_pos hc_edge hC_1d hv₀ hvB hvB_int i
      _ = (N : ℝ) * (2 * C_ext / (δ ^ (2 * (N - 1)) * c_edge) ^ 2) *
            (cellVecNormSq T (discreteWeakGrad hne r v).toFun +
              cellVecNormSq T (gradVec v.val₀)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (N : ℝ) * (2 * C_ext / (δ ^ (2 * (N - 1)) * c_edge) ^ 2) *
            ((1 + C_grad) * cellVecNormSq T (discreteWeakGrad hne r v).toFun) :=
          mul_le_mul_of_nonneg_left hsum_step (by positivity)
      _ = C_jump * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by dsimp [C_jump]; ring
  have hdw_nn : 0 ≤ cellVecNormSq T (discreteWeakGrad hne r v).toFun :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  have hC₁_pos : 0 < C_grad + C_jump + 1 := by positivity
  dsimp [C₁]; rw [inv_mul_le_iff₀ hC₁_pos]
  calc cellVecNormSq T (gradVec v.val₀) + hT⁻¹ * frontierNormSq T.poly (v.val₀ - v.valB)
    _ ≤ C_grad * cellVecNormSq T (discreteWeakGrad hne r v).toFun +
          C_jump * cellVecNormSq T (discreteWeakGrad hne r v).toFun :=
        add_le_add hgrad_bound hjump_sum
    _ ≤ C_grad * cellVecNormSq T (discreteWeakGrad hne r v).toFun +
          C_jump * cellVecNormSq T (discreteWeakGrad hne r v).toFun +
          1 * cellVecNormSq T (discreteWeakGrad hne r v).toFun :=
        le_add_of_nonneg_right (mul_nonneg zero_le_one hdw_nn)
    _ = (C_grad + C_jump + 1) * cellVecNormSq T (discreteWeakGrad hne r v).toFun := by ring


end DiscreteGradientNorm

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
