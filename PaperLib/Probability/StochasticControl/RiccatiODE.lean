module

public import PaperLib.Probability.StochasticControl.FundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Carathéodory Backward Matrix Riccati Equations

This module develops global existence, positive semidefiniteness, uniqueness, and
almost-everywhere congruence for the finite-horizon Carathéodory backward matrix differential
Riccati equation on $[0, T]$ under standard Lean axioms:

1. **Carathéodory backward Riccati solution (`Matrix.backwardRiccati`)**:
   solves $P(t) = G + \int_t^T (A(s)^\top P(s) + P(s) A(s) + Q(s) -
   P(s) B(s) R(s)^{-1} B(s)^\top P(s))\,ds$ on $[0, T]$ under measurable, essentially bounded
   $A, B, Q$, symmetric positive semidefinite $Q, G$, and uniformly coercive symmetric $R(s)$, via
   the Joseph-stabilized \emph{a priori} linear majorant bound and weighted Bielecki Picard
   contraction on radially truncated symmetric matrices.
2. **Structural properties and uniqueness**:
   `Matrix.backwardRiccati_terminal`, `Matrix.continuous_backwardRiccati`,
   `Matrix.continuousOn_backwardRiccati`, `Matrix.isSymm_backwardRiccati`,
   `Matrix.posSemidef_backwardRiccati`, `Matrix.backwardRiccati_eq_integral`,
   `Matrix.eq_backwardRiccati_of_eq_integral`, `Matrix.backwardRiccati_congr_Icc`, and
   `Matrix.backwardRiccati_zero`.
-/

noncomputable section

open MeasureTheory Filter Set Finset
open scoped Topology Matrix MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

section PrivatePreliminaries

private lemma continuous_matrix_of_entries {α p q : Type*} [TopologicalSpace α]
    {f : α → Matrix p q ℝ} (hf : ∀ i j, Continuous fun x ↦ f x i j) : Continuous f :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j

private lemma continuousOn_matrix_of_entries {α p q : Type*} [TopologicalSpace α]
    {f : α → Matrix p q ℝ} {s : Set α} (hf : ∀ i j, ContinuousOn (fun x ↦ f x i j) s) :
    ContinuousOn f s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hf i j

private lemma continuous_matrix_mul {p q r : Type*} [Fintype q] :
    Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 * P.2 :=
  continuous_matrix_of_entries fun i k ↦ by
    change Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ ∑ j : q, P.1 i j * P.2 j k
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 i j).mul
      (by fun_prop : Continuous fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.2 j k)

private lemma aestronglyMeasurable_matrix_mul {α p q r : Type*} [MeasurableSpace α]
    {μ : Measure α} [Fintype q] {F : α → Matrix p q ℝ} {G : α → Matrix q r ℝ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x ↦ F x * G x) μ :=
  continuous_matrix_mul.comp_aestronglyMeasurable (hF.prodMk hG)

private lemma continuous_transpose_matrix {p q : Type*} :
    Continuous (Matrix.transpose : Matrix p q ℝ → Matrix q p ℝ) :=
  continuous_matrix_of_entries fun _ _ ↦ by fun_prop

private lemma aestronglyMeasurable_transpose {α p q : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → Matrix p q ℝ} (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x ↦ (F x)ᵀ) μ :=
  continuous_transpose_matrix.comp_aestronglyMeasurable hF

private lemma norm_transpose_eq {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] (M : Matrix p q ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact Matrix.l2_opNorm_conjTranspose M

private lemma norm_mul₃_le {p q r s : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    (X : Matrix p q ℝ) (Y : Matrix q r ℝ) (Z : Matrix r s ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul X Y) (norm_nonneg Z))

private lemma aestronglyMeasurable_matrix_inv {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] [DecidableEq m] {R : α → Matrix m m ℝ} (hR : AEStronglyMeasurable R μ) :
    AEStronglyMeasurable (fun x ↦ (R x)⁻¹) μ := by
  have hfun : (fun x ↦ (R x)⁻¹) = fun x ↦ ((R x).det)⁻¹ • (R x).adjugate := by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  have hdet : AEStronglyMeasurable (fun x ↦ ((R x).det)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable
      ((continuous_id.matrix_det).comp_aestronglyMeasurable hR).aemeasurable).aestronglyMeasurable
  exact hdet.smul ((continuous_id.matrix_adjugate).comp_aestronglyMeasurable hR)

private lemma continuousOn_matrix_inv {α m : Type*} [TopologicalSpace α]
    [Fintype m] [DecidableEq m] {U : α → Matrix m m ℝ} {s : Set α}
    (hU : ContinuousOn U s) (hunit : ∀ x ∈ s, IsUnit (U x)) :
    ContinuousOn (fun x ↦ (U x)⁻¹) s := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  have hfun : (fun x ↦ (U x)⁻¹ i j) = fun x ↦ ((U x).det)⁻¹ * (U x).adjugate i j := by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hdet : ContinuousOn (fun x ↦ (U x).det) s := (continuous_id.matrix_det).comp_continuousOn hU
  have hadj_mat : Continuous fun M : Matrix m m ℝ ↦ M.adjugate i j := by
    have h0 : Continuous fun M : Matrix m m ℝ ↦ M.adjugate := continuous_id.matrix_adjugate
    fun_prop
  exact (hdet.inv₀ fun x hx ↦
    ((Matrix.isUnit_iff_isUnit_det (U x)).mp (hunit x hx)).ne_zero).mul
    (hadj_mat.comp_continuousOn hU)

private def transposeLinearIsometry {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] : Matrix p q ℝ →ₗᵢ[ℝ] Matrix q p ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv p q ℝ ℝ).toLinearMap
  norm_map' M := by change ‖Mᵀ‖ = ‖M‖; exact norm_transpose_eq M

private lemma intervalIntegral_transpose {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (f : ℝ → Matrix p q ℝ) (a b : ℝ) :
    (∫ s in a..b, f s)ᵀ = ∫ s in a..b, (f s)ᵀ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact (transposeLinearIsometry.integral_comp_comm f).symm
  · have hcomm : (∫ s in Ioc b a, f s)ᵀ = ∫ s in Ioc b a, (f s)ᵀ :=
      (transposeLinearIsometry.integral_comp_comm f).symm
    rw [intervalIntegral.integral_symm b a, Matrix.transpose_neg,
      intervalIntegral.integral_of_le hba, hcomm,
      intervalIntegral.integral_symm b a (f := fun s ↦ (f s)ᵀ),
      intervalIntegral.integral_of_le hba]

private def entryCLM {p q : Type*} [Fintype p] [Fintype q]
    (i : p) (j : q) : Matrix p q ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private def leftMulCLM {p q r : Type*} [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) : Matrix q r ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ A * B, map_add' := Matrix.mul_add A, map_smul' := fun _ _ ↦ by simp }

private def rightMulCLM {p q r : Type*} [Fintype p] [Fintype q]
    (B : Matrix q r ℝ) : Matrix p q ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * B, map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B,
      map_smul' := fun _ _ ↦ by simp }

private def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v),
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ L (f x)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_of_bdd_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b s t K : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    (hK : ∀ᵐ u ∂volume.restrict (Icc a b), ‖f u‖ ≤ K) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume s t := by
  have hint : IntegrableOn f (Icc a b) :=
    Integrable.mono' (integrableOn_const (C := max K 0) isCompact_Icc.measure_lt_top.ne) hf
      (hK.mono fun _ hu ↦ hu.trans (le_max_left K 0))
  rcases le_total s t with hst | hts
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)))
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mpr
      (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 hs.2)))).symm

private lemma posSemidef_transpose_mul_mul {p q : Type*} [Fintype p] [Finite q]
    {H : Matrix p p ℝ} (hH : H.PosSemidef) (M : Matrix p q ℝ) : (Mᵀ * H * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose {p q : Type*} [Fintype q] [Finite p]
    {H : Matrix q q ℝ} (hH : H.PosSemidef) (M : Matrix p q ℝ) : (M * H * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hH.mul_mul_conjTranspose_same M

private lemma posSemidef_intervalIntegral {n : Type*} [Fintype n] [DecidableEq n]
    {J : ℝ → Matrix n n ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hJ_int : IntervalIntegrable J volume c d)
    (hJ_psd : ∀ᵐ u ∂volume.restrict (Icc a b), (J u).PosSemidef) :
    (∫ u in c..d, J u).PosSemidef := by
  have hae_cd : ∀ᵐ u ∂volume.restrict (Ioc c d), (J u).PosSemidef :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hac hdb)) le_rfl)
      hJ_psd
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      intervalIntegral_transpose, intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_of_le hcd]
    exact integral_congr_ae (hae_cd.mono fun _ hu ↦ by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hu.isHermitian)
  · change 0 ≤ quadFormCLM x (∫ u in c..d, J u)
    rw [← (quadFormCLM x).intervalIntegral_comp_comm hJ_int, intervalIntegral.integral_of_le hcd]
    exact integral_nonneg_of_ae (hae_cd.mono fun _ hu ↦ by
      simpa [quadFormCLM] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hu).2 x)

private lemma norm_le_of_posSemidef_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hYX : (Y - X).PosSemidef) : ‖X‖ ≤ ‖Y‖ := by
  let S : Matrix n n ℝ := CFC.sqrt X
  have hS_sq : S * S = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hS_le : ‖S‖ ≤ Real.sqrt ‖Y‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg ‖Y‖) fun v ↦ ?_
    have hinner_S : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S v‖ ^ 2 = ⟪v, X.toEuclideanLin v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simpa [S, Matrix.mul_one, hS_sq] using
        Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (𝕜 := ℝ) X 1 v
    have hsub_nn : 0 ≤ ⟪v, (Y - X).toEuclideanLin v⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hYX).2 v.ofLp
    have hle_XY : ⟪v, X.toEuclideanLin v⟫ ≤ ⟪v, Y.toEuclideanLin v⟫ := by
      have hlin : (Y - X).toEuclideanLin v = Y.toEuclideanLin v - X.toEuclideanLin v := by
        simp [map_sub]
      rw [hlin, inner_sub_right] at hsub_nn; linarith
    have hY_cs : ⟪v, Y.toEuclideanLin v⟫ ≤ (Real.sqrt ‖Y‖ * ‖v‖) ^ 2 := by
      have h1 : ⟪v, Y.toEuclideanLin v⟫ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y v‖ :=
        real_inner_le_norm v (Matrix.toEuclideanCLM (𝕜 := ℝ) Y v)
      have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y v‖ ≤ ‖Y‖ * ‖v‖ := by
        simpa [Matrix.l2_opNorm_toEuclideanCLM] using
          (Matrix.toEuclideanCLM (𝕜 := ℝ) Y).le_opNorm v
      have hsq : (Real.sqrt ‖Y‖ * ‖v‖) ^ 2 = ‖Y‖ * (‖v‖ * ‖v‖) := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg Y), sq]
      nlinarith [norm_nonneg v]
    exact le_of_sq_le_sq (hinner_S.le.trans (hle_XY.trans hY_cs))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  calc ‖X‖ = ‖S * S‖ := by rw [hS_sq]
    _ ≤ ‖S‖ * ‖S‖ := Matrix.l2_opNorm_mul S S
    _ ≤ Real.sqrt ‖Y‖ * Real.sqrt ‖Y‖ :=
      mul_le_mul hS_le hS_le (norm_nonneg S) (Real.sqrt_nonneg ‖Y‖)
    _ = ‖Y‖ := Real.mul_self_sqrt (norm_nonneg Y)

private lemma coercive_inv_props {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} {c : ℝ} (hM_symm : M.IsSymm) (hc : 0 < c)
    (hcoerc : (M - c • 1).PosSemidef) :
    M.PosDef ∧ IsUnit M ∧ (M⁻¹).PosDef ∧ (M⁻¹).IsSymm ∧
      (c⁻¹ • (1 : Matrix m m ℝ) - M⁻¹).PosSemidef ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have hM_pd : M.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    · have hsub := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcoerc).2 x
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
      have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_self_star_pos_iff.mpr hx
      rw [star_trivial] at hxx ⊢; nlinarith
  have hM_unit : IsUnit M := hM_pd.isUnit
  have hMinv_pd : (M⁻¹).PosDef := hM_pd.inv
  have hMinv_symm : (M⁻¹).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hMinv_pd.isHermitian
  have hMinv_le : (c⁻¹ • (1 : Matrix m m ℝ) - M⁻¹).PosSemidef := by
    let U : Matrix m m ℝ := CFC.sqrt (M⁻¹)
    have hU_psd : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M⁻¹))
    have hU_symm : Uᵀ = U := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hU_psd.isHermitian
    have hU_sq : U * U = M⁻¹ := CFC.sqrt_mul_sqrt_self (M⁻¹) hMinv_pd.posSemidef.nonneg
    have hU_det : IsUnit U.det := by
      have hd : (M⁻¹).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (M⁻¹)).mp hMinv_pd.isUnit).ne_zero
      rw [← hU_sq, Matrix.det_mul] at hd
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd)
    have hM_eq : M = U⁻¹ * U⁻¹ := by
      rw [← Matrix.nonsing_inv_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit),
        ← hU_sq, Matrix.mul_inv_rev]
    have hconj : c⁻¹ • (U * (M - c • 1) * Uᵀ) = c⁻¹ • (1 : Matrix m m ℝ) - M⁻¹ := by
      rw [hU_symm, Matrix.mul_sub, Matrix.sub_mul]
      have h1 : U * M * U = 1 := by
        rw [hM_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU_det, Matrix.one_mul,
          Matrix.nonsing_inv_mul U hU_det]
      have h2 : U * (c • (1 : Matrix m m ℝ)) * U = c • M⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_sq]
      rw [h1, h2, smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [← hconj]; exact (posSemidef_mul_mul_transpose hcoerc U).smul (inv_nonneg.mpr hc.le)
  have hnorm : ‖M⁻¹‖ ≤ c⁻¹ := by
    refine (norm_le_of_posSemidef_of_posSemidef_sub hMinv_pd.posSemidef hMinv_le).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hc.le) Matrix.l2_opNorm_one_le
  exact ⟨hM_pd, hM_unit, hMinv_pd, hMinv_symm, hMinv_le, hnorm⟩

private lemma intervalIntegral_ibp_scalar {F G f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ u in a..t, f u)
    (hG : ∀ t ∈ Icc a b, G t = G a + ∫ u in a..t, g u) :
    F b * G b - F a * G a = ∫ t in a..b, (F t * g t + f t * G t) := by
  let μ := volume.restrict (Ioc a b)
  let If (t : ℝ) : ℝ := ∫ u in a..t, f u; let Ig (t : ℝ) : ℝ := ∫ u in a..t, g u
  have hf_int : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  have hg_int : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μ.prod μ) := hf_int.mul_prod hg_int
  let S₁ : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}; let S₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hae : ∀ᵐ t ∂μ, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hsec1 : ∀ t ∈ Ioc a b,
      ∫ u, S₁.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (u, t) ∂μ = If t * g t := fun t ht ↦ by
    have hind : (fun u ↦ S₁.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (u, t)) =
        (Iic t).indicator (fun u ↦ f u * g t) := by ext u; by_cases h : u ≤ t <;> simp [S₁, h]
    rw [hind, integral_indicator measurableSet_Iic, integral_mul_const]; congr 1
    change ∫ u in Iic t, f u ∂μ = ∫ u in a..t, f u
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le ht.2,
      intervalIntegral.integral_of_le ht.1.le]
  have hsec2 : ∀ t ∈ Ioc a b,
      ∫ u, S₂.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (t, u) ∂μ = f t * Ig t := fun t ht ↦ by
    have hind : (fun u ↦ S₂.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (t, u)) =
        (Iio t).indicator (fun u ↦ f t * g u) := by ext u; by_cases h : u < t <;> simp [S₂, h]
    rw [hind, integral_indicator measurableSet_Iio, integral_const_mul]; congr 1
    change ∫ u in Iio t, g u ∂μ = ∫ u in a..t, g u
    have hIio : Iio t ∩ Ioc a b = Ioo a t := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩
    rw [Measure.restrict_restrict measurableSet_Iio, hIio,
      setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le ht.1.le]
  have hIf : Integrable (fun t ↦ If t * g t) μ :=
    (hprod.indicator hS₁).integral_prod_right.congr (hae.mono hsec1)
  have hIg : Integrable (fun t ↦ f t * Ig t) μ :=
    (hprod.indicator hS₂).integral_prod_left.congr (hae.mono hsec2)
  have hmul : If b * Ig b = ∫ t in a..b, (If t * g t + f t * Ig t) := by
    have hunion : S₁ ∪ S₂ = Set.univ := by ext ⟨u, t⟩; simp [S₁, S₂, le_or_gt]
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ (h1 : _ ≤ _) (h2 : _ < _) ↦ not_lt.mpr h1 h2
    have hsplit : ∫ p, f p.1 * g p.2 ∂(μ.prod μ) =
        (∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ)) + ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) := by
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union hdisj hS₂ hprod.integrableOn hprod.integrableOn]
    have h1 : ∫ p in S₁, f p.1 * g p.2 ∂(μ.prod μ) = ∫ t, If t * g t ∂μ := by
      rw [← integral_indicator hS₁, integral_prod_symm _ (hprod.indicator hS₁)]
      exact integral_congr_ae (hae.mono hsec1)
    have h2 : ∫ p in S₂, f p.1 * g p.2 ∂(μ.prod μ) = ∫ t, f t * Ig t ∂μ := by
      rw [← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂)]
      exact integral_congr_ae (hae.mono hsec2)
    have hp : (∫ u in a..b, f u) * (∫ t in a..b, g t) = ∫ p, f p.1 * g p.2 ∂(μ.prod μ) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact (integral_prod_mul (μ := μ) (ν := μ) f g).symm
    rw [intervalIntegral.integral_of_le hab]
    change If b * Ig b = ∫ t, (If t * g t + f t * Ig t) ∂μ
    rw [integral_add hIf hIg, ← h1, ← h2, ← hsplit, ← hp]
  have hae_eq : (fun t ↦ F t * g t + f t * G t) =ᵐ[μ]
      fun t ↦ (F a * g t + f t * G a) + (If t * g t + f t * Ig t) := by
    filter_upwards [hae] with t ht
    rw [hF t (Ioc_subset_Icc_self ht), hG t (Ioc_subset_Icc_self ht)]; dsimp only [If, Ig]; ring
  have hlin_int : Integrable (fun t ↦ F a * g t + f t * G a) μ :=
    (hg_int.const_mul (F a)).add (hf_int.mul_const (G a))
  rw [intervalIntegral.integral_of_le hab, integral_congr_ae hae_eq]
  have hlin_eq : ∫ t, (F a * g t + f t * G a) ∂μ =
      F a * (∫ t in a..b, g t) + (∫ t in a..b, f t) * G a := by
    change ∫ t, ((fun t ↦ F a * g t) t + (fun t ↦ f t * G a) t) ∂μ = _
    rw [integral_add (hg_int.const_mul (F a)) (hf_int.mul_const (G a)), integral_const_mul,
      integral_mul_const, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have hrhs : ∫ t, ((F a * g t + f t * G a) + (If t * g t + f t * Ig t)) ∂μ =
      F a * (∫ t in a..b, g t) + (∫ t in a..b, f t) * G a +
        ∫ t in a..b, (If t * g t + f t * Ig t) := by
    simpa only [Pi.add_apply, intervalIntegral.integral_of_le hab, hlin_eq] using
      integral_add hlin_int (hIf.add hIg)
  rw [hrhs, ← hmul, hF b (right_mem_Icc.mpr hab), hG b (right_mem_Icc.mpr hab)]; ring

private lemma intervalIntegrable_continuousOn_matrix_mul {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    {F : ℝ → Matrix p q ℝ} {g : ℝ → Matrix q r ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun u ↦ F u * g u) volume a b := by
  classical
  have heq : (fun u ↦ F u * g u) =
      ∑ i : p, ∑ k : r, ∑ j : q, fun u ↦ (F u i j * g u j k) • Matrix.single i k (1 : ℝ) := by
    ext u i' k'; simp [Finset.sum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single, ite_and]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun k _ ↦
      IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hF_ij : ContinuousOn (fun u ↦ F u i j) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact (entryCLM i j).continuous.comp_continuousOn hF
  exact ((clm_intervalIntegrable (entryCLM j k) hg).continuousOn_mul hF_ij).smul_continuousOn
    continuousOn_const

private lemma intervalIntegrable_matrix_mul_continuousOn {p q r : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    {f : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hG : ContinuousOn G (Icc a b)) :
    IntervalIntegrable (fun u ↦ f u * G u) volume a b := by
  classical
  have htr : IntervalIntegrable (fun u ↦ (G u)ᵀ * (f u)ᵀ) volume a b :=
    intervalIntegrable_continuousOn_matrix_mul hab
      (continuous_transpose_matrix.comp_continuousOn hG)
      (clm_intervalIntegrable transposeLinearIsometry.toContinuousLinearMap hf)
  have heq : (fun u ↦ f u * G u) = fun u ↦ transposeLinearIsometry ((G u)ᵀ * (f u)ᵀ) := by
    ext u i j
    change (f u * G u) i j = ((G u)ᵀ * (f u)ᵀ)ᵀ i j
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [heq]; exact clm_intervalIntegrable transposeLinearIsometry.toContinuousLinearMap htr

private lemma matrix_intervalIntegral_ibp {n : Type*} [Fintype n] [DecidableEq n]
    {F G f g : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ u in a..t, f u)
    (hG : ∀ t ∈ Icc a b, G t = G a + ∫ u in a..t, g u) :
    F b * G b - F a * G a = ∫ u in a..b, (F u * g u + f u * G u) := by
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    rw [uIcc_of_le hab] at hc; exact (continuousOn_const.add hc).congr fun t ht ↦ hF t ht
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hg
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    rw [uIcc_of_le hab] at hc; exact (continuousOn_const.add hc).congr fun t ht ↦ hG t ht
  have hint_rhs : IntervalIntegrable (fun u ↦ F u * g u + f u * G u) volume a b :=
    (intervalIntegrable_continuousOn_matrix_mul hab hF_cont hg).add
      (intervalIntegrable_matrix_mul_continuousOn hab hf hG_cont)
  ext i j
  change (F b * G b - F a * G a) i j = entryCLM i j (∫ u in a..b, (F u * g u + f u * G u))
  rw [← (entryCLM i j).intervalIntegral_comp_comm hint_rhs]
  have hibp (k : n) :
      F b i k * G b k j - F a i k * G a k j =
        ∫ u in a..b, (F u i k * g u k j + f u i k * G u k j) :=
    intervalIntegral_ibp_scalar hab
      (clm_intervalIntegrable (entryCLM i k) hf) (clm_intervalIntegrable (entryCLM k j) hg)
      (fun t ht ↦ by
        have h1 := hf.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
        have h2 := congrFun (congrFun (hF t ht) i) k
        rw [Matrix.add_apply] at h2
        exact h2.trans (congrArg (F a i k + ·)
          (by simpa [entryCLM] using ((entryCLM i k).intervalIntegral_comp_comm h1).symm)))
      (fun t ht ↦ by
        have h1 := hg.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
        have h2 := congrFun (congrFun (hG t ht) k) j
        rw [Matrix.add_apply] at h2
        exact h2.trans (congrArg (G a k j + ·)
          (by simpa [entryCLM] using ((entryCLM k j).intervalIntegral_comp_comm h1).symm)))
  have hsum_int : ∀ k ∈ (Finset.univ : Finset n),
      IntervalIntegrable (fun u ↦ F u i k * g u k j + f u i k * G u k j) volume a b := fun k _ ↦ by
    have hF_ik : ContinuousOn (fun u ↦ F u i k) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact (entryCLM i k).continuous.comp_continuousOn hF_cont
    have hG_kj : ContinuousOn (fun u ↦ G u k j) (uIcc a b) := by
      rw [uIcc_of_le hab]; exact (entryCLM k j).continuous.comp_continuousOn hG_cont
    exact ((clm_intervalIntegrable (entryCLM k j) hg).continuousOn_mul hF_ik).add
      ((clm_intervalIntegrable (entryCLM i k) hf).mul_continuousOn hG_kj)
  have hlhs : (F b * G b - F a * G a) i j =
      ∑ k : n, (F b i k * G b k j - F a i k * G a k j) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
  rw [hlhs]; simp_rw [hibp]; rw [(intervalIntegral.integral_finsetSum hsum_int).symm]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    simp [entryCLM, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma matrix_triple_intervalIntegral_ibp {n : Type*} [Fintype n] [DecidableEq n]
    {F G K f g k : ℝ → Matrix n n ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hk : IntervalIntegrable k volume a b)
    (hF : ∀ t ∈ Icc a b, F t = F a + ∫ u in a..t, f u)
    (hG : ∀ t ∈ Icc a b, G t = G a + ∫ u in a..t, g u)
    (hK : ∀ t ∈ Icc a b, K t = K a + ∫ u in a..t, k u) :
    F b * G b * K b - F a * G a * K a =
      ∫ u in a..b, (F u * G u * k u + F u * g u * K u + f u * G u * K u) := by
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    rw [uIcc_of_le hab] at hc; exact (continuousOn_const.add hc).congr fun t ht ↦ hF t ht
  have hG_cont : ContinuousOn G (Icc a b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hg
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    rw [uIcc_of_le hab] at hc; exact (continuousOn_const.add hc).congr fun t ht ↦ hG t ht
  have hFG_int : IntervalIntegrable (fun u ↦ F u * g u + f u * G u) volume a b :=
    (intervalIntegrable_continuousOn_matrix_mul hab hF_cont hg).add
      (intervalIntegrable_matrix_mul_continuousOn hab hf hG_cont)
  have hFG_eq : ∀ t ∈ Icc a b,
      (F t * G t) = F a * G a + ∫ u in a..t, (F u * g u + f u * G u) := fun t ht ↦ by
    have hsub_f := hf.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    have hsub_g := hg.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    exact eq_add_of_sub_eq' (matrix_intervalIntegral_ibp ht.1 hsub_f hsub_g
      (fun u hu ↦ hF u ⟨hu.1, hu.2.trans ht.2⟩) (fun u hu ↦ hG u ⟨hu.1, hu.2.trans ht.2⟩))
  rw [matrix_intervalIntegral_ibp (F := fun t ↦ F t * G t) (G := K)
    (f := fun u ↦ F u * g u + f u * G u) (g := k) hab hFG_int hk hFG_eq hK]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [Matrix.add_mul, ← add_assoc]

private lemma integral_exp_backward {γ b t : ℝ} (hγ : 0 < γ) (_htb : t ≤ b) :
    ∫ s in t..b, Real.exp (γ * (b - s)) = (Real.exp (γ * (b - t)) - 1) / γ := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ - (Real.exp (γ * (b - u)) / γ)) (Real.exp (γ * (b - s))) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ γ * (b - u)) (-γ) s := by
      simpa using ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul γ
    exact (h1.exp.div_const γ).neg.congr_deriv (by field_simp [hγ.ne'])
  have hcont : Continuous fun s ↦ Real.exp (γ * (b - s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable t b)]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

private lemma eq_zero_of_norm_le_backward_integral {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hδ : ContinuousOn δ (Icc a b))
    (hle : ∀ t ∈ Icc a b, ‖δ t‖ ≤ ∫ s in t..b, L * ‖δ s‖) : ∀ t ∈ Icc a b, δ t = 0 := by
  let γ : ℝ := 2 * (L + 1)
  have hγ : 0 < γ := by positivity
  let w : ℝ → ℝ := fun t ↦ Real.exp (-γ * (b - t)) * ‖δ t‖
  have hexp_neg : Continuous fun t ↦ Real.exp (-γ * (b - t)) := by fun_prop
  have hexp_pos : Continuous fun s ↦ Real.exp (γ * (b - s)) := by fun_prop
  obtain ⟨t₀, ht₀, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (hexp_neg.continuousOn.mul hδ.norm)
  have hw_t₀ : w t₀ ≤ (1 / 2 : ℝ) * w t₀ := by
    have hbound_int : ∫ s in t₀..b, L * ‖δ s‖ ≤
        ∫ s in t₀..b, (L + 1) * w t₀ * Real.exp (γ * (b - s)) := by
      refine intervalIntegral.integral_mono_on ht₀.2 ?_ ?_ fun s hs ↦ ?_
      · exact ((continuousOn_const.mul hδ.norm).mono
          (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht₀.2
      · exact (continuous_const.mul hexp_pos).intervalIntegrable t₀ b
      · have hs_max : w s ≤ w t₀ := ht₀_max ⟨ht₀.1.trans hs.1, hs.2⟩
        have hδs : ‖δ s‖ ≤ w t₀ * Real.exp (γ * (b - s)) := by
          have hexp : ‖δ s‖ = w s * Real.exp (γ * (b - s)) := by
            dsimp only [w]
            rw [mul_right_comm, ← Real.exp_add]
            ring_nf
            rw [Real.exp_zero, one_mul]
          rw [hexp]; exact mul_le_mul_of_nonneg_right hs_max (Real.exp_nonneg _)
        calc L * ‖δ s‖ ≤ (L + 1) * ‖δ s‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ (L + 1) * w t₀ * Real.exp (γ * (b - s)) := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hδs (by linarith)
    have heval : ∫ s in t₀..b, (L + 1) * w t₀ * Real.exp (γ * (b - s)) =
        (L + 1) * w t₀ * ((Real.exp (γ * (b - t₀)) - 1) / γ) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_backward hγ ht₀.2]
    have hstep := (hle t₀ ht₀).trans (hbound_int.trans_eq heval)
    have hM_nn : 0 ≤ w t₀ := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    calc w t₀ ≤ Real.exp (-γ * (b - t₀)) *
            ((L + 1) * w t₀ * ((Real.exp (γ * (b - t₀)) - 1) / γ)) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
      _ ≤ Real.exp (-γ * (b - t₀)) * ((L + 1) * w t₀ * (Real.exp (γ * (b - t₀)) / γ)) := by
          gcongr; linarith
      _ = ((L + 1) / γ) * w t₀ * (Real.exp (-γ * (b - t₀)) * Real.exp (γ * (b - t₀))) := by ring
      _ = (1 / 2 : ℝ) * w t₀ := by
          rw [← Real.exp_add]
          have hz : -γ * (b - t₀) + γ * (b - t₀) = 0 := by ring
          have hL1 : L + 1 ≠ 0 := by linarith
          have hdiv : (L + 1) / γ = 1 / 2 := by dsimp only [γ]; field_simp [hL1]
          rw [hz, Real.exp_zero, mul_one, hdiv]
  intro t ht
  have hw0 : w t₀ ≤ 0 := by linarith
  have hw_t : Real.exp (-γ * (b - t)) * ‖δ t‖ ≤ 0 := (ht₀_max ht).trans hw0
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hw_t (Real.exp_pos _))

private lemma eq_zero_of_norm_le_forward_integral {E : Type*} [NormedAddCommGroup E]
    {δ : ℝ → E} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) (hδ : ContinuousOn δ (Icc a b))
    (hle : ∀ t ∈ Icc a b, ‖δ t‖ ≤ ∫ s in a..t, L * ‖δ s‖) : ∀ t ∈ Icc a b, δ t = 0 := by
  let η : ℝ → E := fun t ↦ δ (a + b - t)
  have hη_cont : ContinuousOn η (Icc a b) :=
    hδ.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hη_le : ∀ t ∈ Icc a b, ‖η t‖ ≤ ∫ s in t..b, L * ‖η s‖ := fun t ht ↦ by
    have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ L * ‖δ u‖) (a + b) (a := t)
      (b := b)
    have h1 : a + b - b = a := by ring
    rw [h1] at hcomp
    have hpos : ∫ s in t..b, L * ‖η s‖ = ∫ u in a..(a + b - t), L * ‖δ u‖ := hcomp
    rw [hpos]; exact hle (a + b - t) ht'
  intro t ht
  have h0 := eq_zero_of_norm_le_backward_integral hab hL hη_cont hη_le (a + b - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only [η] at h0
  have hsub : a + b - (a + b - t) = t := by ring
  rwa [hsub] at h0

end PrivatePreliminaries

section PrivateBackwardRiccati

private def symmProj {n : Type*} (X : Matrix n n ℝ) : Matrix n n ℝ := (2 : ℝ)⁻¹ • (X + Xᵀ)

private lemma isSymm_symmProj {n : Type*} (X : Matrix n n ℝ) : (symmProj X).IsSymm := by
  ext i j
  simp only [symmProj, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma symmProj_of_isSymm {n : Type*} {X : Matrix n n ℝ} (hX : X.IsSymm) :
    symmProj X = X := by
  ext i j
  have hij : Xᵀ i j = X i j := congrFun (congrFun hX i) j
  simp only [symmProj, Matrix.smul_apply, Matrix.add_apply, hij, smul_eq_mul]; ring

private lemma symmProj_sub {n : Type*} (X Y : Matrix n n ℝ) :
    symmProj X - symmProj Y = symmProj (X - Y) := by
  ext i j
  simp only [symmProj, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]; ring

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma lyapunov_backward_voc {M H P : ℝ → Matrix n n ℝ} {a b T KM : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hM : AEStronglyMeasurable M (volume.restrict (Icc 0 T)))
    (hKM : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖M u‖ ≤ KM)
    (hH : IntervalIntegrable H volume 0 T) (hP_cont : ContinuousOn P (Icc a b))
    (hP_eq : ∀ t ∈ Icc a b, P t = P b + ∫ u in t..b, ((M u)ᵀ * P u + P u * M u + H u)) :
    ∀ t ∈ Icc a b,
      P t = (fundamentalMatrix M b t)ᵀ * P b * fundamentalMatrix M b t +
        ∫ u in t..b, (fundamentalMatrix M u t)ᵀ * H u * fundamentalMatrix M u t := by
  intro t ht
  have hT : 0 ≤ T := ha.trans (hab.trans hbT)
  have ht0T : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hbT⟩
  have hb0T : b ∈ Icc 0 T := ⟨ha.trans hab, hbT⟩
  let K_fn : ℝ → Matrix n n ℝ := fun u ↦ fundamentalMatrix M u t
  let F_fn : ℝ → Matrix n n ℝ := fun u ↦ (K_fn u)ᵀ
  let k_fn : ℝ → Matrix n n ℝ := fun u ↦ M u * K_fn u
  let f_fn : ℝ → Matrix n n ℝ := fun u ↦ F_fn u * (M u)ᵀ
  let r_fn : ℝ → Matrix n n ℝ := fun u ↦ (M u)ᵀ * P u + P u * M u + H u
  have hK_cont : ContinuousOn K_fn (Icc t b) :=
    (continuousOn_fundamentalMatrix_left hM hKM ht0T).mono (Icc_subset_Icc ht0T.1 hb0T.2)
  have hF_cont : ContinuousOn F_fn (Icc t b) :=
    continuous_transpose_matrix.comp_continuousOn hK_cont
  have hP_tb : ContinuousOn P (Icc t b) := hP_cont.mono (Icc_subset_Icc_left ht.1)
  have hM_int : IntervalIntegrable M volume t b := intervalIntegrable_of_bdd_Icc hM hKM ht0T hb0T
  have hMt_int : IntervalIntegrable (fun u ↦ (M u)ᵀ) volume t b :=
    clm_intervalIntegrable transposeLinearIsometry.toContinuousLinearMap hM_int
  have hk_int : IntervalIntegrable k_fn volume t b :=
    intervalIntegrable_matrix_mul_continuousOn ht.2 hM_int hK_cont
  have hf_int : IntervalIntegrable f_fn volume t b :=
    intervalIntegrable_continuousOn_matrix_mul ht.2 hF_cont hMt_int
  have hH_tb : IntervalIntegrable H volume t b :=
    hH.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc ht0T.1 hb0T.2)
  have hr_int : IntervalIntegrable r_fn volume t b :=
    ((intervalIntegrable_matrix_mul_continuousOn ht.2 hMt_int hP_tb).add
      (intervalIntegrable_continuousOn_matrix_mul ht.2 hP_tb hM_int)).add hH_tb
  have hK_eq : ∀ u ∈ Icc t b, K_fn u = K_fn t + ∫ v in t..u, k_fn v := fun u hu ↦ by
    dsimp only [K_fn, k_fn]; rw [fundamentalMatrix_self]
    exact fundamentalMatrix_eq_integral hM hKM ht0T ⟨ht0T.1.trans hu.1, hu.2.trans hb0T.2⟩
  have hF_eq : ∀ u ∈ Icc t b, F_fn u = F_fn t + ∫ v in t..u, f_fn v := fun u hu ↦ by
    have h1 := congrArg Matrix.transpose (hK_eq u hu)
    rw [Matrix.transpose_add, intervalIntegral_transpose] at h1
    exact h1.trans (congrArg (F_fn t + ·) (intervalIntegral.integral_congr fun _ _ ↦ by
      simp [F_fn, k_fn, f_fn]))
  have hP_tu : ∀ u ∈ Icc t b, P u = P t + ∫ v in t..u, (-r_fn) v := fun u hu ↦ by
    have h_tu := hr_int.mono_set
      (by rw [uIcc_of_le hu.1, uIcc_of_le ht.2]; exact Icc_subset_Icc_right hu.2)
    have h_ub := hr_int.mono_set
      (by rw [uIcc_of_le hu.2, uIcc_of_le ht.2]; exact Icc_subset_Icc_left hu.1)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h_tu h_ub
    have hPt := hP_eq t ht; have hPu := hP_eq u ⟨ht.1.trans hu.1, hu.2⟩
    change P t = P b + ∫ v in t..b, r_fn v at hPt
    change P u = P b + ∫ v in u..b, r_fn v at hPu
    change P u = P t + ∫ v in t..u, - r_fn v
    rw [intervalIntegral.integral_neg, hPt, hPu, ← hadj]; abel
  have hibp := matrix_triple_intervalIntegral_ibp ht.2 hf_int hr_int.neg hk_int hF_eq hP_tu hK_eq
  have hFK_t : F_fn t * P t * K_fn t = P t := by
    dsimp only [F_fn, K_fn]
    rw [fundamentalMatrix_self, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hsimp : ∫ u in t..b,
      (F_fn u * P u * k_fn u + F_fn u * (-r_fn) u * K_fn u + f_fn u * P u * K_fn u) =
      - ∫ u in t..b, F_fn u * H u * K_fn u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [Pi.neg_apply, k_fn, f_fn, r_fn]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hFK_t, hsimp] at hibp
  exact eq_add_of_sub_eq' (by
    have h2 := congrArg Neg.neg hibp; simpa [sub_eq_add_neg, add_comm] using h2)

private lemma norm_symmProj_le (X : Matrix n n ℝ) : ‖symmProj X‖ ≤ ‖X‖ := by
  dsimp only [symmProj]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖X + Xᵀ‖ ≤ ‖X‖ + ‖X‖ := (norm_add_le X Xᵀ).trans_eq (by rw [norm_transpose_eq])
  linarith

private def radVec (R₀ : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  if ‖X‖ ≤ R₀ then X else (R₀ / ‖X‖) • X

private lemma norm_radVec_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (X : Matrix n n ℝ) : ‖radVec R₀ X‖ ≤ R₀ := by
  dsimp only [radVec]; split_ifs with h
  · exact h
  · push Not at h; have hx : 0 < ‖X‖ := hR₀.trans_lt h
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₀ hx.le), div_mul_cancel₀ R₀ hx.ne']

private lemma norm_radVec_sub_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (X Y : Matrix n n ℝ) :
    ‖radVec R₀ X - radVec R₀ Y‖ ≤ 2 * ‖X - Y‖ := by
  have hmix : ∀ A B : Matrix n n ℝ, ‖A‖ ≤ R₀ → R₀ < ‖B‖ →
      ‖A - (R₀ / ‖B‖) • B‖ ≤ 2 * ‖A - B‖ := fun A B hA hB ↦ by
    have hB0 : 0 < ‖B‖ := hR₀.trans_lt hB
    have hdecomp : A - (R₀ / ‖B‖) • B = (A - B) + (1 - R₀ / ‖B‖) • B := by
      rw [sub_smul, one_smul]; abel
    have hcoef : 0 ≤ 1 - R₀ / ‖B‖ := sub_nonneg.mpr ((div_le_one hB0).mpr hB.le)
    have hnorm2 : ‖(1 - R₀ / ‖B‖) • B‖ = ‖B‖ - R₀ := by
      rw [norm_smul, Real.norm_of_nonneg hcoef, sub_mul, one_mul, div_mul_cancel₀ R₀ hB0.ne']
    have h1 : ‖B‖ - ‖A‖ ≤ ‖A - B‖ := by simpa [norm_sub_rev] using norm_sub_norm_le B A
    calc ‖A - (R₀ / ‖B‖) • B‖ ≤ ‖A - B‖ + ‖(1 - R₀ / ‖B‖) • B‖ := hdecomp ▸ norm_add_le _ _
      _ = ‖A - B‖ + (‖B‖ - R₀) := by rw [hnorm2]
      _ ≤ 2 * ‖A - B‖ := by linarith
  dsimp only [radVec]; split_ifs with hX hY hY
  · linarith [norm_nonneg (X - Y)]
  · exact hmix X Y hX (lt_of_not_ge hY)
  · rw [norm_sub_rev, norm_sub_rev X Y]; exact hmix Y X hY (lt_of_not_ge hX)
  · push Not at hX hY
    have hX0 : 0 < ‖X‖ := hR₀.trans_lt hX; have hY0 : 0 < ‖Y‖ := hR₀.trans_lt hY
    have hdecomp : (R₀ / ‖X‖) • X - (R₀ / ‖Y‖) • Y =
        (R₀ / ‖X‖) • (X - Y) + (R₀ / ‖X‖ - R₀ / ‖Y‖) • Y := by rw [smul_sub, sub_smul]; abel
    have hq_le : R₀ / ‖X‖ ≤ 1 := (div_le_one hX0).mpr hX.le
    have h1 : ‖(R₀ / ‖X‖) • (X - Y)‖ ≤ ‖X - Y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₀ hX0.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hq_le
    have h2 : ‖(R₀ / ‖X‖ - R₀ / ‖Y‖) • Y‖ ≤ ‖X - Y‖ := by
      have hcalc : (R₀ / ‖X‖ - R₀ / ‖Y‖) * ‖Y‖ = (R₀ / ‖X‖) * (‖Y‖ - ‖X‖) := by
        field_simp [hX0.ne', hY0.ne']
      calc ‖(R₀ / ‖X‖ - R₀ / ‖Y‖) • Y‖
          = |R₀ / ‖X‖ - R₀ / ‖Y‖| * |‖Y‖| := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg Y)]
        _ = |(R₀ / ‖X‖ - R₀ / ‖Y‖) * ‖Y‖| := (abs_mul _ _).symm
        _ = (R₀ / ‖X‖) * |‖Y‖ - ‖X‖| := by
            rw [hcalc, abs_mul, abs_of_nonneg (div_nonneg hR₀ hX0.le)]
        _ ≤ ‖X - Y‖ := (mul_le_of_le_one_left (abs_nonneg _) hq_le).trans
            (by simpa [norm_sub_rev] using abs_norm_sub_norm_le Y X)
    exact (hdecomp ▸ norm_add_le _ _).trans (by linarith)

private def radialTrunc (R₀ : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ := radVec R₀ (symmProj X)

private lemma isSymm_radialTrunc (R₀ : ℝ) (X : Matrix n n ℝ) : (radialTrunc R₀ X).IsSymm := by
  dsimp only [radialTrunc, radVec]; split_ifs
  · exact isSymm_symmProj X
  · exact (isSymm_symmProj X).smul _

private lemma norm_radialTrunc_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (X : Matrix n n ℝ) :
    ‖radialTrunc R₀ X‖ ≤ R₀ := norm_radVec_le hR₀ (symmProj X)

private lemma norm_radialTrunc_sub_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (X Y : Matrix n n ℝ) :
    ‖radialTrunc R₀ X - radialTrunc R₀ Y‖ ≤ 2 * ‖X - Y‖ :=
  (norm_radVec_sub_le hR₀ (symmProj X) (symmProj Y)).trans
    (by rw [symmProj_sub]; exact mul_le_mul_of_nonneg_left (norm_symmProj_le (X - Y)) zero_le_two)

private lemma continuous_radialTrunc {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    Continuous (radialTrunc R₀ : Matrix n n ℝ → Matrix n n ℝ) := by
  rw [Metric.continuous_iff]; intro X ε hε; refine ⟨ε / 3, by positivity, fun Y hY ↦ ?_⟩
  rw [dist_eq_norm] at hY ⊢; linarith [norm_radialTrunc_sub_le hR₀ Y X]

private lemma radialTrunc_of_isSymm_of_le {R₀ : ℝ} {X : Matrix n n ℝ}
    (hX : X.IsSymm) (hle : ‖X‖ ≤ R₀) : radialTrunc R₀ X = X := by
  dsimp only [radialTrunc, radVec]
  rw [symmProj_of_isSymm hX, ite_eq_left_iff.mpr fun h ↦ absurd hle h]

private def IsCaratheodoryLQOn
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ) : Prop :=
  0 ≤ T ∧
  (AEStronglyMeasurable A (volume.restrict (Icc 0 T)) ∧
    ∃ KA : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖A s‖ ≤ KA) ∧
  (AEStronglyMeasurable B (volume.restrict (Icc 0 T)) ∧
    ∃ KB : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖B s‖ ≤ KB) ∧
  (AEStronglyMeasurable Q (volume.restrict (Icc 0 T)) ∧
    ∃ KQ : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖Q s‖ ≤ KQ) ∧
  AEStronglyMeasurable R (volume.restrict (Icc 0 T)) ∧ G.PosSemidef ∧
  (∀ᵐ s ∂volume.restrict (Icc 0 T), (Q s).PosSemidef) ∧
  (∀ᵐ s ∂volume.restrict (Icc 0 T), (R s).IsSymm) ∧
  ∃ c > (0 : ℝ), ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s - c • 1).PosSemidef

private lemma lq_gain_props {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {T KB c : ℝ}
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    (hKB : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖B s‖ ≤ KB)
    (hR : AEStronglyMeasurable R (volume.restrict (Icc 0 T)))
    (hR_symm : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s).IsSymm) (hc : 0 < c)
    (hR_coerc : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s - c • 1).PosSemidef) :
    let S : ℝ → Matrix n n ℝ := fun s ↦ B s * (R s)⁻¹ * (B s)ᵀ
    AEStronglyMeasurable S (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), (S s).PosSemidef) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), (S s).IsSymm) ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖S s‖ ≤ max KB 0 ^ 2 * c⁻¹ := by
  intro S
  have hS_meas := aestronglyMeasurable_matrix_mul
    (aestronglyMeasurable_matrix_mul hB (aestronglyMeasurable_matrix_inv hR))
    (aestronglyMeasurable_transpose hB)
  have hS_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T), (S s).PosSemidef := by
    filter_upwards [hR_symm, hR_coerc] with s hs_symm hs_coerc
    exact posSemidef_mul_mul_transpose
      (coercive_inv_props hs_symm hc hs_coerc).2.2.1.posSemidef (B s)
  have hS_symm : ∀ᵐ s ∂volume.restrict (Icc 0 T), (S s).IsSymm := hS_psd.mono fun _ hs ↦ by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hs.isHermitian
  refine ⟨hS_meas, hS_psd, hS_symm, ?_⟩
  filter_upwards [hKB, hR_symm, hR_coerc] with s hs_B hs_symm hs_coerc
  have hRinv : ‖(R s)⁻¹‖ ≤ c⁻¹ := (coercive_inv_props hs_symm hc hs_coerc).2.2.2.2.2
  have hB_le : ‖B s‖ ≤ max KB 0 := hs_B.trans (le_max_left KB 0)
  have hBt_le : ‖(B s)ᵀ‖ ≤ max KB 0 := (norm_transpose_eq (B s)).le.trans hB_le
  refine (norm_mul₃_le (B s) (R s)⁻¹ (B s)ᵀ).trans ?_
  calc ‖B s‖ * ‖(R s)⁻¹‖ * ‖(B s)ᵀ‖ ≤ max KB 0 * c⁻¹ * max KB 0 := by gcongr
    _ = max KB 0 ^ 2 * c⁻¹ := by ring

private def riccatiLinearMajorant (A Q : ℝ → Matrix n n ℝ) (G : Matrix n n ℝ) (T t : ℝ) :
    Matrix n n ℝ :=
  (fundamentalMatrix A T t)ᵀ * G * fundamentalMatrix A T t +
    ∫ u in t..T, (fundamentalMatrix A u t)ᵀ * Q u * fundamentalMatrix A u t

private lemma continuousOn_riccatiLinearMajorant {A Q : ℝ → Matrix n n ℝ} {G : Matrix n n ℝ}
    {T KA KQ : ℝ} (hT : 0 ≤ T)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    (hKA : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖A s‖ ≤ KA)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Icc 0 T)))
    (hKQ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖Q s‖ ≤ KQ) :
    ContinuousOn (riccatiLinearMajorant A Q G T) (Icc 0 T) := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hΦ_T_cont := continuousOn_fundamentalMatrix_right hA hKA hT_mem
  have hΦ_0t_cont := continuousOn_fundamentalMatrix_right hA hKA h0_mem
  have hΦ_u0_cont := continuousOn_fundamentalMatrix_left hA hKA h0_mem
  let J₀ : ℝ → Matrix n n ℝ := fun u ↦ (fundamentalMatrix A u 0)ᵀ * Q u * fundamentalMatrix A u 0
  have hJ₀_int : IntervalIntegrable J₀ volume 0 T :=
    intervalIntegrable_matrix_mul_continuousOn hT
      (intervalIntegrable_continuousOn_matrix_mul hT
        (continuous_transpose_matrix.comp_continuousOn hΦ_u0_cont)
        (intervalIntegrable_of_bdd_Icc hQ hKQ h0_mem hT_mem)) hΦ_u0_cont
  have hprim_cont : ContinuousOn (fun t ↦ ∫ u in t..T, J₀ u) (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hJ₀_int
      (by rw [uIcc_of_le hT]; exact hT_mem)
    rw [uIcc_of_le hT] at hc; exact hc.neg.congr fun t _ ↦ intervalIntegral.integral_symm T t
  refine ((((continuous_transpose_matrix.comp_continuousOn hΦ_T_cont).mul
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ G) (Icc 0 T))).mul hΦ_T_cont).add
    (((continuous_transpose_matrix.comp_continuousOn hΦ_0t_cont).mul hprim_cont).mul
    hΦ_0t_cont)).congr fun t ht ↦ ?_
  dsimp only [riccatiLinearMajorant]; congr 1
  have hJ₀_tT : IntervalIntegrable J₀ volume t T :=
    hJ₀_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)
  have hc1 := (leftMulCLM (fundamentalMatrix A 0 t)ᵀ).intervalIntegral_comp_comm hJ₀_tT
  have hc2 := (rightMulCLM (fundamentalMatrix A 0 t)).intervalIntegral_comp_comm
    (clm_intervalIntegrable (leftMulCLM (fundamentalMatrix A 0 t)ᵀ) hJ₀_tT)
  change ∫ u in t..T, (fundamentalMatrix A u t)ᵀ * Q u * fundamentalMatrix A u t =
    rightMulCLM (fundamentalMatrix A 0 t)
      (leftMulCLM (fundamentalMatrix A 0 t)ᵀ (∫ u in t..T, J₀ u))
  rw [← hc1, ← hc2]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht.2] at hu
  have hcoc := (fundamentalMatrix_mul_fundamentalMatrix hA hKA ht h0_mem
    ⟨ht.1.trans hu.1, hu.2⟩).symm
  change (fundamentalMatrix A u t)ᵀ * Q u * fundamentalMatrix A u t =
    ((fundamentalMatrix A 0 t)ᵀ * J₀ u) * fundamentalMatrix A 0 t
  dsimp only [J₀]; rw [hcoc, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma apriori_riccati_bound
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {T tStar : ℝ}
    (hlq : IsCaratheodoryLQOn A B Q R G T) (htStar : tStar ∈ Icc 0 T)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Icc 0 T))
    (hP_symm : ∀ t ∈ Icc 0 T, (P t).IsSymm)
    (hP_eq : ∀ t ∈ Icc tStar T, P t = G + ∫ u in t..T,
      ((A u)ᵀ * P u + P u * A u + Q u - P u * B u * (R u)⁻¹ * (B u)ᵀ * P u)) :
    (∀ t ∈ Icc tStar T, (P t).PosSemidef) ∧
      ∀ t ∈ Icc tStar T, ‖P t‖ ≤ ‖riccatiLinearMajorant A Q G T t‖ := by
  obtain ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG_psd, hQ_psd,
    hR_symm, ⟨c, hc, hR_coerc⟩⟩ := hlq
  let S : ℝ → Matrix n n ℝ := fun s ↦ B s * (R s)⁻¹ * (B s)ᵀ
  obtain ⟨hS_meas, hS_psd, hS_symm, hS_norm⟩ := lq_gain_props hB hKB hR hR_symm hc hR_coerc
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  have hP_ae_bdd : ∀ᵐ u ∂volume.restrict (Icc 0 T), ‖P u‖ ≤ max CP 0 :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun u hu ↦ (hCP u hu).trans (le_max_left CP 0))
  have hPT : P T = G := by simpa using hP_eq T ⟨htStar.2, le_rfl⟩
  let M_J : ℝ → Matrix n n ℝ := fun u ↦ A u - S u * P u
  let H_J : ℝ → Matrix n n ℝ := fun u ↦ Q u + P u * S u * P u
  have hMJ_meas : AEStronglyMeasurable M_J (volume.restrict (Icc 0 T)) :=
    hA.sub
      (aestronglyMeasurable_matrix_mul hS_meas (hP_cont.aestronglyMeasurable measurableSet_Icc))
  have hMJ_bdd : ∀ᵐ u ∂volume.restrict (Icc 0 T),
      ‖M_J u‖ ≤ max KA 0 + (max KB 0 ^ 2 * c⁻¹) * max CP 0 := by
    filter_upwards [hKA, hS_norm, hP_ae_bdd] with u huA huS huP
    have h1 := huA.trans (le_max_left KA 0)
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)).trans ?_)
    gcongr
  have hPSP_int : IntervalIntegrable (fun u ↦ P u * S u * P u) volume 0 T :=
    intervalIntegrable_matrix_mul_continuousOn hT
      (intervalIntegrable_continuousOn_matrix_mul hT hP_cont
        (intervalIntegrable_of_bdd_Icc hS_meas hS_norm h0_mem hT_mem)) hP_cont
  have hQ_int : IntervalIntegrable Q volume 0 T :=
    intervalIntegrable_of_bdd_Icc hQ hKQ h0_mem hT_mem
  have hHJ_int : IntervalIntegrable H_J volume 0 T := hQ_int.add hPSP_int
  have hP_joseph_eq : ∀ t ∈ Icc tStar T,
      P t = P T + ∫ u in t..T, ((M_J u)ᵀ * P u + P u * M_J u + H_J u) := fun t ht ↦ by
    rw [hPT, hP_eq t ht, intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_of_le ht.2]
    congr 1
    have hsub : volume.restrict (Ioc t T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (htStar.1.trans ht.1) le_rfl)) le_rfl
    have hmem_tT : ∀ᵐ u ∂volume.restrict (Ioc t T), u ∈ Icc 0 T :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        ⟨htStar.1.trans (ht.1.trans hu.1.le), hu.2⟩
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hsub hS_symm, hmem_tT] with u huS hu0T
    have huP : (P u)ᵀ = P u := hP_symm u hu0T
    have huS' : (S u)ᵀ = S u := huS
    dsimp only [M_J, H_J]; rw [Matrix.transpose_sub, Matrix.transpose_mul, huP, huS']
    dsimp only [S]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hvoc_J := lyapunov_backward_voc htStar.1 htStar.2 le_rfl hMJ_meas hMJ_bdd hHJ_int
    (hP_cont.mono (Icc_subset_Icc_left htStar.1)) hP_joseph_eq
  have hP_psd : ∀ t ∈ Icc tStar T, (P t).PosSemidef := fun t ht ↦ by
    rw [hvoc_J t ht, hPT]
    refine (posSemidef_transpose_mul_mul hG_psd (fundamentalMatrix M_J T t)).add ?_
    have hΦJ_cont := (continuousOn_fundamentalMatrix_left hMJ_meas hMJ_bdd
      ⟨htStar.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left (htStar.1.trans ht.1))
    have hHJ_tT := hHJ_int.mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left (htStar.1.trans ht.1))
    refine posSemidef_intervalIntegral (htStar.1.trans ht.1) ht.2 le_rfl
      (intervalIntegrable_matrix_mul_continuousOn ht.2
        (intervalIntegrable_continuousOn_matrix_mul ht.2
          (continuous_transpose_matrix.comp_continuousOn hΦJ_cont) hHJ_tT) hΦJ_cont) ?_
    filter_upwards [hQ_psd, hS_psd, ae_restrict_mem measurableSet_Icc] with u huQ huS hu_mem
    have huP : (P u)ᵀ = P u := hP_symm u hu_mem
    have hPSP_psd : (P u * S u * P u).PosSemidef := by
      have h1 := posSemidef_transpose_mul_mul huS (P u); rwa [huP] at h1
    exact posSemidef_transpose_mul_mul (huQ.add hPSP_psd) (fundamentalMatrix M_J u t)
  have hP_lin_eq : ∀ t ∈ Icc tStar T,
      P t = P T + ∫ u in t..T, ((A u)ᵀ * P u + P u * A u + (Q u - P u * S u * P u)) :=
    fun t ht ↦ by
      rw [hPT, hP_eq t ht]; congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [S]; simp only [Matrix.mul_assoc]; abel
  have hvoc_A := lyapunov_backward_voc htStar.1 htStar.2 le_rfl hA hKA (hQ_int.sub hPSP_int)
    (hP_cont.mono (Icc_subset_Icc_left htStar.1)) hP_lin_eq
  refine ⟨hP_psd, fun t ht ↦ norm_le_of_posSemidef_of_posSemidef_sub (hP_psd t ht) ?_⟩
  have hΦA_cont := (continuousOn_fundamentalMatrix_left hA hKA ⟨htStar.1.trans ht.1, ht.2⟩).mono
    (Icc_subset_Icc_left (htStar.1.trans ht.1))
  have hQ_tT := hQ_int.mono_set
    (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left (htStar.1.trans ht.1))
  have hPSP_tT := hPSP_int.mono_set
    (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left (htStar.1.trans ht.1))
  have hint1 : IntervalIntegrable
      (fun u ↦ (fundamentalMatrix A u t)ᵀ * Q u * fundamentalMatrix A u t) volume t T :=
    intervalIntegrable_matrix_mul_continuousOn ht.2
      (intervalIntegrable_continuousOn_matrix_mul ht.2
        (continuous_transpose_matrix.comp_continuousOn hΦA_cont) hQ_tT) hΦA_cont
  have hint2 : IntervalIntegrable
      (fun u ↦ (fundamentalMatrix A u t)ᵀ * (P u * S u * P u) * fundamentalMatrix A u t)
      volume t T :=
    intervalIntegrable_matrix_mul_continuousOn ht.2
      (intervalIntegrable_continuousOn_matrix_mul ht.2
        (continuous_transpose_matrix.comp_continuousOn hΦA_cont) hPSP_tT) hΦA_cont
  have hdiff_eq : riccatiLinearMajorant A Q G T t - P t =
      ∫ u in t..T, (fundamentalMatrix A u t)ᵀ * (P u * S u * P u) * fundamentalMatrix A u t := by
    rw [hvoc_A t ht, hPT, riccatiLinearMajorant]
    have hsplit : ∫ u in t..T,
        (fundamentalMatrix A u t)ᵀ * (Q u - P u * S u * P u) * fundamentalMatrix A u t =
        (∫ u in t..T, (fundamentalMatrix A u t)ᵀ * Q u * fundamentalMatrix A u t) -
          ∫ u in t..T,
            (fundamentalMatrix A u t)ᵀ * (P u * S u * P u) * fundamentalMatrix A u t := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsplit]; abel
  rw [hdiff_eq]
  refine posSemidef_intervalIntegral (htStar.1.trans ht.1) ht.2 le_rfl hint2 ?_
  filter_upwards [hS_psd, ae_restrict_mem measurableSet_Icc] with u huS hu_mem
  have huP : (P u)ᵀ = P u := hP_symm u hu_mem
  have hPSP_psd : (P u * S u * P u).PosSemidef := by
    have h1 := posSemidef_transpose_mul_mul huS (P u); rwa [huP] at h1
  exact posSemidef_transpose_mul_mul hPSP_psd (fundamentalMatrix A u t)

private lemma exists_backwardRiccati_sol
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {T : ℝ} (hlq : IsCaratheodoryLQOn A B Q R G T) :
    ∃ P : ℝ → Matrix n n ℝ,
      Continuous P ∧ P T = G ∧ (∀ t : ℝ, (P t).IsSymm) ∧ (∀ t : ℝ, (P t).PosSemidef) ∧
      (∀ t : ℝ, P t = P (max 0 (min T t))) ∧
      ∀ t ∈ Icc 0 T, P t = G + ∫ s in t..T,
        ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) := by
  obtain ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG_psd, hQ_psd,
    hR_symm, ⟨c, hc, hR_coerc⟩⟩ := hlq
  let S : ℝ → Matrix n n ℝ := fun s ↦ B s * (R s)⁻¹ * (B s)ᵀ
  obtain ⟨hS_meas, _hS_psd, hS_symm, hS_norm⟩ := lq_gain_props hB hKB hR hR_symm hc hR_coerc
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (continuousOn_riccatiLinearMajorant hT hA hKA hQ hKQ).norm
  let M₀ : ℝ := ‖riccatiLinearMajorant A Q G T t_max‖
  have hM₀_nn : 0 ≤ M₀ := norm_nonneg _
  let R₀ : ℝ := M₀ + 1
  have hR₀_nn : 0 ≤ R₀ := by positivity
  let KS : ℝ := max KB 0 ^ 2 * c⁻¹
  let L : ℝ := 2 * max KA 0 + 4 * R₀ * KS + 1
  have hL_pos : 0 < L := by positivity
  let γ : ℝ := 2 * L
  have hγ_pos : 0 < γ := by positivity
  let F_tr : ℝ → Matrix n n ℝ → Matrix n n ℝ := fun s X ↦
    (A s)ᵀ * symmProj X + symmProj X * A s + Q s - radialTrunc R₀ X * S s * radialTrunc R₀ X
  have hF_lip : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ X Y : Matrix n n ℝ,
      ‖F_tr s X - F_tr s Y‖ ≤ L * ‖X - Y‖ := by
    filter_upwards [hKA, hS_norm] with s hsA hsS X Y
    have hA_le : ‖A s‖ ≤ max KA 0 := hsA.trans (le_max_left KA 0)
    have hAt_le : ‖(A s)ᵀ‖ ≤ max KA 0 := (norm_transpose_eq (A s)).le.trans hA_le
    have hsym_diff : ‖symmProj X - symmProj Y‖ ≤ ‖X - Y‖ := by
      rw [symmProj_sub]; exact norm_symmProj_le (X - Y)
    have hrad_diff := norm_radialTrunc_sub_le hR₀_nn X Y
    have hradX := norm_radialTrunc_le hR₀_nn X; have hradY := norm_radialTrunc_le hR₀_nn Y
    have hlin1 : ‖(A s)ᵀ * (symmProj X - symmProj Y)‖ ≤ max KA 0 * ‖X - Y‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hAt_le hsym_diff (norm_nonneg _) (le_max_right _ _))
    have hlin2 : ‖(symmProj X - symmProj Y) * A s‖ ≤ max KA 0 * ‖X - Y‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_comm _ _).le.trans (mul_le_mul hA_le hsym_diff (norm_nonneg _) (le_max_right _ _)))
    have hquad_eq : radialTrunc R₀ X * S s * radialTrunc R₀ X -
        radialTrunc R₀ Y * S s * radialTrunc R₀ Y =
        (radialTrunc R₀ X - radialTrunc R₀ Y) * S s * radialTrunc R₀ X +
          radialTrunc R₀ Y * S s * (radialTrunc R₀ X - radialTrunc R₀ Y) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hq1 : ‖(radialTrunc R₀ X - radialTrunc R₀ Y) * S s * radialTrunc R₀ X‖ ≤
        2 * R₀ * KS * ‖X - Y‖ :=
      (norm_mul₃_le _ _ _).trans (by calc _ ≤ (2 * ‖X - Y‖) * KS * R₀ := by gcongr
        _ = 2 * R₀ * KS * ‖X - Y‖ := by ring)
    have hq2 : ‖radialTrunc R₀ Y * S s * (radialTrunc R₀ X - radialTrunc R₀ Y)‖ ≤
        2 * R₀ * KS * ‖X - Y‖ :=
      (norm_mul₃_le _ _ _).trans (by calc _ ≤ R₀ * KS * (2 * ‖X - Y‖) := by gcongr
        _ = 2 * R₀ * KS * ‖X - Y‖ := by ring)
    have hdecomp : F_tr s X - F_tr s Y =
        (A s)ᵀ * (symmProj X - symmProj Y) + (symmProj X - symmProj Y) * A s -
          (radialTrunc R₀ X * S s * radialTrunc R₀ X -
            radialTrunc R₀ Y * S s * radialTrunc R₀ Y) := by
      dsimp only [F_tr]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have htri :=
      (norm_sub_le ((A s)ᵀ * (symmProj X - symmProj Y) + (symmProj X - symmProj Y) * A s)
        (radialTrunc R₀ X * S s * radialTrunc R₀ X -
          radialTrunc R₀ Y * S s * radialTrunc R₀ Y)).trans
      (add_le_add (norm_add_le _ _) (hquad_eq ▸ norm_add_le _ _))
    rw [hdecomp]; dsimp only [L]; nlinarith [norm_nonneg (X - Y)]
  let clamp : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ s : Icc (0 : ℝ) T, clamp s.1 = s := fun ⟨s, hs⟩ ↦ by
    ext; dsimp only [clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
  let unweight : C(Icc (0 : ℝ) T, Matrix n n ℝ) → ℝ → Matrix n n ℝ :=
    fun Qm s ↦ Real.exp (γ * (T - s)) • Qm (clamp s)
  have hunweight_cont : ∀ Qm : C(Icc (0 : ℝ) T, Matrix n n ℝ), Continuous (unweight Qm) :=
    fun Qm ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (γ * (T - s))).smul
      (Qm.continuous.comp hclamp_cont)
  have hF_int : ∀ {Z : ℝ → Matrix n n ℝ}, ContinuousOn Z (Icc 0 T) →
      IntervalIntegrable (fun s ↦ F_tr s (Z s)) volume 0 T := fun {Z} hZ ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have hsym_cont : ContinuousOn (fun s ↦ symmProj (Z s)) (Icc 0 T) :=
      continuousOn_matrix_of_entries fun i j ↦
        (continuousOn_const.mul
          (((entryCLM i j).continuous.comp_continuousOn hZ).add
            ((entryCLM j i).continuous.comp_continuousOn hZ))).congr fun _ _ ↦ rfl
    have hrad_cont := (continuous_radialTrunc hR₀_nn).comp_continuousOn hZ
    have hA_int := intervalIntegrable_of_bdd_Icc hA hKA h0_mem hT_mem
    have hAt_int := clm_intervalIntegrable transposeLinearIsometry.toContinuousLinearMap hA_int
    have hQ_int := intervalIntegrable_of_bdd_Icc hQ hKQ h0_mem hT_mem
    have hS_int := intervalIntegrable_of_bdd_Icc hS_meas hS_norm h0_mem hT_mem
    exact (((intervalIntegrable_matrix_mul_continuousOn hT hAt_int hsym_cont).add
      (intervalIntegrable_continuousOn_matrix_mul hT hsym_cont hA_int)).add hQ_int).sub
      (intervalIntegrable_matrix_mul_continuousOn hT
        (intervalIntegrable_continuousOn_matrix_mul hT hrad_cont hS_int) hrad_cont)
  let picardOp : C(Icc (0 : ℝ) T, Matrix n n ℝ) → C(Icc (0 : ℝ) T, Matrix n n ℝ) := fun Qm ↦
    { toFun := fun t ↦ Real.exp (-γ * (T - t.1)) • (G + ∫ s in t.1..T, F_tr s (unweight Qm s))
      continuous_toFun := by
        have hexp : Continuous fun t : Icc (0 : ℝ) T ↦ Real.exp (-γ * (T - t.1)) :=
          (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-γ * (T - s))).comp
            continuous_subtype_val
        have hprim : ContinuousOn (fun s : ℝ ↦ ∫ u in s..T, F_tr u (unweight Qm u))
            (Icc 0 T) := by
          have hc := intervalIntegral.continuousOn_primitive_interval'
            (hF_int (hunweight_cont Qm).continuousOn) (by rw [uIcc_of_le hT]; exact ⟨hT, le_rfl⟩)
          rw [uIcc_of_le hT] at hc
          exact hc.neg.congr fun s _ ↦ intervalIntegral.integral_symm T s
        exact hexp.smul (continuous_const.add
          (hprim.comp_continuous continuous_subtype_val fun t ↦ t.2)) }
  have hcontract : ContractingWith (1 / 2 : NNReal) picardOp := by
    refine ⟨by norm_num, fun Q₁ Q₂ ↦ ?_⟩
    rw [edist_dist, edist_dist]; refine ENNReal.ofReal_le_of_le_toReal ?_
    have htoReal : (↑(1 / 2 : NNReal) * ENNReal.ofReal (dist Q₁ Q₂)).toReal =
        (1 / 2 : ℝ) * dist Q₁ Q₂ := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg]; norm_num
    rw [htoReal]; refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
    rw [dist_eq_norm]
    have hdiff_apply : picardOp Q₁ t - picardOp Q₂ t =
        Real.exp (-γ * (T - t.1)) •
          ∫ s in t.1..T, (F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s)) := by
      dsimp only [picardOp, ContinuousMap.coe_mk]
      have h1 := (hF_int (hunweight_cont Q₁).continuousOn).mono_set
        (by rw [uIcc_of_le t.2.2, uIcc_of_le hT]; exact Icc_subset_Icc_left t.2.1)
      have h2 := (hF_int (hunweight_cont Q₂).continuousOn).mono_set
        (by rw [uIcc_of_le t.2.2, uIcc_of_le hT]; exact Icc_subset_Icc_left t.2.1)
      rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2]
    rw [hdiff_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hsub_meas : volume.restrict (Ioc t.1 T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc t.2.1 le_rfl)) le_rfl
    have hae_lip : ∀ᵐ s ∂volume.restrict (Ioc t.1 T),
        ‖F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s)‖ ≤
          L * dist Q₁ Q₂ * Real.exp (γ * (T - s)) := by
      filter_upwards [ae_mono hsub_meas hF_lip] with s hs
      have h2 : ‖unweight Q₁ s - unweight Q₂ s‖ ≤ Real.exp (γ * (T - s)) * dist Q₁ Q₂ := by
        dsimp only [unweight]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp s)
      calc ‖F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s)‖
          ≤ L * (Real.exp (γ * (T - s)) * dist Q₁ Q₂) :=
            (hs _ _).trans (mul_le_mul_of_nonneg_left h2 hL_pos.le)
        _ = L * dist Q₁ Q₂ * Real.exp (γ * (T - s)) := by ring
    have hexp_cont : Continuous fun s : ℝ ↦ L * dist Q₁ Q₂ * Real.exp (γ * (T - s)) := by fun_prop
    have hint_bound : ‖∫ s in t.1..T, (F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s))‖ ≤
        L * dist Q₁ Q₂ * ((Real.exp (γ * (T - t.1)) - 1) / γ) := by
      have h1 : ‖∫ s in t.1..T, (F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s))‖ ≤
          ∫ s in t.1..T, L * dist Q₁ Q₂ * Real.exp (γ * (T - s)) := by
        rw [intervalIntegral.integral_of_le t.2.2, intervalIntegral.integral_of_le t.2.2]
        exact norm_integral_le_of_norm_le ((hexp_cont.intervalIntegrable t.1 T).1) hae_lip
      rwa [intervalIntegral.integral_const_mul, integral_exp_backward hγ_pos t.2.2] at h1
    calc Real.exp (-γ * (T - t.1)) *
            ‖∫ s in t.1..T, (F_tr s (unweight Q₁ s) - F_tr s (unweight Q₂ s))‖
        ≤ Real.exp (-γ * (T - t.1)) * (L * dist Q₁ Q₂ * (Real.exp (γ * (T - t.1)) / γ)) := by
          refine (mul_le_mul_of_nonneg_left hint_bound (Real.exp_nonneg _)).trans ?_
          gcongr; linarith [dist_nonneg (x := Q₁) (y := Q₂)]
      _ = (L / γ) * dist Q₁ Q₂ * (Real.exp (-γ * (T - t.1)) * Real.exp (γ * (T - t.1))) := by ring
      _ = (1 / 2 : ℝ) * dist Q₁ Q₂ := by
          rw [← Real.exp_add]
          have hz : -γ * (T - t.1) + γ * (T - t.1) = 0 := by ring
          have hdiv : L / γ = 1 / 2 := by dsimp only [γ]; field_simp [hL_pos.ne']
          rw [hz, Real.exp_zero, mul_one, hdiv]
  let _ : Nonempty C(Icc (0 : ℝ) T, Matrix n n ℝ) := ⟨ContinuousMap.const _ 0⟩
  let Q_star := ContractingWith.fixedPoint picardOp hcontract
  have hQ_fix : picardOp Q_star = Q_star := ContractingWith.fixedPoint_isFixedPt hcontract
  let P_raw : ℝ → Matrix n n ℝ := unweight Q_star
  let P : ℝ → Matrix n n ℝ := fun t ↦ P_raw (clamp t).1
  have hP_cont : Continuous P :=
    (hunweight_cont Q_star).comp (continuous_subtype_val.comp hclamp_cont)
  have hP_eq_raw : ∀ t ∈ Icc 0 T, P t = P_raw t := fun t ht ↦ by
    dsimp only [P]; rw [hclamp_eq ⟨t, ht⟩]
  have hP_trunc_eq : ∀ t ∈ Icc 0 T, P t = G + ∫ s in t..T, F_tr s (P s) := fun t ht ↦ by
    have h1 := congrArg (fun f : C(Icc (0 : ℝ) T, Matrix n n ℝ) ↦ f ⟨t, ht⟩) hQ_fix.symm
    dsimp only [picardOp, ContinuousMap.coe_mk] at h1
    have h2 : P t = Real.exp (γ * (T - t)) • Q_star ⟨t, ht⟩ := by
      rw [hP_eq_raw t ht]; dsimp only [P_raw, unweight]; rw [hclamp_eq ⟨t, ht⟩]
    rw [h2, h1, smul_smul, ← Real.exp_add]
    have hz : γ * (T - t) + -γ * (T - t) = 0 := by ring
    rw [hz, Real.exp_zero, one_smul]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs; rw [hP_eq_raw s ⟨ht.1.trans hs.1, hs.2⟩]
  have hP_symm_Icc : ∀ t ∈ Icc 0 T, (P t).IsSymm := fun t ht ↦ by
    have hGt : Gᵀ = G := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hG_psd.isHermitian
    have hsub : volume.restrict (Ioc t T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)) le_rfl
    change (P t)ᵀ = P t
    rw [hP_trunc_eq t ht, Matrix.transpose_add, hGt, intervalIntegral_transpose,
      intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [ae_mono hsub hQ_psd, ae_mono hsub hS_symm] with s hsQ hsS
    have hQs : (Q s)ᵀ = Q s := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hsQ.isHermitian
    have hSs : (S s)ᵀ = S s := hsS
    have hsp : (symmProj (P s))ᵀ = symmProj (P s) := isSymm_symmProj (P s)
    have hrt : (radialTrunc R₀ (P s))ᵀ = radialTrunc R₀ (P s) := isSymm_radialTrunc R₀ (P s)
    dsimp only [F_tr]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQs, hSs, hsp, hrt, Matrix.mul_assoc]; abel
  let E : Set ℝ := Icc 0 T ∩ {t : ℝ | M₀ + 1 / 2 ≤ ‖P t‖}
  have hE_empty : E = ∅ := by
    by_contra hne
    have hE_compact : IsCompact E := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_le continuous_const hP_cont.norm)) inter_subset_left
    let tStar : ℝ := sSup E
    have htStar_mem : tStar ∈ E := hE_compact.sSup_mem (Set.nonempty_iff_ne_empty.mpr hne)
    have hP_untrunc : ∀ t ∈ Icc tStar T, P t = G + ∫ s in t..T,
        ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) := fun t ht ↦ by
      rw [hP_trunc_eq t ⟨htStar_mem.1.1.trans ht.1, ht.2⟩]; congr 1
      rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 T := ⟨htStar_mem.1.1.trans (ht.1.trans hs.1.le), hs.2⟩
      have hs_not_E : s ∉ E :=
        fun hsE ↦ not_lt.mpr (le_csSup hE_compact.bddAbove hsE) (ht.1.trans_lt hs.1)
      have hs_lt : ‖P s‖ < M₀ + 1 / 2 := by
        by_contra hge; push Not at hge; exact hs_not_E ⟨hs_Icc, hge⟩
      have hs_symm := hP_symm_Icc s hs_Icc
      dsimp only [F_tr, S]
      rw [symmProj_of_isSymm hs_symm,
        radialTrunc_of_isSymm_of_le hs_symm (by dsimp only [R₀]; linarith)]
      simp only [Matrix.mul_assoc]
    have hap := (apriori_riccati_bound
      ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG_psd, hQ_psd,
        hR_symm, ⟨c, hc, hR_coerc⟩⟩
      htStar_mem.1 hP_cont.continuousOn hP_symm_Icc hP_untrunc).2 tStar ⟨le_rfl, htStar_mem.1.2⟩
    have hle_M₀ : ‖riccatiLinearMajorant A Q G T tStar‖ ≤ M₀ := hmax htStar_mem.1
    have hge_half : M₀ + 1 / 2 ≤ ‖P tStar‖ := htStar_mem.2
    linarith
  have hP_untrunc_all : ∀ t ∈ Icc 0 T, P t = G + ∫ s in t..T,
      ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) := fun t ht ↦ by
    rw [hP_trunc_eq t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs
    have hs_Icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    have hs_lt : ‖P s‖ < M₀ + 1 / 2 := by
      by_contra hge; push Not at hge
      have hmem : s ∈ E := ⟨hs_Icc, hge⟩; rw [hE_empty] at hmem; exact hmem
    have hs_symm := hP_symm_Icc s hs_Icc
    dsimp only [F_tr, S]
    rw [symmProj_of_isSymm hs_symm,
      radialTrunc_of_isSymm_of_le hs_symm (by dsimp only [R₀]; linarith)]
    simp only [Matrix.mul_assoc]
  have hP_psd_Icc := (apriori_riccati_bound
    ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG_psd, hQ_psd,
      hR_symm, ⟨c, hc, hR_coerc⟩⟩
    ⟨le_rfl, hT⟩ hP_cont.continuousOn hP_symm_Icc hP_untrunc_all).1
  have hclamp_id : ∀ t : ℝ, P t = P (clamp t).1 := fun t ↦ by
    dsimp only [P]; rw [hclamp_eq (clamp t)]
  exact ⟨P, hP_cont, by simpa using hP_trunc_eq T ⟨hT, le_rfl⟩,
    fun t ↦ hclamp_id t ▸ hP_symm_Icc (clamp t).1 (clamp t).2,
    fun t ↦ hclamp_id t ▸ hP_psd_Icc (clamp t).1 (clamp t).2,
    hclamp_id, hP_untrunc_all⟩

end PrivateBackwardRiccati

end Matrix

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator

section BackwardRiccati

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Carathéodory backward linear-quadratic matrix Riccati solution** $P(t)$ on $[0, T]$ solving
$$P(t) = G + \int_t^T \bigl(A(s)^T P(s) + P(s) A(s) + Q(s) -
P(s) B(s) R(s)^{-1} B(s)^T P(s)\bigr)\,ds$$
whenever $(A, B, Q, R, G, T)$ satisfies standard Carathéodory linear-quadratic hypotheses on
$[0, T]$, clamped continuously outside $[0, T]$ and defaulting to $G$ otherwise. -/
noncomputable def backwardRiccati
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ) (T t : ℝ) : Matrix n n ℝ := by
  classical
  exact if h : IsCaratheodoryLQOn A B Q R G T then
    (exists_backwardRiccati_sol h).choose t
  else G

/-- At the terminal horizon $t = T$, `backwardRiccati` equals the terminal cost matrix `G`. -/
@[simp, grind =]
theorem backwardRiccati_terminal
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ) :
    backwardRiccati A B Q R G T T = G := by
  classical
  by_cases h : IsCaratheodoryLQOn A B Q R G T
  · rw [backwardRiccati, dite_eq_left h]
    exact (exists_backwardRiccati_sol h).choose_spec.2.1
  · rw [backwardRiccati, dite_eq_right h]

/-- Global continuity of `t ↦ backwardRiccati A B Q R G T t`. -/
theorem continuous_backwardRiccati
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ) :
    Continuous (backwardRiccati A B Q R G T) := by
  classical
  by_cases h : IsCaratheodoryLQOn A B Q R G T
  · have hfun : backwardRiccati A B Q R G T = (exists_backwardRiccati_sol h).choose :=
      funext fun t ↦ by rw [backwardRiccati, dite_eq_left h]
    rw [hfun]; exact (exists_backwardRiccati_sol h).choose_spec.1
  · have hfun : backwardRiccati A B Q R G T = fun _ ↦ G :=
      funext fun t ↦ by rw [backwardRiccati, dite_eq_right h]
    rw [hfun]; exact continuous_const

/-- Continuity of `backwardRiccati` on `[0, T]`. -/
theorem continuousOn_backwardRiccati
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) (G : Matrix n n ℝ) (T : ℝ) :
    ContinuousOn (backwardRiccati A B Q R G T) (Icc 0 T) :=
  (continuous_backwardRiccati A B Q R G T).continuousOn

/-- Symmetry of `backwardRiccati` when `G` is symmetric. -/
theorem isSymm_backwardRiccati
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ) {G : Matrix n n ℝ} (hG : G.IsSymm) (T t : ℝ) :
    (backwardRiccati A B Q R G T t).IsSymm := by
  classical
  by_cases h : IsCaratheodoryLQOn A B Q R G T
  · rw [backwardRiccati, dite_eq_left h]
    exact (exists_backwardRiccati_sol h).choose_spec.2.2.1 t
  · rw [backwardRiccati, dite_eq_right h]; exact hG

/-- Positive semidefiniteness of `backwardRiccati` when `G` is positive semidefinite. -/
theorem posSemidef_backwardRiccati
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (T t : ℝ) :
    (backwardRiccati A B Q R G T t).PosSemidef := by
  classical
  by_cases h : IsCaratheodoryLQOn A B Q R G T
  · rw [backwardRiccati, dite_eq_left h]
    exact (exists_backwardRiccati_sol h).choose_spec.2.2.2.1 t
  · rw [backwardRiccati, dite_eq_right h]; exact hG

/-- **Integral equation on `[0, T]`** for `backwardRiccati` under Carathéodory LQ hypotheses. -/
theorem backwardRiccati_eq_integral
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖A s‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖B s‖ ≤ KB)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Icc 0 T)))
    {KQ : ℝ} (hKQ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖Q s‖ ≤ KQ)
    (hR : AEStronglyMeasurable R (volume.restrict (Icc 0 T))) (hG : G.PosSemidef)
    (hQ_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T), (Q s).PosSemidef)
    (hR_symm : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s - c • 1).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let P := backwardRiccati A B Q R G T
    P t = G + ∫ s in t..T,
      ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) := by
  classical
  have hlq : IsCaratheodoryLQOn A B Q R G T :=
    ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG, hQ_psd, hR_symm, ⟨c, hc, hR_coerc⟩⟩
  have hfun : backwardRiccati A B Q R G T = (exists_backwardRiccati_sol hlq).choose :=
    funext fun u ↦ by rw [backwardRiccati, dite_eq_left hlq]
  dsimp only; rw [hfun]; exact (exists_backwardRiccati_sol hlq).choose_spec.2.2.2.2.2 t ht

/-- **Global uniqueness on `[0, T]`** for the Carathéodory backward matrix Riccati equation. -/
theorem eq_backwardRiccati_of_eq_integral
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖A s‖ ≤ KA)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖B s‖ ≤ KB)
    (hQ : AEStronglyMeasurable Q (volume.restrict (Icc 0 T)))
    {KQ : ℝ} (hKQ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖Q s‖ ≤ KQ)
    (hR : AEStronglyMeasurable R (volume.restrict (Icc 0 T))) (hG : G.PosSemidef)
    (hQ_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T), (Q s).PosSemidef)
    (hR_symm : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R s - c • 1).PosSemidef)
    {P : ℝ → Matrix n n ℝ} (hP_cont : ContinuousOn P (Icc 0 T))
    (hP_eq : ∀ t ∈ Icc 0 T, P t = G + ∫ s in t..T,
      ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s)) :
    ∀ t ∈ Icc 0 T, P t = backwardRiccati A B Q R G T t := by
  let P₀ := backwardRiccati A B Q R G T
  have hP₀_cont : ContinuousOn P₀ (Icc 0 T) := continuousOn_backwardRiccati A B Q R G T
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  obtain ⟨CP₀, hCP₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hP₀_cont
  let S : ℝ → Matrix n n ℝ := fun s ↦ B s * (R s)⁻¹ * (B s)ᵀ
  obtain ⟨hS_meas, _, _, hS_norm⟩ := lq_gain_props hB hKB hR hR_symm hc hR_coerc
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hA_int := intervalIntegrable_of_bdd_Icc hA hKA h0_mem hT_mem
  have hAt_int := clm_intervalIntegrable transposeLinearIsometry.toContinuousLinearMap hA_int
  have hQ_int := intervalIntegrable_of_bdd_Icc hQ hKQ h0_mem hT_mem
  have hS_int := intervalIntegrable_of_bdd_Icc hS_meas hS_norm h0_mem hT_mem
  have hrhs_int : ∀ {Z : ℝ → Matrix n n ℝ}, ContinuousOn Z (Icc 0 T) →
      IntervalIntegrable
        (fun s ↦ (A s)ᵀ * Z s + Z s * A s + Q s - Z s * B s * (R s)⁻¹ * (B s)ᵀ * Z s)
        volume 0 T := fun {Z} hZ ↦ by
    refine (((intervalIntegrable_matrix_mul_continuousOn hT hAt_int hZ).add
      (intervalIntegrable_continuousOn_matrix_mul hT hZ hA_int)).add hQ_int).sub ?_
    have hZSZ := intervalIntegrable_matrix_mul_continuousOn hT
      (intervalIntegrable_continuousOn_matrix_mul hT hZ hS_int) hZ
    exact hZSZ.congr fun s _ ↦ by
      change Z s * S s * Z s = Z s * B s * (R s)⁻¹ * (B s)ᵀ * Z s
      dsimp only [S]; simp only [Matrix.mul_assoc]
  let δ : ℝ → Matrix n n ℝ := fun t ↦ P t - P₀ t
  have hδ_cont : ContinuousOn δ (Icc 0 T) := hP_cont.sub hP₀_cont
  let KS : ℝ := max KB 0 ^ 2 * c⁻¹
  let L : ℝ := 2 * max KA 0 + (max CP 0 + max CP₀ 0) * KS
  have hδ_le : ∀ t ∈ Icc 0 T, ‖δ t‖ ≤ ∫ s in t..T, L * ‖δ s‖ := fun t ht ↦ by
    have h1 := (hrhs_int hP_cont).mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)
    have h2 := (hrhs_int hP₀_cont).mono_set
      (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)
    have hP₀_t : P₀ t = G + ∫ s in t..T,
        ((A s)ᵀ * P₀ s + P₀ s * A s + Q s - P₀ s * B s * (R s)⁻¹ * (B s)ᵀ * P₀ s) :=
      backwardRiccati_eq_integral hT hA hKA hB hKB hQ hKQ hR hG hQ_psd hR_symm hc hR_coerc ht
    have hdiff : δ t = ∫ s in t..T,
        (((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) -
          ((A s)ᵀ * P₀ s + P₀ s * A s + Q s - P₀ s * B s * (R s)⁻¹ * (B s)ᵀ * P₀ s)) := by
      dsimp only [δ]
      rw [hP_eq t ht, hP₀_t, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1 h2]
    rw [hdiff, intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    have hsub_meas : volume.restrict (Ioc t T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl)) le_rfl
    have hae_mem : ∀ᵐ s ∂volume.restrict (Ioc t T), s ∈ Icc 0 T :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩
    refine norm_integral_le_of_norm_le
      ((((continuousOn_const.mul hδ_cont.norm).mono
        (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2).1) ?_
    filter_upwards [ae_mono hsub_meas hKA, ae_mono hsub_meas hS_norm, hae_mem] with s hsA hsS hs_mem
    have halg : ((A s)ᵀ * P s + P s * A s + Q s - P s * B s * (R s)⁻¹ * (B s)ᵀ * P s) -
        ((A s)ᵀ * P₀ s + P₀ s * A s + Q s - P₀ s * B s * (R s)⁻¹ * (B s)ᵀ * P₀ s) =
        (A s)ᵀ * δ s + δ s * A s - (δ s * S s * P s + P₀ s * S s * δ s) := by
      dsimp only [δ, S]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [halg]
    have hA_le : ‖A s‖ ≤ max KA 0 := hsA.trans (le_max_left KA 0)
    have hAt_le : ‖(A s)ᵀ‖ ≤ max KA 0 := (norm_transpose_eq (A s)).le.trans hA_le
    have hPs_le : ‖P s‖ ≤ max CP 0 := (hCP s hs_mem).trans (le_max_left CP 0)
    have hP₀s_le : ‖P₀ s‖ ≤ max CP₀ 0 := (hCP₀ s hs_mem).trans (le_max_left CP₀ 0)
    have hb1 : ‖(A s)ᵀ * δ s‖ ≤ max KA 0 * ‖δ s‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hAt_le (norm_nonneg _))
    have hb2 : ‖δ s * A s‖ ≤ max KA 0 * ‖δ s‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)))
    have hb3 : ‖δ s * S s * P s‖ ≤ max CP 0 * KS * ‖δ s‖ :=
      (norm_mul₃_le _ _ _).trans (by calc _ ≤ ‖δ s‖ * KS * max CP 0 := by gcongr
        _ = max CP 0 * KS * ‖δ s‖ := by ring)
    have hb4 : ‖P₀ s * S s * δ s‖ ≤ max CP₀ 0 * KS * ‖δ s‖ :=
      (norm_mul₃_le _ _ _).trans (by calc _ ≤ max CP₀ 0 * KS * ‖δ s‖ := by gcongr)
    have htri := (norm_sub_le ((A s)ᵀ * δ s + δ s * A s)
      (δ s * S s * P s + P₀ s * S s * δ s)).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    dsimp only [L]; linarith
  exact fun t ht ↦ sub_eq_zero.mp
    (eq_zero_of_norm_le_backward_integral hT (by positivity) hδ_cont hδ_le t ht)

/-- **Almost-everywhere congruence on `[0, T]`** for `backwardRiccati`. -/
theorem backwardRiccati_congr_Icc
    {A₁ A₂ Q₁ Q₂ : ℝ → Matrix n n ℝ} {B₁ B₂ : ℝ → Matrix n m ℝ} {R₁ R₂ : ℝ → Matrix m m ℝ}
    {G : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA₁ : AEStronglyMeasurable A₁ (volume.restrict (Icc 0 T)))
    {KA : ℝ} (hKA₁ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖A₁ s‖ ≤ KA)
    (hB₁ : AEStronglyMeasurable B₁ (volume.restrict (Icc 0 T)))
    {KB : ℝ} (hKB₁ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖B₁ s‖ ≤ KB)
    (hQ₁ : AEStronglyMeasurable Q₁ (volume.restrict (Icc 0 T)))
    {KQ : ℝ} (hKQ₁ : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖Q₁ s‖ ≤ KQ)
    (hR₁ : AEStronglyMeasurable R₁ (volume.restrict (Icc 0 T))) (hG : G.PosSemidef)
    (hQ₁_psd : ∀ᵐ s ∂volume.restrict (Icc 0 T), (Q₁ s).PosSemidef)
    (hR₁_symm : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R₁ s).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR₁_coerc : ∀ᵐ s ∂volume.restrict (Icc 0 T), (R₁ s - c • 1).PosSemidef)
    (hA_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), A₁ s = A₂ s)
    (hB_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), B₁ s = B₂ s)
    (hQ_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), Q₁ s = Q₂ s)
    (hR_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T), R₁ s = R₂ s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    backwardRiccati A₁ B₁ Q₁ R₁ G T t = backwardRiccati A₂ B₂ Q₂ R₂ G T t := by
  refine eq_backwardRiccati_of_eq_integral hT (hA₁.congr hA_eq)
    (by filter_upwards [hKA₁, hA_eq] with s hs he; rwa [← he]) (hB₁.congr hB_eq)
    (by filter_upwards [hKB₁, hB_eq] with s hs he; rwa [← he]) (hQ₁.congr hQ_eq)
    (by filter_upwards [hKQ₁, hQ_eq] with s hs he; rwa [← he]) (hR₁.congr hR_eq) hG
    (by filter_upwards [hQ₁_psd, hQ_eq] with s hs he; rwa [← he])
    (by filter_upwards [hR₁_symm, hR_eq] with s hs he; rwa [← he]) hc
    (by filter_upwards [hR₁_coerc, hR_eq] with s hs he; rwa [← he])
    (continuousOn_backwardRiccati A₁ B₁ Q₁ R₁ G T) (fun u hu ↦ ?_) t ht
  rw [backwardRiccati_eq_integral hT hA₁ hKA₁ hB₁ hKB₁ hQ₁ hKQ₁ hR₁ hG hQ₁_psd hR₁_symm hc
    hR₁_coerc hu, intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
  congr 1
  have hsub : volume.restrict (Ioc u T) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 le_rfl)) le_rfl
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hsub hA_eq, ae_mono hsub hB_eq, ae_mono hsub hQ_eq,
    ae_mono hsub hR_eq] with s hAs hBs hQs hRs
  rw [hAs, hBs, hQs, hRs]

/-- With zero running state cost `Q = 0` and zero terminal cost `G = 0`, `backwardRiccati` is
identically zero. -/
@[simp, grind =]
theorem backwardRiccati_zero
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ) (T t : ℝ) :
    backwardRiccati A B 0 R 0 T t = 0 := by
  classical
  by_cases h : IsCaratheodoryLQOn A B 0 R 0 T
  · have hclamp := (exists_backwardRiccati_sol h).choose_spec.2.2.2.2.1 t
    have hlq : IsCaratheodoryLQOn A B 0 R 0 T := h
    obtain ⟨hT, ⟨hA, KA, hKA⟩, ⟨hB, KB, hKB⟩, ⟨hQ, KQ, hKQ⟩, hR, hG, hQ_psd,
      hR_symm, ⟨c, hc, hR_coerc⟩⟩ := h
    let clamp_t : ℝ := max 0 (min T t)
    have hmem : clamp_t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have h0_eq := eq_backwardRiccati_of_eq_integral hT hA hKA hB hKB hQ hKQ hR hG hQ_psd
      hR_symm hc hR_coerc (P := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ by simp) clamp_t hmem
    change _ = backwardRiccati A B 0 R 0 T clamp_t at h0_eq
    rw [backwardRiccati, dite_eq_left hlq] at h0_eq
    rw [backwardRiccati, dite_eq_left hlq]
    exact hclamp.trans h0_eq.symm
  · rw [backwardRiccati, dite_eq_right h]

end BackwardRiccati

end Matrix

end
