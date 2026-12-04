module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.RealMaxwellBridge
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Cutoff Localization, Domain Transfer, and Rigid Chart Transport

This module provides the localization and rigid-motion transport layer for real weak curl and
homogeneous normal trace fields on 3D domains:

* 3D cross product `crossReal`, matrix curl operator `matrixCurlVec`, and the polynomial identity
  `matrixCurlVec (Qᵀ * M * Q) = Q.adjugate *ᵥ matrixCurlVec M`.
* Smooth cutoff localization `localize_real_curl_zeroNormalTrace` for `χ • u`.
* Compact-support domain transfer `transfer_real_curl_zeroNormalTrace_of_tsupport` across open
  domains agreeing on an open neighborhood of the support.
* Isometric affine transport `rigid_transport_real_curl_zeroNormalTrace` across any
  `BoundaryGraphChart 3`, handling both orientation-preserving and orientation-reversing
  isometries via the sign factor `chartRotDet C`.
-/

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix

section CrossAndMatrixCurl

/-- Real 3D cross product $a \times b$ on `Euclid3`. -/
@[expose] public def crossReal (a b : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] public lemma crossReal_apply_zero (a b : Euclid3) :
    crossReal a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp] public lemma crossReal_apply_one (a b : Euclid3) :
    crossReal a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp] public lemma crossReal_apply_two (a b : Euclid3) :
    crossReal a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

@[simp] public lemma crossReal_zero_left (b : Euclid3) : crossReal 0 b = 0 := by
  ext i; fin_cases i <;> simp [crossReal]

@[simp] public lemma crossReal_zero_right (a : Euclid3) : crossReal a 0 = 0 := by
  ext i; fin_cases i <;> simp [crossReal]

public lemma norm_crossReal_le (a b : Euclid3) : ‖crossReal a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossReal_apply_zero, crossReal_apply_one, crossReal_apply_two,
    Real.norm_eq_abs, sq_abs]
  have hlag : 0 ≤ (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := sq_nonneg _
  linarith

public lemma inner_crossReal_right (a b c : Euclid3) :
    ⟪a, crossReal b c⟫_ℝ = -⟪crossReal b a, c⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    crossReal_apply_zero, crossReal_apply_one, crossReal_apply_two]
  ring

public lemma continuous_crossReal : Continuous fun p : Euclid3 × Euclid3 ↦ crossReal p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hc (k : Fin 3) : Continuous fun p : Euclid3 × Euclid3 ↦ p.1 k :=
    (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_fst
  have hd (k : Fin 3) : Continuous fun p : Euclid3 × Euclid3 ↦ p.2 k :=
    (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).continuous.comp continuous_snd
  fin_cases i
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

/-- Matrix curl vector $(M_{21} - M_{12},\; M_{02} - M_{20},\; M_{10} - M_{01})$ of a $3 \times 3$
matrix $M$ (matching `classicalCurlReal` when $M_{ij} = \partial_j \Phi_i$). -/
@[expose] public def matrixCurlVec (M : Matrix (Fin 3) (Fin 3) ℝ) : Euclid3 :=
  WithLp.toLp 2 ![M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1]

@[simp] public lemma matrixCurlVec_apply_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCurlVec M 0 = M 2 1 - M 1 2 := rfl

@[simp] public lemma matrixCurlVec_apply_one (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCurlVec M 1 = M 0 2 - M 2 0 := rfl

@[simp] public lemma matrixCurlVec_apply_two (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCurlVec M 2 = M 1 0 - M 0 1 := rfl

/-- Universal $3 \times 3$ covariant Piola curl identity:
$\mathrm{curlVec}(Q^\top M Q) = (\mathrm{adj}\,Q)\,\mathrm{curlVec}(M)$. -/
public lemma matrixCurlVec_transpose_mul_mul (Q M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixCurlVec (Qᵀ * M * Q) =
      WithLp.toLp 2 (Q.adjugate *ᵥ WithLp.ofLp (matrixCurlVec M)) := by
  ext i
  match i with
  | 0 =>
    simp only [matrixCurlVec_apply_zero, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Fin.isValue,
      matrixCurlVec_apply_one, matrixCurlVec_apply_two]
    ring
  | 1 =>
    simp only [matrixCurlVec_apply_one, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three, Fin.isValue,
      matrixCurlVec_apply_zero, matrixCurlVec_apply_two]
    ring
  | 2 =>
    simp only [matrixCurlVec_apply_two, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.vecHead, Fin.sum_univ_three, Fin.isValue,
      matrixCurlVec_apply_zero, matrixCurlVec_apply_one]
    ring

public lemma classicalCurlReal_eq_matrixCurlVec (Φ : Euclid3 → Euclid3) (x : Euclid3) :
    classicalCurlReal Φ x =
      matrixCurlVec (Matrix.of fun i j ↦ partialDerivReal j (fun y ↦ Φ y i) x) := by
  ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

public lemma partialDerivReal_mul {f g : Euclid3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (j : Fin 3) (x : Euclid3) :
    partialDerivReal j (fun y ↦ f y * g y) x =
      f x * partialDerivReal j g x + g x * partialDerivReal j f x := by
  rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply]
  have h1 := (hf.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hg.differentiable one_ne_zero x).hasFDerivAt
  have hmul := h1.mul h2
  change (fderiv ℝ (f * g) x) (EuclideanSpace.single j 1) = _
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

public lemma classicalGradReal_mul {χ φ : Euclid3 → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hφ : ContDiff ℝ 1 φ) (x : Euclid3) :
    classicalGradReal (fun y ↦ χ y * φ y) x =
      χ x • classicalGradReal φ x + φ x • classicalGradReal χ x := by
  ext j
  simp only [classicalGradReal_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact partialDerivReal_mul hχ hφ j x

public lemma classicalCurlReal_smul {χ : Euclid3 → ℝ} {Φ : Euclid3 → Euclid3}
    (hχ : ContDiff ℝ 1 χ) (hΦ : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j)) (x : Euclid3) :
    classicalCurlReal (fun y ↦ χ y • Φ y) x =
      χ x • classicalCurlReal Φ x + crossReal (classicalGradReal χ x) (Φ x) := by
  ext i
  have hmul (j k : Fin 3) :
      partialDerivReal j (fun y ↦ χ y * Φ y k) x =
        χ x * partialDerivReal j (fun y ↦ Φ y k) x + Φ x k * partialDerivReal j χ x :=
    partialDerivReal_mul hχ (hΦ k) j x
  match i with
  | 0 =>
    simp only [classicalCurlReal_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossReal_apply_zero, classicalGradReal_apply, hmul]
    ring
  | 1 =>
    simp only [classicalCurlReal_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossReal_apply_one, classicalGradReal_apply, hmul]
    ring
  | 2 =>
    simp only [classicalCurlReal_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      crossReal_apply_two, classicalGradReal_apply, hmul]
    ring

private lemma inner_single_one_euclid3 (v : Euclid3) (j : Fin 3) :
    ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = v j := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

public lemma classicalGradReal_eq_gradient {φ : Euclid3 → ℝ} (x : Euclid3) :
    classicalGradReal φ x = gradient φ x := by
  ext j
  rw [classicalGradReal_apply, partialDerivReal_apply, ← InnerProductSpace.toDual_symm_apply]
  exact inner_single_one_euclid3 (gradient φ x) j

public lemma classicalGradReal_eq_zero_of_notMem_tsupport {χ : Euclid3 → ℝ} {x : Euclid3}
    (hx : x ∉ tsupport χ) :
    classicalGradReal χ x = 0 := by
  ext j
  simp only [classicalGradReal_apply, PiLp.zero_apply]
  exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset j χ hm)

public lemma continuous_classicalGradReal {χ : Euclid3 → ℝ} (hχ : ContDiff ℝ 1 χ) :
    Continuous (classicalGradReal χ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hd : Continuous fun x ↦ fderiv ℝ χ x (EuclideanSpace.single j 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (hχ.continuous_fderiv one_ne_zero)
  exact hd.congr fun x ↦ (partialDerivReal_apply j χ x).symm

end CrossAndMatrixCurl

section CutoffLocalizationAndTransfer

private lemma memLp_real_of_smooth_compact {Ω : Set Euclid3} {f : Euclid3 → ℝ}
    (hcs : HasCompactSupport f) (hcd : ContDiff ℝ ∞ f) :
    MemLp f 2 (volume.restrict Ω) :=
  (hcd.continuous.memLp_of_hasCompactSupport (p := 2) hcs).mono_measure Measure.restrict_le_self

private lemma memLp_vec3_of_smooth_compact {Ω : Set Euclid3} {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn Ω Φ) :
    MemLp Φ 2 (volume.restrict Ω) := by
  let term (j : Fin 3) (x : Euclid3) : Euclid3 :=
    (Φ x j) • (EuclideanSpace.single j (1 : ℝ) : Euclid3)
  have hsum : Φ = fun x ↦ (term 0 x + term 1 x) + term 2 x := by
    ext x i
    simp only [term, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp
  have htm (j : Fin 3) : MemLp (term j) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single j (1 : ℝ) : Euclid3)).comp_memLp'
        (memLp_real_of_smooth_compact (hΦ j).1 (hΦ j).2.1)
  rw [hsum]
  exact ((htm 0).add (htm 1)).add (htm 2)

private lemma memLp_classicalCurlReal_of_test {Ω : Set Euclid3} {Φ : Euclid3 → Euclid3}
    (hΦ : IsSmoothCompactRealVec3TestOn Ω Φ) :
    MemLp (classicalCurlReal Φ) 2 (volume.restrict Ω) := by
  have hcomp (j : Fin 3) : IsSmoothCompactSupportedOn Ω (fun x ↦ classicalCurlReal Φ x j) := by
    have hpd (k m : Fin 3) : IsSmoothCompactSupportedOn Ω
        (partialDerivReal k (fun y ↦ Φ y m)) :=
      ⟨hasCompactSupport_partialDerivReal k (hΦ m).1,
        contDiff_partialDerivReal k (hΦ m).2.1,
        (tsupport_partialDerivReal_subset k _).trans (hΦ m).2.2⟩
    have hsub {f g : Euclid3 → ℝ} (hf : IsSmoothCompactSupportedOn Ω f)
        (hg : IsSmoothCompactSupportedOn Ω g) :
        IsSmoothCompactSupportedOn Ω (fun x ↦ f x - g x) :=
      ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (tsupport_sub _ _).trans (union_subset hf.2.2 hg.2.2)⟩
    fin_cases j
    · exact hsub (hpd 1 2) (hpd 2 1)
    · exact hsub (hpd 2 0) (hpd 0 2)
    · exact hsub (hpd 0 1) (hpd 1 0)
  exact memLp_vec3_of_smooth_compact hcomp

private lemma memLp_classicalGradReal_of_test {Ω : Set Euclid3} {φ : Euclid3 → ℝ}
    (hcs : HasCompactSupport φ) (hcd : ContDiff ℝ ∞ φ) :
    MemLp (classicalGradReal φ) 2 (volume.restrict Ω) := by
  have hcomp : IsSmoothCompactRealVec3TestOn Set.univ (classicalGradReal φ) := fun j ↦
    ⟨hasCompactSupport_partialDerivReal j hcs, contDiff_partialDerivReal j hcd, subset_univ _⟩
  exact (memLp_vec3_of_smooth_compact hcomp).mono_measure
    (Measure.restrict_mono (subset_univ Ω) le_rfl)

private lemma integrable_inner_euclid3_two {μ : Measure Euclid3} {u v : Euclid3 → Euclid3}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) μ :=
  (hu.norm.integrable_mul hv.norm).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)

private lemma lpNorm_le_const_mul_of_pointwise {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Euclid3} {f : Euclid3 → E} {g : Euclid3 → F}
    {C : ℝ} (hC : 0 ≤ C) (hf_meas : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hpt : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  have hf : MemLp f 2 μ := (hg.norm.const_mul C).mono' hf_meas (Eventually.of_forall hpt)
  refine ⟨hf, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  have hle : eLpNorm f 2 μ ≤ eLpNorm (C • (fun x ↦ ‖g x‖)) 2 μ :=
    eLpNorm_mono_ae hf_meas (Eventually.of_forall fun x ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
        abs_of_nonneg (norm_nonneg _)]
      exact hpt x)
  have hCgn : MemLp (C • (fun x ↦ ‖g x‖)) 2 μ := hg.norm.const_smul C
  have h1 := ENNReal.toReal_mono hCgn.eLpNorm_ne_top hle
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul C (fun x ↦ ‖g x‖) μ (p := 2),
    Real.nnNorm_of_nonneg hC, NNReal.coe_mk] at h1
  have hgn : lpNorm (fun x ↦ ‖g x‖) 2 μ = lpNorm g 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_norm g hg.aestronglyMeasurable)
  rw [toReal_eLpNorm, toReal_eLpNorm]
  rwa [hgn] at h1

/-- **Smooth cutoff localization** of real weak curl and homogeneous normal trace:
multiplying $(u, w, g)$ by $\chi \in C_c^\infty(\mathbb{R}^3)$ produces compactly supported
localized fields $(u_\chi, w_\chi, g_\chi)$ vanishing outside $\mathrm{tsupport}\,\chi$,
with uniform $L^2$ bounds controlled by a constant $C_\chi > 0$ depending only on $\chi$. -/
public theorem localize_real_curl_zeroNormalTrace {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ_cs : HasCompactSupport χ) (hχ_cd : ContDiff ℝ ∞ χ) :
    ∃ C_χ : ℝ, 0 < C_χ ∧
      ∀ (u w : Euclid3 → Euclid3) (g : Euclid3 → ℝ),
        HasRealWeakCurlOn Ω u w →
        HasRealZeroNormalTraceOn Ω u g →
        let u_χ : Euclid3 → Euclid3 := fun x ↦ χ x • u x
        let w_χ : Euclid3 → Euclid3 := fun x ↦ χ x • w x + crossReal (classicalGradReal χ x) (u x)
        let g_χ : Euclid3 → ℝ := fun x ↦ χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ
        HasRealWeakCurlOn Ω u_χ w_χ ∧
        HasRealZeroNormalTraceOn Ω u_χ g_χ ∧
        (∀ x ∉ tsupport χ, u_χ x = 0 ∧ w_χ x = 0 ∧ g_χ x = 0) ∧
        lpNorm u_χ 2 (volume.restrict Ω) ≤ C_χ * lpNorm u 2 (volume.restrict Ω) ∧
        lpNorm w_χ 2 (volume.restrict Ω) ≤
          C_χ * (lpNorm u 2 (volume.restrict Ω) + lpNorm w 2 (volume.restrict Ω)) ∧
        lpNorm g_χ 2 (volume.restrict Ω) ≤
          C_χ * (lpNorm u 2 (volume.restrict Ω) + lpNorm g 2 (volume.restrict Ω)) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
  obtain ⟨M, hM0, hχ_bd, hgrad_bd⟩ := hχ1.exists_abs_le_and_norm_gradient_le hχ_cs
  have hgrad_bd' : ∀ x, ‖classicalGradReal χ x‖ ≤ M := fun x ↦ by
    rw [classicalGradReal_eq_gradient x]; exact hgrad_bd x
  let C_χ : ℝ := M + 1
  have hC_pos : 0 < C_χ := by positivity
  refine ⟨C_χ, hC_pos, fun u w g hcurl hnt ↦ ?_⟩
  dsimp only
  let μ := volume.restrict Ω
  have hu : MemLp u 2 μ := hcurl.1
  have hw : MemLp w 2 μ := hcurl.2.1
  have hg : MemLp g 2 μ := hnt.2.1
  have hχ_cont : Continuous χ := hχ_cd.continuous
  have hgχ_cont : Continuous (classicalGradReal χ) := continuous_classicalGradReal hχ1
  have huχ_mb : MemLp (fun x ↦ χ x • u x) 2 μ ∧
      lpNorm (fun x ↦ χ x • u x) 2 μ ≤ C_χ * lpNorm u 2 μ :=
    lpNorm_le_const_mul_of_pointwise hC_pos.le
      (hχ_cont.aestronglyMeasurable.smul hu.aestronglyMeasurable) hu fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hχ_bd x).trans (by dsimp only [C_χ]; linarith))
          (norm_nonneg _)
  have hw1_mb : MemLp (fun x ↦ χ x • w x) 2 μ ∧
      lpNorm (fun x ↦ χ x • w x) 2 μ ≤ C_χ * lpNorm w 2 μ :=
    lpNorm_le_const_mul_of_pointwise hC_pos.le
      (hχ_cont.aestronglyMeasurable.smul hw.aestronglyMeasurable) hw fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hχ_bd x).trans (by dsimp only [C_χ]; linarith))
          (norm_nonneg _)
  have hw2_mb : MemLp (fun x ↦ crossReal (classicalGradReal χ x) (u x)) 2 μ ∧
      lpNorm (fun x ↦ crossReal (classicalGradReal χ x) (u x)) 2 μ ≤ C_χ * lpNorm u 2 μ :=
    lpNorm_le_const_mul_of_pointwise hC_pos.le
      (continuous_crossReal.comp_aestronglyMeasurable
        (hgχ_cont.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)) hu fun x ↦
        (norm_crossReal_le _ _).trans (mul_le_mul_of_nonneg_right
          ((hgrad_bd' x).trans (by dsimp only [C_χ]; linarith)) (norm_nonneg _))
  have hg1_mb : MemLp (fun x ↦ χ x * g x) 2 μ ∧
      lpNorm (fun x ↦ χ x * g x) 2 μ ≤ C_χ * lpNorm g 2 μ :=
    lpNorm_le_const_mul_of_pointwise hC_pos.le
      (hχ_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) hg fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hχ_bd x).trans (by dsimp only [C_χ]; linarith))
          (abs_nonneg _)
  have hg2_mb : MemLp (fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ) 2 μ ∧
      lpNorm (fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ) 2 μ ≤ C_χ * lpNorm u 2 μ :=
    lpNorm_le_const_mul_of_pointwise hC_pos.le
      (hu.aestronglyMeasurable.inner hgχ_cont.aestronglyMeasurable) hu fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hgrad_bd' x).trans (by dsimp only [C_χ]; linarith)) (norm_nonneg _))
  have hwχ_mem : MemLp (fun x ↦ χ x • w x + crossReal (classicalGradReal χ x) (u x)) 2 μ :=
    hw1_mb.1.add hw2_mb.1
  have hgχ_mem : MemLp (fun x ↦ χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ) 2 μ :=
    hg1_mb.1.add hg2_mb.1
  have hcurl_loc : HasRealWeakCurlOn Ω (fun x ↦ χ x • u x)
      (fun x ↦ χ x • w x + crossReal (classicalGradReal χ x) (u x)) := by
    refine ⟨huχ_mb.1, hwχ_mem, fun Φ hΦ ↦ ?_⟩
    let Φ_χ : Euclid3 → Euclid3 := fun x ↦ χ x • Φ x
    have hΦ_χ : IsSmoothCompactRealVec3TestOn Ω Φ_χ := fun j ↦
      ⟨(hΦ j).1.mul_left, hχ_cd.mul (hΦ j).2.1,
        (tsupport_mul_subset_right (f := χ) (g := fun x ↦ Φ x j)).trans (hΦ j).2.2⟩
    have hΦ1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ (hΦ j).2.1.of_le (by simp)
    have hEq := hcurl.2.2 Φ_χ hΦ_χ
    have hΦ_mem : MemLp Φ 2 μ := memLp_vec3_of_smooth_compact hΦ
    have hL : (∫ x in Ω, ⟪u x, classicalCurlReal Φ_χ x⟫_ℝ) =
        (∫ x in Ω, ⟪χ x • u x, classicalCurlReal Φ x⟫_ℝ) -
        ∫ x in Ω, ⟪crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ := by
      have hint1 : Integrable (fun x ↦ ⟪χ x • u x, classicalCurlReal Φ x⟫_ℝ) μ :=
        integrable_inner_euclid3_two huχ_mb.1 (memLp_classicalCurlReal_of_test hΦ)
      have hint2 : Integrable (fun x ↦ ⟪crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ) μ :=
        integrable_inner_euclid3_two hw2_mb.1 hΦ_mem
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Φ_χ]
      rw [classicalCurlReal_smul hχ1 hΦ1 x, inner_add_right, inner_smul_right, inner_smul_left,
        conj_trivial, inner_crossReal_right, sub_eq_add_neg]
    have hR : (∫ x in Ω, ⟪χ x • w x + crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ) =
        (∫ x in Ω, ⟪w x, Φ_χ x⟫_ℝ) +
        ∫ x in Ω, ⟪crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ := by
      have hint1 : Integrable (fun x ↦ ⟪χ x • w x, Φ x⟫_ℝ) μ :=
        integrable_inner_euclid3_two hw1_mb.1 hΦ_mem
      have hint2 : Integrable (fun x ↦ ⟪crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ) μ :=
        integrable_inner_euclid3_two hw2_mb.1 hΦ_mem
      have hadd : (∫ x in Ω, ⟪χ x • w x + crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ) =
          (∫ x in Ω, ⟪χ x • w x, Φ x⟫_ℝ) +
          ∫ x in Ω, ⟪crossReal (classicalGradReal χ x) (u x), Φ x⟫_ℝ := by
        rw [← integral_add hint1 hint2]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_add_left _ _ _)
      rw [hadd]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [Φ_χ, inner_smul_left, inner_smul_right]
    linarith
  have hnt_loc : HasRealZeroNormalTraceOn Ω (fun x ↦ χ x • u x)
      (fun x ↦ χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ) := by
    refine ⟨huχ_mb.1, hgχ_mem, fun φ hφ_cs hφ_cd ↦ ?_⟩
    have hφ1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
    have hEq := hnt.2.2 (fun x ↦ χ x * φ x) hφ_cs.mul_left (hχ_cd.mul hφ_cd)
    have hφ_mem : MemLp φ 2 μ := memLp_real_of_smooth_compact hφ_cs hφ_cd
    have hL : (∫ x in Ω, ⟪u x, classicalGradReal (fun y ↦ χ y * φ y) x⟫_ℝ) =
        (∫ x in Ω, ⟪χ x • u x, classicalGradReal φ x⟫_ℝ) +
        ∫ x in Ω, ⟪u x, classicalGradReal χ x⟫_ℝ * φ x := by
      have hint1 : Integrable (fun x ↦ ⟪χ x • u x, classicalGradReal φ x⟫_ℝ) μ :=
        integrable_inner_euclid3_two huχ_mb.1 (memLp_classicalGradReal_of_test hφ_cs hφ_cd)
      have hint2 : Integrable (fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ * φ x) μ :=
        hg2_mb.1.integrable_mul hφ_mem
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [classicalGradReal_mul hχ1 hφ1 x, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_left, conj_trivial, mul_comm (φ x)]
    have hR : (∫ x in Ω, (χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ) * φ x) =
        (∫ x in Ω, g x * (χ x * φ x)) + ∫ x in Ω, ⟪u x, classicalGradReal χ x⟫_ℝ * φ x := by
      have hint1 : Integrable (fun x ↦ g x * (χ x * φ x)) μ :=
        (hg1_mb.1.integrable_mul hφ_mem).congr
          (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
      have hint2 : Integrable (fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ * φ x) μ :=
        hg2_mb.1.integrable_mul hφ_mem
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      ring
    linarith
  have hvanish : ∀ x ∉ tsupport χ, χ x • u x = 0 ∧
      χ x • w x + crossReal (classicalGradReal χ x) (u x) = 0 ∧
      χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ = 0 := fun x hx ↦ by
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hg0 : classicalGradReal χ x = 0 := classicalGradReal_eq_zero_of_notMem_tsupport hx
    simp [h0, hg0]
  have hwχ_bd : lpNorm (fun x ↦ χ x • w x + crossReal (classicalGradReal χ x) (u x)) 2 μ ≤
      C_χ * (lpNorm u 2 μ + lpNorm w 2 μ) := by
    have htri := lpNorm_add_le hw1_mb.1 (g := fun x ↦ crossReal (classicalGradReal χ x) (u x))
      one_le_two
    have hadd : (fun x ↦ χ x • w x) + (fun x ↦ crossReal (classicalGradReal χ x) (u x)) =
        fun x ↦ χ x • w x + crossReal (classicalGradReal χ x) (u x) := rfl
    rw [hadd] at htri
    linarith [hw1_mb.2, hw2_mb.2]
  have hgχ_bd : lpNorm (fun x ↦ χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ) 2 μ ≤
      C_χ * (lpNorm u 2 μ + lpNorm g 2 μ) := by
    have htri := lpNorm_add_le hg1_mb.1 (g := fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ) one_le_two
    have hadd : (fun x ↦ χ x * g x) + (fun x ↦ ⟪u x, classicalGradReal χ x⟫_ℝ) =
        fun x ↦ χ x * g x + ⟪u x, classicalGradReal χ x⟫_ℝ := rfl
    rw [hadd] at htri
    linarith [hg1_mb.2, hg2_mb.2]
  exact ⟨hcurl_loc, hnt_loc, hvanish, huχ_mb.2, hwχ_bd, hgχ_bd⟩

private lemma indicator_eq_of_inter_eq_of_vanish {E : Type*} [Zero E]
    {Ω Ω' U K : Set Euclid3} (hKU : K ⊆ U) (heq : Ω ∩ U = Ω' ∩ U) {f : Euclid3 → E}
    (hf : ∀ x ∉ K, f x = 0) :
    Ω'.indicator f = Ω.indicator f := by
  ext x
  by_cases hxK : x ∈ K
  · have hxU : x ∈ U := hKU hxK
    have hiff : x ∈ Ω' ↔ x ∈ Ω := by
      have h1 : x ∈ Ω' ∩ U ↔ x ∈ Ω ∩ U := by rw [heq]
      simpa [hxU] using h1
    by_cases hxΩ : x ∈ Ω
    · simp [hxΩ, hiff.mpr hxΩ]
    · simp [hxΩ, mt hiff.mp hxΩ]
  · by_cases hxΩ' : x ∈ Ω' <;> by_cases hxΩ : x ∈ Ω <;> simp [hxΩ', hxΩ, hf x hxK]

private lemma memLp_and_lpNorm_transfer {E : Type*} [NormedAddCommGroup E]
    {Ω Ω' U K : Set Euclid3} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hKU : K ⊆ U)
    (heq : Ω ∩ U = Ω' ∩ U) {f : Euclid3 → E} (hf_van : ∀ x ∉ K, f x = 0)
    (hf_mem : MemLp f 2 (volume.restrict Ω)) :
    MemLp f 2 (volume.restrict Ω') ∧
      lpNorm f 2 (volume.restrict Ω') = lpNorm f 2 (volume.restrict Ω) := by
  have hind := indicator_eq_of_inter_eq_of_vanish hKU heq hf_van
  have h1 : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf_mem
  have h2 : MemLp (Ω'.indicator f) 2 volume := by rwa [hind]
  refine ⟨(memLp_indicator_iff_restrict hΩ'.measurableSet.nullMeasurableSet).mp h2, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ'.measurableSet.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet, hind]

private lemma setIntegral_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω Ω' U K : Set Euclid3} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hKU : K ⊆ U)
    (heq : Ω ∩ U = Ω' ∩ U) {f : Euclid3 → E} (hf_van : ∀ x ∉ K, f x = 0) :
    ∫ x in Ω', f x = ∫ x in Ω, f x := by
  rw [← integral_indicator hΩ'.measurableSet, ← integral_indicator hΩ.measurableSet,
    indicator_eq_of_inter_eq_of_vanish hKU heq hf_van]

/-- **Compact-support domain transfer**: if $(u, w, g)$ vanish outside a compact set $K \subseteq U$
and open sets $\Omega, \Omega'$ agree on $U$, then weak curl, homogeneous normal trace, and all
$L^2$ norms transfer verbatim from $\Omega$ to $\Omega'$. Handles both boundary chart transfer
($U = B(z, r_0)$) and interior transfer to $\mathbb{R}^3$ ($U = \Omega$, $\Omega' = \mathbb{R}^3$).
-/
public theorem transfer_real_curl_zeroNormalTrace_of_tsupport
    {Ω Ω' U K : Set Euclid3} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (heq : Ω ∩ U = Ω' ∩ U)
    {u w : Euclid3 → Euclid3} {g : Euclid3 → ℝ}
    (hu_van : ∀ x ∉ K, u x = 0) (hw_van : ∀ x ∉ K, w x = 0) (hg_van : ∀ x ∉ K, g x = 0)
    (hcurl : HasRealWeakCurlOn Ω u w) (hnt : HasRealZeroNormalTraceOn Ω u g) :
    HasRealWeakCurlOn Ω' u w ∧
    HasRealZeroNormalTraceOn Ω' u g ∧
    lpNorm u 2 (volume.restrict Ω') = lpNorm u 2 (volume.restrict Ω) ∧
    lpNorm w 2 (volume.restrict Ω') = lpNorm w 2 (volume.restrict Ω) ∧
    lpNorm g 2 (volume.restrict Ω') = lpNorm g 2 (volume.restrict Ω) := by
  obtain ⟨hu_mem', hu_norm⟩ := memLp_and_lpNorm_transfer hΩ hΩ' hKU heq hu_van hcurl.1
  obtain ⟨hw_mem', hw_norm⟩ := memLp_and_lpNorm_transfer hΩ hΩ' hKU heq hw_van hcurl.2.1
  obtain ⟨hg_mem', hg_norm⟩ := memLp_and_lpNorm_transfer hΩ hΩ' hKU heq hg_van hnt.2.1
  obtain ⟨η, hη_cd, -, hη_one, hη_cs, hη_sub⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hη1 : ContDiff ℝ 1 η := hη_cd.of_le (by simp)
  have hη_at : ∀ x ∈ K, η x = 1 ∧ classicalGradReal η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := hη_one x hx
    refine ⟨hev.eq_of_nhds, ?_⟩
    ext j
    rw [classicalGradReal_apply, partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]
    simp
  have hcurl' : HasRealWeakCurlOn Ω' u w := by
    refine ⟨hu_mem', hw_mem', fun Φ hΦ ↦ ?_⟩
    let Φ' : Euclid3 → Euclid3 := fun x ↦ η x • Φ x
    have hΦ' : IsSmoothCompactRealVec3TestOn Ω Φ' := fun j ↦ by
      refine ⟨(hΦ j).1.mul_left, hη_cd.mul (hΦ j).2.1, fun x hx ↦ ?_⟩
      have hxη : x ∈ tsupport η := tsupport_mul_subset_left (f := η) (g := fun y ↦ Φ y j) hx
      have hxΦ : x ∈ tsupport (fun y ↦ Φ y j) :=
        tsupport_mul_subset_right (f := η) (g := fun y ↦ Φ y j) hx
      have hx_in : x ∈ Ω' ∩ U := ⟨(hΦ j).2.2 hxΦ, hη_sub hxη⟩
      rw [← heq] at hx_in
      exact hx_in.1
    have hΦ1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ (hΦ j).2.1.of_le (by simp)
    have hEq := hcurl.2.2 Φ' hΦ'
    have hL : (∫ x in Ω', ⟪u x, classicalCurlReal Φ x⟫_ℝ) =
        ∫ x in Ω, ⟪u x, classicalCurlReal Φ' x⟫_ℝ := by
      have h1 : (∫ x in Ω', ⟪u x, classicalCurlReal Φ x⟫_ℝ) =
          ∫ x in Ω, ⟪u x, classicalCurlReal Φ x⟫_ℝ :=
        setIntegral_transfer hΩ hΩ' hKU heq fun x hx ↦ by simp [hu_van x hx]
      rw [h1]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      by_cases hxK : x ∈ K
      · obtain ⟨h1η, hgη⟩ := hη_at x hxK
        rw [classicalCurlReal_smul hη1 hΦ1 x, h1η, one_smul, hgη, crossReal_zero_left, add_zero]
      · simp [hu_van x hxK]
    have hR : (∫ x in Ω', ⟪w x, Φ x⟫_ℝ) = ∫ x in Ω, ⟪w x, Φ' x⟫_ℝ := by
      have h1 : (∫ x in Ω', ⟪w x, Φ x⟫_ℝ) = ∫ x in Ω, ⟪w x, Φ x⟫_ℝ :=
        setIntegral_transfer hΩ hΩ' hKU heq fun x hx ↦ by simp [hw_van x hx]
      rw [h1]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      by_cases hxK : x ∈ K
      · obtain ⟨h1η, -⟩ := hη_at x hxK
        simp [Φ', h1η]
      · simp [hw_van x hxK]
    rw [hL, hR]
    exact hEq
  have hnt' : HasRealZeroNormalTraceOn Ω' u g := by
    refine ⟨hu_mem', hg_mem', fun φ hφ_cs hφ_cd ↦ ?_⟩
    have hL : (∫ x in Ω', ⟪u x, classicalGradReal φ x⟫_ℝ) =
        ∫ x in Ω, ⟪u x, classicalGradReal φ x⟫_ℝ :=
      setIntegral_transfer hΩ hΩ' hKU heq fun x hx ↦ by simp [hu_van x hx]
    have hR : (∫ x in Ω', g x * φ x) = ∫ x in Ω, g x * φ x :=
      setIntegral_transfer hΩ hΩ' hKU heq fun x hx ↦ by simp [hg_van x hx]
    rw [hL, hR]
    exact hnt.2.2 φ hφ_cs hφ_cd
  exact ⟨hcurl', hnt', hu_norm, hw_norm, hg_norm⟩

end CutoffLocalizationAndTransfer

section RigidChartTransport

/-- Orthogonal $3 \times 3$ rotation matrix of a boundary chart $C$. -/
@[expose] public def chartRotMatrix (C : BoundaryGraphChart 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ C.rotation (EuclideanSpace.single j 1) i

/-- Determinant $\det Q \in \{-1, 1\}$ of a boundary chart's orthogonal rotation. -/
@[expose] public def chartRotDet (C : BoundaryGraphChart 3) : ℝ :=
  (chartRotMatrix C).det

public lemma chartRotMatrix_mulVec (C : BoundaryGraphChart 3) (v : Euclid3) :
    chartRotMatrix C *ᵥ WithLp.ofLp v = WithLp.ofLp (C.rotation v) := by
  ext i
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, chartRotMatrix, Matrix.of_apply, map_smul,
    Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

public lemma chartRotMatrix_transpose_mulVec (C : BoundaryGraphChart 3) (v : Euclid3) :
    (chartRotMatrix C)ᵀ *ᵥ WithLp.ofLp v = WithLp.ofLp (C.rotation.symm v) := by
  ext i
  have h1 : C.rotation.symm v i = ⟪C.rotation.symm v, EuclideanSpace.single i 1⟫_ℝ :=
    (inner_single_one_euclid3 _ i).symm
  have h2 : ⟪C.rotation.symm v, EuclideanSpace.single i 1⟫_ℝ =
      ⟪v, C.rotation (EuclideanSpace.single i 1)⟫_ℝ := by
    have := C.rotation.inner_map_map (C.rotation.symm v) (EuclideanSpace.single i 1)
    simpa using this.symm
  rw [h1, h2, PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chartRotMatrix, Matrix.of_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]

public lemma chartRotMatrix_transpose_mul (C : BoundaryGraphChart 3) :
    (chartRotMatrix C)ᵀ * chartRotMatrix C = 1 := by
  ext i j
  have h1 := congrFun (chartRotMatrix_transpose_mulVec C (C.rotation (EuclideanSpace.single j 1))) i
  rw [← chartRotMatrix_mulVec, Matrix.mulVec_mulVec] at h1
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_three] using h1

public lemma chartRotDet_sq (C : BoundaryGraphChart 3) : chartRotDet C ^ 2 = 1 := by
  have h := congrArg Matrix.det (chartRotMatrix_transpose_mul C)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  dsimp only [chartRotDet]; nlinarith

public lemma abs_chartRotDet (C : BoundaryGraphChart 3) : |chartRotDet C| = 1 := by
  have h := chartRotDet_sq C
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (chartRotDet C)]

public lemma chartRotMatrix_adjugate (C : BoundaryGraphChart 3) :
    (chartRotMatrix C).adjugate = chartRotDet C • (chartRotMatrix C)ᵀ := by
  have h := Matrix.mul_adjugate (chartRotMatrix C)
  have h1 := congrArg ((chartRotMatrix C)ᵀ * ·) h
  rw [← Matrix.mul_assoc, chartRotMatrix_transpose_mul C, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h1
  exact h1

public lemma measurePreserving_fromCoord (C : BoundaryGraphChart 3) :
    MeasurePreserving C.fromCoord volume volume := by
  have h : C.fromCoord = (fun x ↦ C.center + x) ∘ C.rotation.symm := by
    rw [C.fromCoord_def]; rfl
  rw [h]
  exact (measurePreserving_add_left volume C.center).comp C.rotation.symm.measurePreserving

public lemma measurePreserving_toCoord (C : BoundaryGraphChart 3) :
    MeasurePreserving C.toCoord volume volume := by
  have h : C.toCoord = C.rotation ∘ (fun x ↦ x - C.center) := by
    rw [C.toCoord_def]; rfl
  rw [h]
  exact C.rotation.measurePreserving.comp (measurePreserving_sub_right volume C.center)

private def fromCoord_homeomorph (C : BoundaryGraphChart 3) : Euclid3 ≃ₜ Euclid3 where
  toFun := C.fromCoord
  invFun := C.toCoord
  left_inv := C.toCoord_fromCoord
  right_inv := C.fromCoord_toCoord
  continuous_toFun := by
    rw [C.fromCoord_def]
    exact continuous_const.add C.rotation.symm.continuous
  continuous_invFun := by
    rw [C.toCoord_def]
    exact C.rotation.continuous.comp (continuous_id.sub continuous_const)

private lemma contDiff_toCoord (C : BoundaryGraphChart 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n C.toCoord := by
  rw [C.toCoord_def]
  exact C.rotation.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_toCoord (C : BoundaryGraphChart 3) (x : Euclid3) :
    HasFDerivAt C.toCoord C.rotation.toContinuousLinearMap x := by
  rw [C.toCoord_def]
  exact C.rotation.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const C.center)

private lemma isOpen_toCoord_image (C : BoundaryGraphChart 3) {Ω : Set Euclid3} (hΩ : IsOpen Ω) :
    IsOpen (C.toCoord '' Ω) :=
  (fromCoord_homeomorph C).symm.isOpen_image.mpr hΩ

private lemma map_restrict_fromCoord (C : BoundaryGraphChart 3) (Ω : Set Euclid3) :
    Measure.map C.fromCoord (volume.restrict (C.toCoord '' Ω)) = volume.restrict Ω := by
  have hpre : C.fromCoord ⁻¹' Ω = C.toCoord '' Ω := by
    ext y; exact C.mem_image_toCoord.symm
  have hemb : MeasurableEmbedding C.fromCoord :=
    (fromCoord_homeomorph C).toMeasurableEquiv.measurableEmbedding
  rw [← hpre, ← ((measurePreserving_fromCoord C).restrict_preimage_emb hemb Ω).map_eq]

private lemma memLp_and_lpNorm_comp_fromCoord {E : Type*} [NormedAddCommGroup E]
    (C : BoundaryGraphChart 3) (Ω : Set Euclid3) {f : Euclid3 → E}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun y ↦ f (C.fromCoord y)) 2 (volume.restrict (C.toCoord '' Ω)) ∧
      lpNorm (fun y ↦ f (C.fromCoord y)) 2 (volume.restrict (C.toCoord '' Ω)) =
        lpNorm f 2 (volume.restrict Ω) := by
  have hmeas : Measurable C.fromCoord := (fromCoord_homeomorph C).continuous.measurable
  have hmp : MeasurePreserving C.fromCoord (volume.restrict (C.toCoord '' Ω))
      (volume.restrict Ω) :=
    ⟨hmeas, map_restrict_fromCoord C Ω⟩
  refine ⟨hf.comp_measurePreserving hmp, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  change (eLpNorm (f ∘ C.fromCoord) 2 (volume.restrict (C.toCoord '' Ω))).toReal = _
  rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp]

private lemma setIntegral_comp_fromCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : BoundaryGraphChart 3) (Ω : Set Euclid3) (f : Euclid3 → E) :
    ∫ y in C.toCoord '' Ω, f (C.fromCoord y) = ∫ x in Ω, f x := by
  have hpre : C.fromCoord ⁻¹' Ω = C.toCoord '' Ω := by
    ext y; exact C.mem_image_toCoord.symm
  have hemb : MeasurableEmbedding C.fromCoord :=
    (fromCoord_homeomorph C).toMeasurableEquiv.measurableEmbedding
  rw [← hpre]
  exact (measurePreserving_fromCoord C).setIntegral_preimage_emb hemb f Ω

private lemma classicalGradReal_comp_toCoord (C : BoundaryGraphChart 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : Euclid3) :
    classicalGradReal (fun z ↦ φ (C.toCoord z)) x =
      C.rotation.symm (classicalGradReal φ (C.toCoord x)) := by
  have h1 : HasFDerivAt (fun z ↦ φ (C.toCoord z))
      ((fderiv ℝ φ (C.toCoord x)).comp C.rotation.toContinuousLinearMap) x :=
    (hφ.differentiable one_ne_zero (C.toCoord x)).hasFDerivAt.comp x (hasFDerivAt_toCoord C x)
  ext j
  rw [classicalGradReal_apply, partialDerivReal_apply, h1.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ φ (C.toCoord x)) (C.rotation (EuclideanSpace.single j 1)) = _
  have hrot : C.rotation (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3, chartRotMatrix C k j • EuclideanSpace.single k (1 : ℝ) := by
    ext m; fin_cases m <;> simp [chartRotMatrix, Fin.sum_univ_three]
  rw [hrot, map_sum]
  simp only [map_smul, smul_eq_mul, ← partialDerivReal_apply]
  have hsym := congrFun (chartRotMatrix_transpose_mulVec C (classicalGradReal φ (C.toCoord x))) j
  rw [← hsym]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, classicalGradReal_apply,
    Fin.sum_univ_three]

private lemma classicalCurlReal_rigid_pullback (C : BoundaryGraphChart 3) {Φ : Euclid3 → Euclid3}
    (hΦ : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j)) (x : Euclid3) :
    classicalCurlReal (fun z ↦ C.rotation.symm (Φ (C.toCoord z))) x =
      (chartRotDet C) • C.rotation.symm (classicalCurlReal Φ (C.toCoord x)) := by
  let Q := chartRotMatrix C
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ partialDerivReal j (fun y ↦ Φ y i) (C.toCoord x)
  have hjac : (Matrix.of fun i j ↦
      partialDerivReal j (fun z ↦ C.rotation.symm (Φ (C.toCoord z)) i) x) = Qᵀ * M * Q := by
    ext i j
    have hcomp : (fun z ↦ C.rotation.symm (Φ (C.toCoord z)) i) =
        fun z ↦ ∑ k : Fin 3, Q k i * Φ (C.toCoord z) k := by
      ext z
      have hz := congrFun (chartRotMatrix_transpose_mulVec C (Φ (C.toCoord z))) i
      rw [← hz]
      simp [Q, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hderiv_k (k : Fin 3) :
        partialDerivReal j (fun z ↦ Φ (C.toCoord z) k) x =
          ∑ m : Fin 3, M k m * Q m j := by
      have hg := congrArg (fun v : Euclid3 ↦ v j)
        (classicalGradReal_comp_toCoord C (hΦ k) x)
      rw [classicalGradReal_apply] at hg
      have hsym := congrFun
        (chartRotMatrix_transpose_mulVec C (classicalGradReal (fun y ↦ Φ y k) (C.toCoord x))) j
      rw [hg, ← hsym]
      simp only [Q, M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        classicalGradReal_apply, Fin.sum_univ_three]
      ring
    have hsum_d : HasFDerivAt (fun z ↦ ∑ k : Fin 3, Q k i * Φ (C.toCoord z) k)
        (∑ k : Fin 3, Q k i • fderiv ℝ (fun z ↦ Φ (C.toCoord z) k) x) x := by
      have hcd_k (k : Fin 3) : ContDiff ℝ 1 (fun z ↦ Φ (C.toCoord z) k) :=
        (hΦ k).comp (contDiff_toCoord C)
      exact HasFDerivAt.fun_sum fun k _ ↦
        ((hcd_k k).differentiable one_ne_zero x).hasFDerivAt.const_mul (Q k i)
    rw [Matrix.of_apply, hcomp, partialDerivReal_apply, hsum_d.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ← partialDerivReal_apply, hderiv_k]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [classicalCurlReal_eq_matrixCurlVec, hjac, matrixCurlVec_transpose_mul_mul Q M,
    chartRotMatrix_adjugate C, Matrix.smul_mulVec,
    ← classicalCurlReal_eq_matrixCurlVec Φ (C.toCoord x), chartRotMatrix_transpose_mulVec C]
  rfl

/-- **Isometric affine transport** of real weak curl and homogeneous normal trace across any
`BoundaryGraphChart 3`: setting $\tilde u(y) = Q u(C.\mathrm{fromCoord}\,y)$,
$\tilde w(y) = (\det Q)\,Q w(C.\mathrm{fromCoord}\,y)$, and
$\tilde g(y) = g(C.\mathrm{fromCoord}\,y)$ preserves weak curl, homogeneous normal trace, and
exact $L^2$ norms on $C.\mathrm{toCoord}''\Omega$. -/
public theorem rigid_transport_real_curl_zeroNormalTrace {Ω : Set Euclid3} (hΩ : IsOpen Ω)
    (C : BoundaryGraphChart 3) {u w : Euclid3 → Euclid3} {g : Euclid3 → ℝ}
    (hcurl : HasRealWeakCurlOn Ω u w) (hnt : HasRealZeroNormalTraceOn Ω u g) :
    let Ω_rot := C.toCoord '' Ω
    let u_rot : Euclid3 → Euclid3 := fun y ↦ C.rotation (u (C.fromCoord y))
    let w_rot : Euclid3 → Euclid3 := fun y ↦ (chartRotDet C) • C.rotation (w (C.fromCoord y))
    let g_rot : Euclid3 → ℝ := fun y ↦ g (C.fromCoord y)
    HasRealWeakCurlOn Ω_rot u_rot w_rot ∧
    HasRealZeroNormalTraceOn Ω_rot u_rot g_rot ∧
    lpNorm u_rot 2 (volume.restrict Ω_rot) = lpNorm u 2 (volume.restrict Ω) ∧
    lpNorm w_rot 2 (volume.restrict Ω_rot) = lpNorm w 2 (volume.restrict Ω) ∧
    lpNorm g_rot 2 (volume.restrict Ω_rot) = lpNorm g 2 (volume.restrict Ω) := by
  dsimp only
  let Ω_rot := C.toCoord '' Ω
  let u_rot : Euclid3 → Euclid3 := fun y ↦ C.rotation (u (C.fromCoord y))
  let w_rot : Euclid3 → Euclid3 := fun y ↦ (chartRotDet C) • C.rotation (w (C.fromCoord y))
  let g_rot : Euclid3 → ℝ := fun y ↦ g (C.fromCoord y)
  have hΩ_rot : IsOpen Ω_rot := isOpen_toCoord_image C hΩ
  obtain ⟨hu_comp_mem, hu_comp_norm⟩ := memLp_and_lpNorm_comp_fromCoord C Ω hcurl.1
  obtain ⟨hw_comp_mem, hw_comp_norm⟩ := memLp_and_lpNorm_comp_fromCoord C Ω hcurl.2.1
  obtain ⟨hg_comp_mem, hg_comp_norm⟩ := memLp_and_lpNorm_comp_fromCoord C Ω hnt.2.1
  have hu_rot_mem : MemLp u_rot 2 (volume.restrict Ω_rot) :=
    C.rotation.toContinuousLinearMap.comp_memLp' hu_comp_mem
  have hw_rot_mem : MemLp w_rot 2 (volume.restrict Ω_rot) :=
    (C.rotation.toContinuousLinearMap.comp_memLp' hw_comp_mem).const_smul (chartRotDet C)
  have hu_rot_norm : lpNorm u_rot 2 (volume.restrict Ω_rot) = lpNorm u 2 (volume.restrict Ω) := by
    rw [← hu_comp_norm, ← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hu_rot_mem.aestronglyMeasurable
      hu_comp_mem.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ C.rotation.norm_map _))
  have hw_rot_norm : lpNorm w_rot 2 (volume.restrict Ω_rot) = lpNorm w 2 (volume.restrict Ω) := by
    rw [← hw_comp_norm, ← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hw_rot_mem.aestronglyMeasurable
      hw_comp_mem.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        simp [w_rot, norm_smul, abs_chartRotDet C, C.rotation.norm_map]))
  have hcurl_rot : HasRealWeakCurlOn Ω_rot u_rot w_rot := by
    refine ⟨hu_rot_mem, hw_rot_mem, fun Φ hΦ ↦ ?_⟩
    let Ψ : Euclid3 → Euclid3 := fun x ↦ C.rotation.symm (Φ (C.toCoord x))
    have hΦ1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun y ↦ Φ y j) := fun j ↦ (hΦ j).2.1.of_le (by simp)
    have hΨ_test : IsSmoothCompactRealVec3TestOn Ω Ψ := fun j ↦ by
      have hcomp_j : (fun x ↦ Ψ x j) =
          fun x ↦ ∑ k : Fin 3, chartRotMatrix C k j * Φ (C.toCoord x) k := by
        ext x
        have hx := congrFun (chartRotMatrix_transpose_mulVec C (Φ (C.toCoord x))) j
        rw [← hx]
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      have hto_cd : ContDiff ℝ ∞ C.toCoord := contDiff_toCoord C
      have hterm_ok (k : Fin 3) :
          IsSmoothCompactSupportedOn Ω (fun x ↦ chartRotMatrix C k j * Φ (C.toCoord x) k) := by
        have hcomp_cs : HasCompactSupport (fun x ↦ Φ (C.toCoord x) k) :=
          (hΦ k).1.comp_homeomorph (fromCoord_homeomorph C).symm
        have hcomp_ts : tsupport (fun x ↦ Φ (C.toCoord x) k) ⊆ Ω := by
          have h1 := tsupport_comp_subset_preimage (fun y ↦ Φ y k)
            (fromCoord_homeomorph C).symm.continuous
          refine h1.trans fun x hx ↦ ?_
          have hmem : C.toCoord x ∈ Ω_rot := (hΦ k).2.2 hx
          rwa [C.mem_image_toCoord, C.fromCoord_toCoord] at hmem
        exact ⟨hcomp_cs.mul_left, contDiff_const.mul ((hΦ k).2.1.comp hto_cd),
          (tsupport_mul_subset_right (f := fun _ ↦ chartRotMatrix C k j)
            (g := fun x ↦ Φ (C.toCoord x) k)).trans hcomp_ts⟩
      have hcomp_j3 : (fun x ↦ Ψ x j) =
          fun x ↦ (chartRotMatrix C 0 j * Φ (C.toCoord x) 0 +
            chartRotMatrix C 1 j * Φ (C.toCoord x) 1) +
            chartRotMatrix C 2 j * Φ (C.toCoord x) 2 := by
        rw [hcomp_j]; ext x; simp [Fin.sum_univ_three]
      rw [hcomp_j3]
      refine ⟨((hterm_ok 0).1.add (hterm_ok 1).1).add (hterm_ok 2).1,
        ((hterm_ok 0).2.1.add (hterm_ok 1).2.1).add (hterm_ok 2).2.1, ?_⟩
      refine (tsupport_add _ _).trans (union_subset ?_ (hterm_ok 2).2.2)
      exact (tsupport_add _ _).trans (union_subset (hterm_ok 0).2.2 (hterm_ok 1).2.2)
    have hEq := hcurl.2.2 Ψ hΨ_test
    have hL : (∫ x in Ω, ⟪u x, classicalCurlReal Ψ x⟫_ℝ) =
        chartRotDet C * ∫ y in Ω_rot, ⟪u_rot y, classicalCurlReal Φ y⟫_ℝ := by
      rw [← integral_const_mul, ← setIntegral_comp_fromCoord C Ω]
      refine setIntegral_congr_fun hΩ_rot.measurableSet fun y _ ↦ ?_
      rw [classicalCurlReal_rigid_pullback C hΦ1 (C.fromCoord y), C.toCoord_fromCoord,
        inner_smul_right]
      congr 1
      have := C.rotation.inner_map_map (u (C.fromCoord y))
        (C.rotation.symm (classicalCurlReal Φ y))
      simpa [u_rot] using this.symm
    have hR : (∫ x in Ω, ⟪w x, Ψ x⟫_ℝ) =
        chartRotDet C * ∫ y in Ω_rot, ⟪w_rot y, Φ y⟫_ℝ := by
      rw [← integral_const_mul, ← setIntegral_comp_fromCoord C Ω]
      refine setIntegral_congr_fun hΩ_rot.measurableSet fun y _ ↦ ?_
      have hdet2 : chartRotDet C * chartRotDet C = 1 := by
        simpa [sq] using chartRotDet_sq C
      have hrot : ⟪w (C.fromCoord y), C.rotation.symm (Φ y)⟫_ℝ =
          ⟪C.rotation (w (C.fromCoord y)), Φ y⟫_ℝ := by
        have := C.rotation.inner_map_map (w (C.fromCoord y)) (C.rotation.symm (Φ y))
        simpa using this.symm
      simp only [Ψ, w_rot, C.toCoord_fromCoord, hrot, inner_smul_left, conj_trivial]
      rw [← mul_assoc, hdet2, one_mul]
    rw [hL, hR] at hEq
    have hne : chartRotDet C ≠ 0 := by
      intro h0; have := chartRotDet_sq C; rw [h0] at this; norm_num at this
    exact mul_left_cancel₀ hne hEq
  have hnt_rot : HasRealZeroNormalTraceOn Ω_rot u_rot g_rot := by
    refine ⟨hu_rot_mem, hg_comp_mem, fun φ hφ_cs hφ_cd ↦ ?_⟩
    have hψ_cs : HasCompactSupport (fun x ↦ φ (C.toCoord x)) :=
      hφ_cs.comp_homeomorph (fromCoord_homeomorph C).symm
    have hψ_cd : ContDiff ℝ ∞ (fun x ↦ φ (C.toCoord x)) := hφ_cd.comp (contDiff_toCoord C)
    have hEq := hnt.2.2 (fun x ↦ φ (C.toCoord x)) hψ_cs hψ_cd
    have hL : (∫ x in Ω, ⟪u x, classicalGradReal (fun z ↦ φ (C.toCoord z)) x⟫_ℝ) =
        ∫ y in Ω_rot, ⟪u_rot y, classicalGradReal φ y⟫_ℝ := by
      rw [← setIntegral_comp_fromCoord C Ω]
      refine setIntegral_congr_fun hΩ_rot.measurableSet fun y _ ↦ ?_
      rw [classicalGradReal_comp_toCoord C (hφ_cd.of_le (by simp)) (C.fromCoord y),
        C.toCoord_fromCoord]
      have := C.rotation.inner_map_map (u (C.fromCoord y))
        (C.rotation.symm (classicalGradReal φ y))
      simpa [u_rot] using this.symm
    have hR : (∫ x in Ω, g x * φ (C.toCoord x)) = ∫ y in Ω_rot, g_rot y * φ y := by
      rw [← setIntegral_comp_fromCoord C Ω]
      refine setIntegral_congr_fun hΩ_rot.measurableSet fun y _ ↦ by simp [g_rot]
    rw [hL, hR] at hEq
    exact hEq
  exact ⟨hcurl_rot, hnt_rot, hu_rot_norm, hw_rot_norm, hg_comp_norm⟩

end RigidChartTransport

end MeasureTheory
