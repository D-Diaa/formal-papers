module

public import PaperLib.Analysis.MatrixWeight.FullMaximal
public import PaperLib.Analysis.Polynomial.PositiveRayBound

import Mathlib.LinearAlgebra.Matrix.Adjugate
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Finite Matrix Carleson Inequality via Dyadic Tree Telescoping and Cofactor Polynomials

Establishes the finite-`Finset` Culiuc--Treil matrix Carleson inequality over
`MeasureTheory.DyadicInterval` ($\mathcal{D}(\mathbb{R})$) in arbitrary dimension $d \in \mathbb{N}$
with explicit constant $4 e^2 d^2$: if $W$ is a global matrix weight,
$F \subseteq \mathcal{D}(\mathbb{R})$ is finite, each $A_I$ ($I \in F$) is positive semidefinite,
and
\[
  \frac{1}{|K|} \sum_{I \in F,\, I \subseteq K} \langle W \rangle_I A_I \langle W \rangle_I
    \le c_1 \langle W \rangle_K
\]
holds for all $K \in \mathcal{D}(\mathbb{R})$ (`c_1 ≥ 0`), then for every
$f \in L^2_W(\mathbb{R}^d)$,
\[
  \sum_{I \in F} \|A_I^{1/2} \langle W f \rangle_I\|^2
    \le 4 e^2 d^2 c_1 \|f\|_{L^2_W}^2.
\]

## Proof architecture

1. **Matrix inverse-defect identity**: for positive-definite $B$ and positive-semidefinite $D$,
   $(B + D) (B^{-1} - (B + D)^{-1} - (B + D)^{-1} D (B + D)^{-1}) (B + D) = D B^{-1} D \ge 0$.
2. **Joint midpoint convexity**: $(M, v) \mapsto \langle v, M^{-1} v \rangle$ is midpoint convex on
   $\mathrm{PosDef}_d \times \mathbb{R}^d$ via Kiefer's inequality
   (`Matrix.quadOverLin_one_sub_smul_add_smul_le`).
3. **Dyadic tree supermartingale telescoping**: summing one-step defects over each dyadic subtree
   with perturbed weights $M_K(s) = \langle W \rangle_K + s B_K$ bounds
   $s \sum_{I \in F} \|D_I^{1/2} M_I(s)^{-1} \langle W f \rangle_I\|^2 \le \|f\|_{L^2_W}^2$ for all
   $s \ge 0$.
4. **Cofactor polynomial & Loewner determinant bound**: writing $M_I(s)^{-1} = (\det M_I(s))^{-1}
   \mathrm{adj}(M_I(s))$, Loewner determinant monotonicity (`Matrix.PosSemidef.det_le_det`) gives
   $\det M_I(s) \le (1 + s)^d \det \langle W \rangle_I$, reducing the bound at $s = 0$ to
   `Polynomial.abs_eval_zero_le_exp_sq_mul_sq_of_bound` with degree parameter $2 d$.

## Main declarations

* `MeasureTheory.matrixCarlesonDimConst`: explicit dimensional constant
  $C(d) = \max(1, 4 e^2 d^2) > 0$.
* `Matrix.PosDef.inv_add_mul_inv_le_sub_inv`: Bellman inverse-defect Loewner inequality
  $(B + D)^{-1} D (B + D)^{-1} \le B^{-1} - (B + D)^{-1}$.
* `Matrix.PosDef.inner_avg_inv_le`: Kiefer's midpoint joint convexity of
  $(M, v) \mapsto \langle v, M^{-1} v \rangle$.
* `MeasureTheory.dyadic_step_defect_le`: one-step dyadic Bellman supermartingale inequality.
* `MeasureTheory.volume_real_mul_inner_setAverage_inv_le`,
  `MeasureTheory.length_mul_inner_setAverage_inv_le`: matrix-weighted Jensen / $L^2_W$ projection
  inequalities.
* `MeasureTheory.DyadicInterval.forestRoots`,
  `MeasureTheory.DyadicInterval.forestRoots_decomposition`: finite dyadic forest root
  decomposition.
* `MeasureTheory.DyadicInterval.stoppingChildren`,
  `MeasureTheory.DyadicInterval.stoppingChildren_decomposition`: inclusion-maximal stopping-time
  children decomposition.
* `MeasureTheory.finset_carleson_embedding_le`: finite-`Finset` matrix Carleson inequality.
* `MeasureTheory.finset_carleson_embedding_fin_two_witness`: nontrivial `Fin 2` witness and
  sharpness check.
-/

@[expose] public section

open MeasureTheory Set Filter
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal Polynomial RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Dimensional Constant and Matrix Quadratic-Over-Linear Helpers -/

section MatrixHelpers

/-- Explicit positive dimensional constant $C(d) = \max(1, 4 e^2 d^2)$ in the Culiuc--Treil
matrix-weighted Carleson embedding theorem and Petermichl--Pott--Reguera maximal theorem. -/
noncomputable def matrixCarlesonDimConst (d : ℕ) : ℝ :=
  max 1 (4 * Real.exp 2 * (d : ℝ) ^ 2)

theorem matrixCarlesonDimConst_def (d : ℕ) :
    matrixCarlesonDimConst d = max 1 (4 * Real.exp 2 * (d : ℝ) ^ 2) := rfl

theorem one_le_matrixCarlesonDimConst (d : ℕ) : 1 ≤ matrixCarlesonDimConst d :=
  le_max_left _ _

theorem matrixCarlesonDimConst_pos (d : ℕ) : 0 < matrixCarlesonDimConst d :=
  zero_lt_one.trans_le (one_le_matrixCarlesonDimConst d)

theorem four_mul_exp_sq_mul_sq_le_matrixCarlesonDimConst (d : ℕ) :
    4 * Real.exp 2 * (d : ℝ) ^ 2 ≤ matrixCarlesonDimConst d :=
  le_max_right _ _

private lemma smul_le_smul_of_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)

private lemma smul_le_smul_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hM : M.PosSemidef) : c₁ • M ≤ c₂ • M :=
  Matrix.le_iff.mpr (sub_smul c₂ c₁ M ▸ hM.smul (sub_nonneg.mpr hc))

/-- Bellman inverse-defect Loewner inequality: for symmetric positive-definite `B` and symmetric
positive-semidefinite `D`, `(B + D)⁻¹ * D * (B + D)⁻¹ ≤ B⁻¹ - (B + D)⁻¹`, proved via
`(B + D) * (B⁻¹ - (B + D)⁻¹ - (B + D)⁻¹ * D * (B + D)⁻¹) * (B + D) = D * B⁻¹ * D ≥ 0`. -/
theorem _root_.Matrix.PosDef.inv_add_mul_inv_le_sub_inv {d : ℕ}
    {B D : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (hD : D.PosSemidef) :
    (B + D)⁻¹ * D * (B + D)⁻¹ ≤ B⁻¹ - (B + D)⁻¹ := by
  set M := B + D
  have hM : M.PosDef := hB.add_posSemidef hD
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  have hMM' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hid : M * (B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹) * M = D * B⁻¹ * D := by
    have ht1 : M * M⁻¹ * M = M := by rw [hMM, Matrix.one_mul]
    have ht2 : M * (M⁻¹ * D * M⁻¹) * M = D := by
      calc M * (M⁻¹ * D * M⁻¹) * M = (M * M⁻¹) * D * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hMM, hMM', Matrix.one_mul, Matrix.mul_one]
    have h1 : M * (B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹) * M = M * B⁻¹ * M - M - D := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, ht1, ht2]
    have h2 : M * B⁻¹ * M = B + D + D + D * B⁻¹ * D := by
      dsimp only [M]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hBB, Matrix.one_mul,
        Matrix.one_mul]
      have hDBB : D * B⁻¹ * B = D := by rw [Matrix.mul_assoc, hBB', Matrix.mul_one]
      rw [hDBB]
      abel
    rw [h1, h2]
    dsimp only [M]
    abel
  have hpsd_mid : (D * B⁻¹ * D).PosSemidef := by
    simpa only [hD.isHermitian.eq] using hB.inv.posSemidef.conjTranspose_mul_mul_same D
  have hpsd := hpsd_mid.conjTranspose_mul_mul_same M⁻¹
  rw [hM.inv.isHermitian.eq, ← hid] at hpsd
  have hsimp : M⁻¹ * (M * (B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹) * M) * M⁻¹ =
      B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹ := by
    calc M⁻¹ * (M * (B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹) * M) * M⁻¹
        = (M⁻¹ * M) * (B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹) * (M * M⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = B⁻¹ - M⁻¹ - M⁻¹ * D * M⁻¹ := by rw [hMM', hMM, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp] at hpsd
  rwa [Matrix.le_iff]

/-- Kiefer's midpoint joint convexity of the Euclidean quadratic-over-linear form
`(M, v) ↦ ⟪v, M⁻¹ v⟫` for symmetric positive-definite matrices `M₁, M₂`. -/
theorem _root_.Matrix.PosDef.inner_avg_inv_le {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪(2 : ℝ)⁻¹ • (v₁ + v₂),
      ((2 : ℝ)⁻¹ • (M₁ + M₂))⁻¹.toEuclideanLin ((2 : ℝ)⁻¹ • (v₁ + v₂))⟫_ℝ ≤
      (2 : ℝ)⁻¹ * ⟪v₁, M₁⁻¹.toEuclideanLin v₁⟫_ℝ +
        (2 : ℝ)⁻¹ * ⟪v₂, M₂⁻¹.toEuclideanLin v₂⟫_ℝ := by
  let X : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin 1) ℝ :=
    fun v ↦ Matrix.of fun i _ ↦ v i
  have hX_add : (1 - (2 : ℝ)⁻¹) • X v₁ + (2 : ℝ)⁻¹ • X v₂ = X ((2 : ℝ)⁻¹ • (v₁ + v₂)) := by
    ext i j
    simp only [X, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hM_add : (1 - (2 : ℝ)⁻¹) • M₁ + (2 : ℝ)⁻¹ • M₂ = (2 : ℝ)⁻¹ • (M₁ + M₂) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hq := (Matrix.quadOverLin_one_sub_smul_add_smul_le (X v₁) (X v₂) hM₁ hM₂
    (t := (2 : ℝ)⁻¹) ⟨by norm_num, by norm_num⟩).2
  rw [hX_add, hM_add] at hq
  have hentry (v : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ) :
      Matrix.quadOverLin (X v) M 0 0 = ⟪v, M⁻¹.toEuclideanLin v⟫_ℝ := by
    have h1 : ⟪v, M⁻¹.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M⁻¹ *ᵥ v.ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M⁻¹ v v
    rw [h1]
    simp only [Matrix.quadOverLin_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, X, Matrix.of_apply, dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiag := (Matrix.le_iff.mp hq).diag_nonneg (i := (0 : Fin 1))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hentry] at hdiag
  linarith

/-- One-step dyadic supermartingale Bellman inequality for `M_I = (M_l + M_r) / 2 + (s / len) A`:
`s * ‖A^{1/2} M_I⁻¹ v_I‖^2 ≤ (len / 2) ⟪v_l, M_l⁻¹ v_l⟫ + (len / 2) ⟪v_r, M_r⁻¹ v_r⟫
  - len ⟪v_I, M_I⁻¹ v_I⟫`. -/
theorem dyadic_step_defect_le {d : ℕ} {M_l M_r A : Matrix (Fin d) (Fin d) ℝ}
    (hMl : M_l.PosDef) (hMr : M_r.PosDef) (hA : A.PosSemidef) {s len : ℝ} (hs : 0 ≤ s)
    (hlen : 0 < len) (v_l v_r : EuclideanSpace ℝ (Fin d)) :
    let M_bar := (2 : ℝ)⁻¹ • (M_l + M_r)
    let M_I := M_bar + (s * len⁻¹) • A
    let v_I := (2 : ℝ)⁻¹ • (v_l + v_r)
    s * Matrix.weightedNorm A (M_I⁻¹.toEuclideanLin v_I) ^ 2 ≤
      (len / 2) * ⟪v_l, M_l⁻¹.toEuclideanLin v_l⟫_ℝ +
        (len / 2) * ⟪v_r, M_r⁻¹.toEuclideanLin v_r⟫_ℝ -
        len * ⟪v_I, M_I⁻¹.toEuclideanLin v_I⟫_ℝ := by
  intro M_bar M_I v_I
  have hMbar : M_bar.PosDef := (hMl.add hMr).smul (by norm_num)
  set D := (s * len⁻¹) • A
  have hD : D.PosSemidef := hA.smul (mul_nonneg hs (inv_nonneg.mpr hlen.le))
  have hMI : M_I.PosDef := hMbar.add_posSemidef hD
  have hinv_le := hMbar.inv_add_mul_inv_le_sub_inv hD
  have hquad := (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (by simpa only [hMI.inv.isHermitian.eq] using
      (hD.conjTranspose_mul_mul_same M_I⁻¹).isHermitian)
    (hMbar.inv.isHermitian.sub hMI.inv.isHermitian)).mp hinv_le v_I
  have hLHS : ⟪v_I, (M_I⁻¹ * D * M_I⁻¹).toEuclideanLin v_I⟫_ℝ =
      (s * len⁻¹) * Matrix.weightedNorm A (M_I⁻¹.toEuclideanLin v_I) ^ 2 := by
    rw [← Matrix.weightedNorm_sq_of_posSemidef
      (by simpa only [hMI.inv.isHermitian.eq] using hD.conjTranspose_mul_mul_same M_I⁻¹),
      Matrix.weightedNorm_sq_mul_mul_of_isHermitian hMI.inv.isHermitian,
      Matrix.weightedNorm_sq_smul_matrix (mul_nonneg hs (inv_nonneg.mpr hlen.le))]
  rw [hLHS, map_sub, LinearMap.sub_apply, inner_sub_right] at hquad
  have hmid : ⟪v_I, M_bar⁻¹.toEuclideanLin v_I⟫_ℝ ≤
      (2 : ℝ)⁻¹ * ⟪v_l, M_l⁻¹.toEuclideanLin v_l⟫_ℝ +
        (2 : ℝ)⁻¹ * ⟪v_r, M_r⁻¹.toEuclideanLin v_r⟫_ℝ :=
    hMl.inner_avg_inv_le hMr v_l v_r
  have hmul1 := mul_le_mul_of_nonneg_left hquad hlen.le
  have hmul2 := mul_le_mul_of_nonneg_left hmid hlen.le
  have hcancel : len * ((s * len⁻¹) * Matrix.weightedNorm A (M_I⁻¹.toEuclideanLin v_I) ^ 2) =
      s * Matrix.weightedNorm A (M_I⁻¹.toEuclideanLin v_I) ^ 2 := by
    field_simp [hlen.ne']
  linarith

/-- Matrix-weighted Jensen / $L^2_W(s)$ projection inequality on any measurable set `s ⊆ ℝ` of
positive finite Lebesgue measure:
`volume.real s * ⟪⟨W f⟩_s, ⟨W⟩_s⁻¹ ⟨W f⟩_s⟫ ≤ ∫_s ‖W(x)^{1/2} f(x)‖^2 dx`. -/
theorem volume_real_mul_inner_setAverage_inv_le {d : ℕ} {s : Set ℝ}
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hs : MeasurableSet s) (hW : IsMatrixWeightOn s W) (hf : MemMatrixWeightedL2On s W f)
    (hpos : 0 < volume s) (hfin : volume s ≠ ⊤) :
    ENNReal.ofReal (volume.real s * ⟪⨍ x in s, (W x).toEuclideanLin (f x) ∂volume,
      (⨍ x in s, W x ∂volume)⁻¹.toEuclideanLin
        (⨍ x in s, (W x).toEuclideanLin (f x) ∂volume)⟫_ℝ) ≤
      matrixWeightedL2ENormSqOn s W f := by
  have hlen_pos : 0 < volume.real s := ENNReal.toReal_pos hpos.ne' hfin
  have hWf_int := hW.integrableOn_toEuclideanLin_of_memMatrixWeightedL2On hf
  set Ws := ⨍ x in s, W x ∂volume
  set vs := ⨍ x in s, (W x).toEuclideanLin (f x) ∂volume
  set u := Ws⁻¹.toEuclideanLin vs
  have hWs_pd : Ws.PosDef := Matrix.posDef_setAverage hW.2.1 hpos hfin hW.2.2
  have hW_u : Ws.toEuclideanLin u = vs := by
    dsimp only [u]
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hWs_pd.det_pos.ne']
  have hu_inner : ⟪vs, Ws⁻¹.toEuclideanLin vs⟫_ℝ = ⟪u, Ws.toEuclideanLin u⟫_ℝ := by
    rw [hW_u, real_inner_comm]
  have hw_meas : Measurable fun x ↦ Matrix.weightedNorm (W x) (f x) ^ 2 :=
    (Matrix.measurable_weightedNorm hW.1 hf.1).pow_const 2
  have hw_int : IntegrableOn (fun x ↦ Matrix.weightedNorm (W x) (f x) ^ 2) s volume :=
    ⟨hw_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hf.2⟩
  let L_inner : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ u
  have hcross_int : IntegrableOn (fun x ↦ ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ) s volume :=
    L_inner.integrable_comp hWf_int
  have hconst_int : IntegrableOn (fun x ↦ ⟪u, (W x).toEuclideanLin u⟫_ℝ) s volume := by
    let Lu : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ⟪u, M.toEuclideanLin u⟫_ℝ
        map_add' := fun _ _ ↦ by simp [inner_add_right]
        map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    exact Lu.integrable_comp hW.2.1
  have hdiff_nn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ Matrix.weightedNorm (W x) (f x) ^ 2 -
      2 * ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ + ⟪u, (W x).toEuclideanLin u⟫_ℝ :=
    (ae_restrict_mem hs).mono fun x hxs ↦ by
      have hpsd := (hW.2.2 x hxs).posSemidef
      have h0 : 0 ≤ ⟪f x - u, (W x).toEuclideanLin (f x - u)⟫_ℝ := by
        rw [← Matrix.weightedNorm_sq_of_posSemidef hpsd]
        exact sq_nonneg _
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ← Matrix.weightedNorm_sq_of_posSemidef hpsd (f x),
        Matrix.inner_toEuclideanLin_comm hpsd.isHermitian (f x) u,
        real_inner_comm u ((W x).toEuclideanLin (f x))] at h0
      linarith
  have hint_nn := integral_nonneg_of_ae hdiff_nn
  have hint_split : ∫ x in s, (Matrix.weightedNorm (W x) (f x) ^ 2 -
      2 * ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ + ⟪u, (W x).toEuclideanLin u⟫_ℝ) ∂volume =
      (∫ x in s, Matrix.weightedNorm (W x) (f x) ^ 2 ∂volume) -
        2 * (∫ x in s, ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ ∂volume) +
        ∫ x in s, ⟪u, (W x).toEuclideanLin u⟫_ℝ ∂volume := by
    have h1 := integral_add (μ := volume.restrict s)
      (hw_int.sub (hcross_int.const_mul 2)) hconst_int
    have h2 := integral_sub (μ := volume.restrict s) hw_int (hcross_int.const_mul 2)
    have h3 : ∫ x in s, 2 * ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ ∂volume =
        2 * ∫ x in s, ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ ∂volume := integral_const_mul _ _
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, h3]
  rw [hint_split] at hint_nn
  have hcross_eq : ∫ x in s, ⟪u, (W x).toEuclideanLin (f x)⟫_ℝ ∂volume =
      volume.real s * ⟪u, vs⟫_ℝ := by
    change ∫ x in s, L_inner ((W x).toEuclideanLin (f x)) ∂volume = _
    rw [L_inner.integral_comp_comm hWf_int]
    change ⟪u, ∫ x in s, (W x).toEuclideanLin (f x) ∂volume⟫_ℝ = _
    have hvs_eq : ∫ x in s, (W x).toEuclideanLin (f x) ∂volume = volume.real s • vs := by
      dsimp only [vs]
      rw [setAverage_eq, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
    rw [hvs_eq, inner_smul_right]
  have hconst_eq : ∫ x in s, ⟪u, (W x).toEuclideanLin u⟫_ℝ ∂volume =
      volume.real s * ⟪u, Ws.toEuclideanLin u⟫_ℝ := by
    rw [← Matrix.inner_setIntegral_toEuclideanLin hW.2.1]
    have hWs_eq : ∫ x in s, W x ∂volume = volume.real s • Ws := by
      dsimp only [Ws]
      rw [setAverage_eq, smul_smul, mul_inv_cancel₀ hlen_pos.ne', one_smul]
    rw [hWs_eq, map_smul, LinearMap.smul_apply, inner_smul_right]
  rw [hcross_eq, hconst_eq, ← hW_u] at hint_nn
  have hle_real : volume.real s * ⟪vs, Ws⁻¹.toEuclideanLin vs⟫_ℝ ≤
      ∫ x in s, Matrix.weightedNorm (W x) (f x) ^ 2 ∂volume := by
    rw [hu_inner]; linarith
  rw [matrixWeightedL2ENormSqOn_def,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Specialization of `volume_real_mul_inner_setAverage_inv_le` to a dyadic interval
`J : DyadicInterval` for a global matrix weight `W` and `f ∈ L^2_W(ℝ)`. -/
theorem length_mul_inner_setAverage_inv_le {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f)
    (J : DyadicInterval) :
    ENNReal.ofReal (J.length * ⟪⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume,
      (⨍ x in J.toSet, W x ∂volume)⁻¹.toEuclideanLin
        (⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume)⟫_ℝ) ≤
      matrixWeightedL2ENormSqOn J.toSet W f := by
  simpa only [J.volume_real_toSet] using
    volume_real_mul_inner_setAverage_inv_le J.measurableSet_toSet
      (hW.isMatrixWeightOn_dyadicInterval J) (hf.memMatrixWeightedL2On J.toSet)
      J.volume_toSet_pos J.volume_toSet_ne_top

end MatrixHelpers

/-! ### Section 2: Finite Dyadic Forest and Stopping-Time Children Decompositions -/

namespace DyadicInterval

/-- Generation-`L_min` root intervals of a nonempty finite dyadic family `F`, where
`L_min = F.inf' hF DyadicInterval.level`. -/
noncomputable def forestRoots (F : Finset DyadicInterval) (hF : F.Nonempty) :
    Finset DyadicInterval :=
  F.image fun I ↦ containing (F.inf' hF level) I.leftEndpoint

theorem forestRoots_def (F : Finset DyadicInterval) (hF : F.Nonempty) :
    forestRoots F hF = F.image fun I ↦ containing (F.inf' hF level) I.leftEndpoint := rfl

/-- Finite dyadic forest decomposition: the generation-`L_min` ancestors `forestRoots F hF` are
pairwise disjoint, every `I ∈ F` satisfies `L_min ≤ I.level ≤ L_max` and lies in a unique root
`R ∈ forestRoots F hF`, and `F` partitions into disjoint root fibers. -/
theorem forestRoots_decomposition {F : Finset DyadicInterval} (hF : F.Nonempty) :
    (∀ R ∈ forestRoots F hF, R.level = F.inf' hF level) ∧
      Set.PairwiseDisjoint (forestRoots F hF : Set DyadicInterval) toSet ∧
      (∀ I ∈ F, F.inf' hF level ≤ I.level ∧ I.level ≤ F.sup' hF level ∧
        ∃! R, R ∈ forestRoots F hF ∧ I.toSet ⊆ R.toSet) ∧
      F = (forestRoots F hF).biUnion (fun R ↦ F.filter fun I ↦ I.toSet ⊆ R.toSet) ∧
      Set.PairwiseDisjoint (forestRoots F hF : Set DyadicInterval)
        (fun R ↦ F.filter fun I ↦ I.toSet ⊆ R.toSet) := by
  set L_min : ℤ := F.inf' hF level
  have hlev : ∀ R ∈ forestRoots F hF, R.level = L_min := fun R hR ↦ by
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hR; simp [L_min]
  have hdisj : Set.PairwiseDisjoint (forestRoots F hF : Set DyadicInterval) toSet :=
    fun R₁ hR₁ R₂ hR₂ hne ↦ disjoint_of_level_eq_ne ((hlev R₁ hR₁).trans (hlev R₂ hR₂).symm) hne
  have huniq : ∀ I ∈ F, L_min ≤ I.level ∧ I.level ≤ F.sup' hF level ∧
      ∃! R, R ∈ forestRoots F hF ∧ I.toSet ⊆ R.toSet := fun I hIF ↦ by
    have hlo : L_min ≤ I.level := Finset.inf'_le level hIF
    have hhi : I.level ≤ F.sup' hF level := Finset.le_sup' level hIF
    let R₀ := containing L_min I.leftEndpoint
    have hR₀_mem : R₀ ∈ forestRoots F hF := Finset.mem_image.mpr ⟨I, hIF, rfl⟩
    have hR₀_sub : I.toSet ⊆ R₀.toSet := by
      have hR₀_lev : R₀.level ≤ I.level := by simpa [R₀] using hlo
      rcases dyadicInterval1D_subset_or_disjoint hR₀_lev with hsub | hd
      · exact hsub
      · exfalso
        exact Set.disjoint_left.mp hd
          (mem_toSet.mpr ⟨le_rfl, I.leftEndpoint_lt_rightEndpoint⟩)
          (mem_containing L_min I.leftEndpoint)
    refine ⟨hlo, hhi, R₀, ⟨hR₀_mem, hR₀_sub⟩, fun R' ⟨hR'm, hR'sub⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := I.nonempty_toSet
    exact Set.disjoint_left.mp (hdisj hR'm hR₀_mem hne) (hR'sub hx) (hR₀_sub hx)
  have hbiUnion : F = (forestRoots F hF).biUnion (fun R ↦ F.filter fun I ↦ I.toSet ⊆ R.toSet) := by
    ext I; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hIF ↦ let ⟨R, ⟨hRm, hsub⟩, _⟩ := (huniq I hIF).2.2; ⟨R, hRm, hIF, hsub⟩,
      fun ⟨_, _, hIF, _⟩ ↦ hIF⟩
  have hdisj_F : Set.PairwiseDisjoint (forestRoots F hF : Set DyadicInterval)
      (fun R ↦ F.filter fun I ↦ I.toSet ⊆ R.toSet) :=
    fun R₁ hR₁ R₂ hR₂ hne ↦ Finset.disjoint_left.mpr fun I h₁ h₂ ↦ by
      obtain ⟨x, hx⟩ := I.nonempty_toSet
      exact Set.disjoint_left.mp (hdisj hR₁ hR₂ hne)
        ((Finset.mem_filter.mp h₁).2 hx) ((Finset.mem_filter.mp h₂).2 hx)
  exact ⟨hlev, hdisj, huniq, hbiUnion, hdisj_F⟩

/-- Inclusion-maximal elements (stopping-time children) of a finite collection `S` of dyadic
intervals. -/
def stoppingChildren (S : Finset DyadicInterval) : Finset DyadicInterval :=
  S.filter fun I ↦ ∀ K ∈ S, I.toSet ⊆ K.toSet → K = I

@[simp, grind =] theorem mem_stoppingChildren {S : Finset DyadicInterval} {I : DyadicInterval} :
    I ∈ stoppingChildren S ↔ I ∈ S ∧ ∀ K ∈ S, I.toSet ⊆ K.toSet → K = I :=
  Finset.mem_filter

/-- Stopping-time children decomposition: for any `J : DyadicInterval` and finite collection
`S` of proper dyadic subintervals of `J`, `stoppingChildren S` consists of pairwise-disjoint
proper subintervals of `J` whose union equals `⋃ I ∈ S, I.toSet`. -/
theorem stoppingChildren_decomposition {J : DyadicInterval} {S : Finset DyadicInterval}
    (hS : ∀ I ∈ S, I.toSet ⊂ J.toSet) :
    stoppingChildren S ⊆ S ∧
      (∀ I ∈ stoppingChildren S, I.toSet ⊂ J.toSet) ∧
      Set.PairwiseDisjoint (stoppingChildren S : Set DyadicInterval) toSet ∧
      (⋃ I ∈ stoppingChildren S, I.toSet) = ⋃ I ∈ S, I.toSet := by
  have hsub : stoppingChildren S ⊆ S := Finset.filter_subset _ _
  have hssub : ∀ I ∈ stoppingChildren S, I.toSet ⊂ J.toSet := fun I hI ↦ hS I (hsub hI)
  have hdisj : Set.PairwiseDisjoint (stoppingChildren S : Set DyadicInterval) toSet :=
    fun I₁ h₁ I₂ h₂ hne ↦ by
      rcases subset_or_disjoint I₁ I₂ with h12 | h21 | hd
      · exact (hne ((mem_stoppingChildren.mp h₁).2 I₂ (hsub h₂) h12).symm).elim
      · exact (hne ((mem_stoppingChildren.mp h₂).2 I₁ (hsub h₁) h21)).elim
      · exact hd
  refine ⟨hsub, hssub, hdisj, ?_⟩
  ext x; simp only [Set.mem_iUnion₂]
  refine ⟨fun ⟨I, hI, hxI⟩ ↦ ⟨I, hsub hI, hxI⟩, fun ⟨I₁, hI₁S, hxI₁⟩ ↦ ?_⟩
  let A := S.filter fun K ↦ I₁.toSet ⊆ K.toSet
  have hAne : A.Nonempty := ⟨I₁, Finset.mem_filter.mpr ⟨hI₁S, Subset.rfl⟩⟩
  obtain ⟨I₀, hI₀A, hmin⟩ := Finset.exists_min_image A level hAne
  obtain ⟨hI₀S, hI₁_sub_I₀⟩ := Finset.mem_filter.mp hI₀A
  refine ⟨I₀, mem_stoppingChildren.mpr ⟨hI₀S, fun K hKS hI₀K ↦ ?_⟩, hI₁_sub_I₀ hxI₁⟩
  have hle₁ := hmin K (Finset.mem_filter.mpr ⟨hKS, hI₁_sub_I₀.trans hI₀K⟩)
  have hle₂ := level_le_of_subset hI₀K
  by_contra hne
  obtain ⟨y, hy⟩ := I₀.nonempty_toSet
  exact Set.disjoint_left.mp (disjoint_of_level_eq_ne (le_antisymm hle₂ hle₁) hne) (hI₀K hy) hy

end DyadicInterval

/-! ### Section 3: Dyadic Tree Telescoping and Cofactor Polynomial Reduction -/

section TreeTelescoping

/-- Dyadic subintervals of `K : DyadicInterval` with level in `[K.level, L]`. -/
private def dyadicTreeFinset (K : DyadicInterval) (L : ℤ) : Finset DyadicInterval :=
  if K.level ≤ L then
    (Finset.Icc K.level L).biUnion (DyadicInterval.subLevelFinset K)
  else ∅

private lemma mem_dyadicTreeFinset {K I : DyadicInterval} {L : ℤ} :
    I ∈ dyadicTreeFinset K L ↔ I.level ≤ L ∧ I.toSet ⊆ K.toSet := by
  by_cases hKL : K.level ≤ L
  · simp only [dyadicTreeFinset, hKL, ↓reduceIte, Finset.mem_biUnion, Finset.mem_Icc,
      DyadicInterval.mem_subLevelFinset]
    exact ⟨fun ⟨ℓ, ⟨_, hℓL⟩, hEq, hsub⟩ ↦ ⟨hEq ▸ hℓL, hsub⟩,
      fun ⟨hIL, hsub⟩ ↦ ⟨I.level, ⟨DyadicInterval.level_le_of_subset hsub, hIL⟩, rfl, hsub⟩⟩
  · simp only [dyadicTreeFinset, hKL, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hIL hsub
    exact hKL ((DyadicInterval.level_le_of_subset hsub).trans hIL)

/-- If a dyadic interval `J ⊆ I` is strictly smaller (`J ≠ I`), then `J ⊆ I.leftChild` or
`J ⊆ I.rightChild`. -/
private lemma dyadicInterval_subset_child_of_ne {I J : DyadicInterval}
    (hJI : J.toSet ⊆ I.toSet) (hne : J ≠ I) :
    J.toSet ⊆ I.leftChild.toSet ∨ J.toSet ⊆ I.rightChild.toSet := by
  have hlev_lt : I.level < J.level :=
    lt_of_le_of_ne (DyadicInterval.level_le_of_subset hJI) fun hEq ↦ hne <| by
      by_contra hJneI
      obtain ⟨x, hx⟩ := J.nonempty_toSet
      exact Set.disjoint_left.mp (DyadicInterval.disjoint_of_level_eq_ne hEq.symm hJneI) hx (hJI hx)
  have hL_lev : I.leftChild.level ≤ J.level := by simp; omega
  have hR_lev : I.rightChild.level ≤ J.level := by simp; omega
  rcases dyadicInterval1D_subset_or_disjoint hL_lev with hL | hdisjL
  · exact Or.inl hL
  · rcases dyadicInterval1D_subset_or_disjoint hR_lev with hR | hdisjR
    · exact Or.inr hR
    · exfalso
      obtain ⟨x, hx⟩ := J.nonempty_toSet
      rcases (I.toSet_eq_leftChild_union_rightChild ▸ hJI hx) with hxL | hxR
      exacts [Set.disjoint_left.mp hdisjL hx hxL, Set.disjoint_left.mp hdisjR hx hxR]

private lemma dyadicTreeFinset_add_zero (K : DyadicInterval) :
    dyadicTreeFinset K (K.level + (0 : ℕ)) = {K} := by
  ext I; rw [mem_dyadicTreeFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hlev, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨by simp, Subset.rfl⟩⟩
  have hEq : I.level = K.level := le_antisymm (by simpa using hlev)
    (DyadicInterval.level_le_of_subset hsub)
  by_contra hne; obtain ⟨x, hx⟩ := I.nonempty_toSet
  exact Set.disjoint_left.mp (DyadicInterval.disjoint_of_level_eq_ne hEq hne) hx (hsub hx)

private lemma subLevelFinset_add_one (K : DyadicInterval) :
    DyadicInterval.subLevelFinset K (K.level + (1 : ℕ)) = {K.leftChild, K.rightChild} := by
  ext J; rw [DyadicInterval.mem_subLevelFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlev, hsub⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp [K.leftChild_toSet_subset,
    K.rightChild_toSet_subset]⟩
  by_contra hnot; push Not at hnot; obtain ⟨x, hx⟩ := J.nonempty_toSet
  rcases (K.toSet_eq_leftChild_union_rightChild ▸ hsub hx) with hxL | hxR
  exacts [Set.disjoint_left.mp
      (DyadicInterval.disjoint_of_level_eq_ne (by simp [hlev]) hnot.1) hx hxL,
    Set.disjoint_left.mp
      (DyadicInterval.disjoint_of_level_eq_ne (by simp [hlev]) hnot.2) hx hxR]

private lemma dyadicTreeFinset_add_succ (K : DyadicInterval) (m : ℕ) :
    dyadicTreeFinset K (K.level + ((m + 1 : ℕ) : ℤ)) =
      insert K (dyadicTreeFinset K.leftChild (K.leftChild.level + (m : ℤ)) ∪
        dyadicTreeFinset K.rightChild (K.rightChild.level + (m : ℤ))) := by
  ext I; rw [mem_dyadicTreeFinset, Finset.mem_insert, Finset.mem_union, mem_dyadicTreeFinset,
    mem_dyadicTreeFinset]
  simp only [DyadicInterval.leftChild_level, DyadicInterval.rightChild_level]
  constructor
  · rintro ⟨hlev, hsub⟩
    by_cases hIK : I = K
    · exact Or.inl hIK
    · right; have hlev' : I.level ≤ K.level + 1 + (m : ℤ) := by push_cast at hlev; omega
      exact (dyadicInterval_subset_child_of_ne hsub hIK).elim
        (fun hL ↦ Or.inl ⟨hlev', hL⟩) (fun hR ↦ Or.inr ⟨hlev', hR⟩)
  · rintro (rfl | ⟨hlev, hL⟩ | ⟨hlev, hR⟩)
    · exact ⟨by omega, Subset.rfl⟩
    · exact ⟨by push_cast; omega, hL.trans K.leftChild_toSet_subset⟩
    · exact ⟨by push_cast; omega, hR.trans K.rightChild_toSet_subset⟩

private lemma subLevelFinset_add_succ (K : DyadicInterval) (m : ℕ) :
    DyadicInterval.subLevelFinset K (K.level + ((m + 1 + 1 : ℕ) : ℤ)) =
      DyadicInterval.subLevelFinset K.leftChild (K.leftChild.level + ((m + 1 : ℕ) : ℤ)) ∪
        DyadicInterval.subLevelFinset K.rightChild (K.rightChild.level + ((m + 1 : ℕ) : ℤ)) := by
  ext J; rw [DyadicInterval.mem_subLevelFinset, Finset.mem_union,
    DyadicInterval.mem_subLevelFinset, DyadicInterval.mem_subLevelFinset]
  simp only [DyadicInterval.leftChild_level, DyadicInterval.rightChild_level]
  constructor
  · rintro ⟨hlev, hsub⟩
    have hne : J ≠ K := fun hEq ↦ by subst hEq; omega
    have hlev' : J.level = K.level + 1 + ((m + 1 : ℕ) : ℤ) := by push_cast at hlev ⊢; omega
    exact (dyadicInterval_subset_child_of_ne hsub hne).elim
      (fun hL ↦ Or.inl ⟨hlev', hL⟩) (fun hR ↦ Or.inr ⟨hlev', hR⟩)
  · rintro (⟨hlev, hL⟩ | ⟨hlev, hR⟩)
    · exact ⟨by push_cast at hlev ⊢; omega, hL.trans K.leftChild_toSet_subset⟩
    · exact ⟨by push_cast at hlev ⊢; omega, hR.trans K.rightChild_toSet_subset⟩

/-- Average identity of a `volume`-integrable function across `I.leftChild` and `I.rightChild`. -/
private lemma setAverage_dyadicInterval_eq_half_children {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {I : DyadicInterval} (hg : IntegrableOn g I.toSet volume) :
    (⨍ x in I.toSet, g x ∂volume) =
      (2 : ℝ)⁻¹ • ((⨍ x in I.leftChild.toSet, g x ∂volume) +
        ⨍ x in I.rightChild.toSet, g x ∂volume) := by
  have hint_union : ∫ x in I.toSet, g x ∂volume =
      (∫ x in I.leftChild.toSet, g x ∂volume) + ∫ x in I.rightChild.toSet, g x ∂volume := by
    conv_lhs => rw [I.toSet_eq_leftChild_union_rightChild]
    exact setIntegral_union I.disjoint_leftChild_rightChild I.rightChild.measurableSet_toSet
      (hg.mono_set I.leftChild_toSet_subset) (hg.mono_set I.rightChild_toSet_subset)
  rw [setAverage_eq, setAverage_eq, setAverage_eq, I.volume_real_toSet,
    I.leftChild.volume_real_toSet, I.rightChild.volume_real_toSet, I.length_leftChild,
    I.length_rightChild, hint_union, smul_add, smul_add, smul_smul, smul_smul]
  have hhalf : (2 : ℝ)⁻¹ * (I.length / 2)⁻¹ = I.length⁻¹ := by
    field_simp [I.length_pos.ne']
  rw [hhalf]

/-- Finite Carleson potential `B_K = |K|⁻¹ ∑_{J ∈ F, J ⊆ K} D_J` associated with a finite set
`F` of dyadic intervals and matrices `D_J`. -/
private noncomputable def finsetCarlesonPotential {d : ℕ} (F : Finset DyadicInterval)
    (D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) (K : DyadicInterval) :
    Matrix (Fin d) (Fin d) ℝ :=
  K.length⁻¹ • ∑ J ∈ F with J.toSet ⊆ K.toSet, D J

private lemma finsetCarlesonPotential_posSemidef {d : ℕ} (F : Finset DyadicInterval)
    {D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} (hD : ∀ J ∈ F, (D J).PosSemidef)
    (K : DyadicInterval) : (finsetCarlesonPotential F D K).PosSemidef := by
  dsimp only [finsetCarlesonPotential]
  refine (Finset.sum_induction D Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero ?_).smul (inv_nonneg.mpr K.length_pos.le)
  intro J hJ
  exact hD J (Finset.mem_filter.mp hJ).1

/-- Supermartingale identity for `finsetCarlesonPotential` across `I.leftChild` and
`I.rightChild`. -/
private lemma finsetCarlesonPotential_split {d : ℕ} (F : Finset DyadicInterval)
    (D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) (I : DyadicInterval) :
    finsetCarlesonPotential F D I =
      (2 : ℝ)⁻¹ • (finsetCarlesonPotential F D I.leftChild +
        finsetCarlesonPotential F D I.rightChild) +
      (if I ∈ F then I.length⁻¹ • D I else 0) := by
  let FI := F.filter fun J ↦ J.toSet ⊆ I.toSet
  let FL := F.filter fun J ↦ J.toSet ⊆ I.leftChild.toSet
  let FR := F.filter fun J ↦ J.toSet ⊆ I.rightChild.toSet
  have hdisj_LR : Disjoint FL FR := Finset.disjoint_left.mpr fun J hL hR ↦ by
    obtain ⟨x, hx⟩ := J.nonempty_toSet
    exact Set.disjoint_left.mp I.disjoint_leftChild_rightChild
      ((Finset.mem_filter.mp hL).2 hx) ((Finset.mem_filter.mp hR).2 hx)
  have hunion_erase : FI.erase I = FL ∪ FR := by
    ext J; simp only [FI, FL, FR, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hJF, hJI⟩
      exact (dyadicInterval_subset_child_of_ne hJI hne).elim (fun hL ↦ Or.inl ⟨hJF, hL⟩)
        (fun hR ↦ Or.inr ⟨hJF, hR⟩)
    · rintro (⟨hJF, hJL⟩ | ⟨hJF, hJR⟩)
      · exact ⟨fun hEq ↦ by subst hEq; have := DyadicInterval.level_le_of_subset hJL; simp at this,
          hJF, hJL.trans I.leftChild_toSet_subset⟩
      · exact ⟨fun hEq ↦ by subst hEq; have := DyadicInterval.level_le_of_subset hJR; simp at this,
          hJF, hJR.trans I.rightChild_toSet_subset⟩
  have hsum_children : (2 : ℝ)⁻¹ • (finsetCarlesonPotential F D I.leftChild +
      finsetCarlesonPotential F D I.rightChild) = I.length⁻¹ • ∑ J ∈ FL ∪ FR, D J := by
    dsimp only [finsetCarlesonPotential]
    rw [I.length_leftChild, I.length_rightChild, smul_add, smul_smul, smul_smul]
    have hhalf : (2 : ℝ)⁻¹ * (I.length / 2)⁻¹ = I.length⁻¹ := by field_simp [I.length_pos.ne']
    rw [hhalf, ← smul_add, ← Finset.sum_union hdisj_LR]
  rw [hsum_children, ← hunion_erase]
  dsimp only [finsetCarlesonPotential]
  change I.length⁻¹ • ∑ J ∈ FI, D J =
    I.length⁻¹ • ∑ J ∈ FI.erase I, D J + if I ∈ F then I.length⁻¹ • D I else 0
  by_cases hIF : I ∈ F
  · rw [ite_eq_left hIF, ← Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨hIF, Subset.rfl⟩),
      smul_add]
  · rw [ite_eq_right hIF, Finset.erase_eq_of_notMem fun h ↦ hIF (Finset.mem_filter.mp h).1,
      add_zero]

private lemma sum_dyadicTreeFinset_defect_le {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f)
    (F : Finset DyadicInterval) {D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ J ∈ F, (D J).PosSemidef) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) (K : DyadicInterval) :
    let M : DyadicInterval → Matrix (Fin d) (Fin d) ℝ :=
      fun J ↦ (⨍ x in J.toSet, W x ∂volume) + s • finsetCarlesonPotential F D J
    let v : DyadicInterval → EuclideanSpace ℝ (Fin d) :=
      fun J ↦ ⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume
    let φ : DyadicInterval → ℝ := fun J ↦ J.length * ⟪v J, (M J)⁻¹.toEuclideanLin (v J)⟫_ℝ
    s * (∑ I ∈ dyadicTreeFinset K (K.level + (m : ℤ)),
        if I ∈ F then Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2 else 0) ≤
      (∑ J ∈ DyadicInterval.subLevelFinset K (K.level + (m + 1 : ℕ)), φ J) - φ K := by
  intro M v φ
  have hM_pd (J : DyadicInterval) : (M J).PosDef := by
    have hWJ := hW.isMatrixWeightOn_dyadicInterval J
    exact (Matrix.posDef_setAverage hWJ.2.1 J.volume_toSet_pos J.volume_toSet_ne_top
      hWJ.2.2).add_posSemidef ((finsetCarlesonPotential_posSemidef F hD J).smul hs)
  have hroot_defect (J : DyadicInterval) :
      s * (if J ∈ F then Matrix.weightedNorm (D J) ((M J)⁻¹.toEuclideanLin (v J)) ^ 2 else 0) ≤
        (φ J.leftChild + φ J.rightChild) - φ J := by
    have hv_split : v J = (2 : ℝ)⁻¹ • (v J.leftChild + v J.rightChild) :=
      setAverage_dyadicInterval_eq_half_children
        (hW.integrableOn_dyadicInterval_toEuclideanLin hf J)
    have hW_split : (⨍ x in J.toSet, W x ∂volume) =
        (2 : ℝ)⁻¹ • ((⨍ x in J.leftChild.toSet, W x ∂volume) +
          ⨍ x in J.rightChild.toSet, W x ∂volume) :=
      setAverage_dyadicInterval_eq_half_children (hW.isMatrixWeightOn_dyadicInterval J).2.1
    let A_J : Matrix (Fin d) (Fin d) ℝ := if J ∈ F then D J else 0
    have hAJ_psd : A_J.PosSemidef := by
      dsimp only [A_J]; split_ifs with hJF; exacts [hD J hJF, Matrix.PosSemidef.zero]
    have hM_split : M J = (2 : ℝ)⁻¹ • (M J.leftChild + M J.rightChild) +
        (s * J.length⁻¹) • A_J := by
      dsimp only [M, A_J]; rw [hW_split, finsetCarlesonPotential_split F D J]; ext i j
      by_cases hJF : J ∈ F <;>
        simp only [hJF, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] <;> ring
    have hdef := dyadic_step_defect_le (hM_pd J.leftChild) (hM_pd J.rightChild) hAJ_psd hs
      J.length_pos (v J.leftChild) (v J.rightChild)
    dsimp only at hdef; rw [← hM_split, ← hv_split] at hdef
    have hLHS_eq : Matrix.weightedNorm A_J ((M J)⁻¹.toEuclideanLin (v J)) ^ 2 =
        if J ∈ F then Matrix.weightedNorm (D J) ((M J)⁻¹.toEuclideanLin (v J)) ^ 2 else 0 := by
      dsimp only [A_J]; split_ifs <;> simp
    rw [hLHS_eq] at hdef; dsimp only [φ]; rw [J.length_leftChild, J.length_rightChild]; linarith
  induction m generalizing K with
  | zero =>
    have hne_children : K.leftChild ≠ K.rightChild := fun hEq ↦ by
      have := congrArg DyadicInterval.idx hEq; simp at this
    rw [dyadicTreeFinset_add_zero, Finset.sum_singleton, subLevelFinset_add_one,
      Finset.sum_pair hne_children]
    exact hroot_defect K
  | succ m ih =>
    have hnotMem_K : K ∉ dyadicTreeFinset K.leftChild (K.leftChild.level + (m : ℤ)) ∪
        dyadicTreeFinset K.rightChild (K.rightChild.level + (m : ℤ)) := by
      rw [Finset.mem_union, mem_dyadicTreeFinset, mem_dyadicTreeFinset]
      rintro (⟨_, hL⟩ | ⟨_, hR⟩) <;>
        [have := DyadicInterval.level_le_of_subset hL;
         have := DyadicInterval.level_le_of_subset hR] <;> simp at this
    have hdisj_trees : Disjoint
        (dyadicTreeFinset K.leftChild (K.leftChild.level + (m : ℤ)))
        (dyadicTreeFinset K.rightChild (K.rightChild.level + (m : ℤ))) :=
      Finset.disjoint_left.mpr fun I hL hR ↦ by
        obtain ⟨x, hx⟩ := I.nonempty_toSet
        exact Set.disjoint_left.mp K.disjoint_leftChild_rightChild
          ((mem_dyadicTreeFinset.mp hL).2 hx) ((mem_dyadicTreeFinset.mp hR).2 hx)
    have hdisj_leaves : Disjoint
        (DyadicInterval.subLevelFinset K.leftChild (K.leftChild.level + ((m + 1 : ℕ) : ℤ)))
        (DyadicInterval.subLevelFinset K.rightChild
          (K.rightChild.level + ((m + 1 : ℕ) : ℤ))) :=
      Finset.disjoint_left.mpr fun J hL hR ↦ by
        obtain ⟨x, hx⟩ := J.nonempty_toSet
        exact Set.disjoint_left.mp K.disjoint_leftChild_rightChild
          ((DyadicInterval.mem_subLevelFinset.mp hL).2 hx)
          ((DyadicInterval.mem_subLevelFinset.mp hR).2 hx)
    rw [dyadicTreeFinset_add_succ, Finset.sum_insert hnotMem_K, Finset.sum_union hdisj_trees,
      subLevelFinset_add_succ, Finset.sum_union hdisj_leaves]
    linarith [hroot_defect K, ih K.leftChild, ih K.rightChild]

/-- Telescoping dyadic tree bound on a root interval `R` down to level `L`:
if every `I ∈ F` with `I ⊆ R` has `I.level ≤ L`, then for every `s ≥ 0`,
`s * ∑_{I ∈ F, I ⊆ R} ‖D_I^{1/2} M_I(s)⁻¹ ⟨W f⟩_I‖^2 ≤ ∫_R ‖W^{1/2} f‖^2`. -/
private lemma sum_subtree_defect_le {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f)
    (F : Finset DyadicInterval) {R : DyadicInterval}
    {D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ J ∈ F, (D J).PosSemidef) {L : ℤ} (hRL : R.level ≤ L)
    (hF_lev : ∀ I ∈ F, I.toSet ⊆ R.toSet → I.level ≤ L) {s : ℝ} (hs : 0 ≤ s) :
    let M : DyadicInterval → Matrix (Fin d) (Fin d) ℝ :=
      fun K ↦ (⨍ x in K.toSet, W x ∂volume) + s • finsetCarlesonPotential F D K
    let v : DyadicInterval → EuclideanSpace ℝ (Fin d) :=
      fun K ↦ ⨍ x in K.toSet, (W x).toEuclideanLin (f x) ∂volume
    ENNReal.ofReal (s * ∑ I ∈ F with I.toSet ⊆ R.toSet,
        Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2) ≤
      matrixWeightedL2ENormSqOn R.toSet W f := by
  intro M v
  have hM_pd (K : DyadicInterval) : (M K).PosDef := by
    have hWK := hW.isMatrixWeightOn_dyadicInterval K
    exact (Matrix.posDef_setAverage hWK.2.1 K.volume_toSet_pos K.volume_toSet_ne_top
      hWK.2.2).add_posSemidef ((finsetCarlesonPotential_posSemidef F hD K).smul hs)
  set N : ℕ := (L - R.level).toNat
  have hL_eq : L = R.level + (N : ℤ) := by have := Int.toNat_of_nonneg (sub_nonneg.mpr hRL); omega
  let φ : DyadicInterval → ℝ := fun K ↦ K.length * ⟪v K, (M K)⁻¹.toEuclideanLin (v K)⟫_ℝ
  have hφ_nn (K : DyadicInterval) : 0 ≤ φ K := by
    refine mul_nonneg K.length_pos.le ?_
    rw [← Matrix.weightedNorm_sq_of_posSemidef (hM_pd K).inv.posSemidef]; exact sq_nonneg _
  have htreeR := sum_dyadicTreeFinset_defect_le hW hf F hD hs N R
  dsimp only at htreeR
  rw [← hL_eq] at htreeR
  have hsum_eq : (∑ I ∈ F with I.toSet ⊆ R.toSet,
      Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2) =
      ∑ I ∈ dyadicTreeFinset R L,
        if I ∈ F then Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I
    rw [Finset.mem_filter, Finset.mem_filter, mem_dyadicTreeFinset]
    exact ⟨fun ⟨hIF, hsub⟩ ↦ ⟨⟨hF_lev I hIF hsub, hsub⟩, hIF⟩,
      fun ⟨⟨_, hsub⟩, hIF⟩ ↦ ⟨hIF, hsub⟩⟩
  rw [← hsum_eq] at htreeR
  let leaves := DyadicInterval.subLevelFinset R (R.level + ((N + 1 : ℕ) : ℤ))
  have hle_leaves : s * ∑ I ∈ F with I.toSet ⊆ R.toSet,
      Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2 ≤
      ∑ J ∈ leaves, φ J := by
    change _ ≤ (∑ J ∈ leaves, φ J) - φ R at htreeR
    linarith [hφ_nn R]
  have hφ_le_W (J : DyadicInterval) :
      ENNReal.ofReal (φ J) ≤ matrixWeightedL2ENormSqOn J.toSet W f := by
    have hWJ := hW.isMatrixWeightOn_dyadicInterval J
    have hWJ_pd : (⨍ x in J.toSet, W x ∂volume).PosDef :=
      Matrix.posDef_setAverage hWJ.2.1 J.volume_toSet_pos J.volume_toSet_ne_top hWJ.2.2
    have hle_M : (⨍ x in J.toSet, W x ∂volume) ≤ M J := by
      dsimp only [M]
      rw [Matrix.le_iff, add_sub_cancel_left]
      exact (finsetCarlesonPotential_posSemidef F hD J).smul hs
    have hquad_le := (Matrix.le_iff_forall_inner_toEuclideanLin_le
      (hM_pd J).inv.isHermitian hWJ_pd.inv.isHermitian).mp (hWJ_pd.inv_le_inv hle_M) (v J)
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hquad_le J.length_pos.le)).trans
      (length_mul_inner_setAverage_inv_le hW hf J)
  calc ENNReal.ofReal (s * ∑ I ∈ F with I.toSet ⊆ R.toSet,
        Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2)
      ≤ ENNReal.ofReal (∑ J ∈ leaves, φ J) := ENNReal.ofReal_le_ofReal hle_leaves
    _ = ∑ J ∈ leaves, ENNReal.ofReal (φ J) := ENNReal.ofReal_sum_of_nonneg fun J _ ↦ hφ_nn J
    _ ≤ ∑ J ∈ leaves, matrixWeightedL2ENormSqOn J.toSet W f :=
        Finset.sum_le_sum fun J _ ↦ hφ_le_W J
    _ = matrixWeightedL2ENormSqOn (⋃ J ∈ leaves, J.toSet) W f := by
        simp only [matrixWeightedL2ENormSqOn_def]
        exact (lintegral_biUnion_finset
          (DyadicInterval.pairwiseDisjoint_subLevelFinset R _)
          (fun J _ ↦ J.measurableSet_toSet) _).symm
    _ = matrixWeightedL2ENormSqOn R.toSet W f := by
        rw [DyadicInterval.biUnion_subLevelFinset
          (by omega : R.level ≤ R.level + ((N + 1 : ℕ) : ℤ))]

/-- Cofactor polynomial numerator `P_I(s) = ⟪adj(A + s B) v, D (adj(A + s B) v)⟫` in arbitrary
dimension `d : ℕ`. -/
private noncomputable def carlesonCofactorPoly {d : ℕ}
    (A B D : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ[X] :=
  let M : Matrix (Fin d) (Fin d) ℝ[X] :=
    Matrix.of fun i j ↦ Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
  let z : Fin d → ℝ[X] := M.adjugate *ᵥ (fun i ↦ Polynomial.C (v i))
  ∑ i : Fin d, ∑ j : Fin d, Polynomial.C (D i j) * (z i * z j)

private lemma carlesonCofactorPoly_eval_eq {d : ℕ} (A B D : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    let z : EuclideanSpace ℝ (Fin d) := (A + s • B).adjugate.toEuclideanLin v
    (carlesonCofactorPoly A B D v).eval s = ⟪z, D.toEuclideanLin z⟫_ℝ := by
  intro z
  let φ : ℝ[X] →+* ℝ := Polynomial.evalRingHom s
  let M : Matrix (Fin d) (Fin d) ℝ[X] :=
    Matrix.of fun i j ↦ Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
  have hM : M.map φ = A + s • B := by
    ext i j
    simp only [M, φ, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hz_eval : ∀ i : Fin d, φ ((M.adjugate *ᵥ (fun k ↦ Polynomial.C (v k))) i) = z i :=
    fun i ↦ by
      have hmap : φ ((M.adjugate *ᵥ (fun k ↦ Polynomial.C (v k))) i) =
          ((M.adjugate.map φ) *ᵥ (fun k ↦ φ (Polynomial.C (v k)))) i := by
        simp [Matrix.mulVec, dotProduct, map_mul]
      have hadj : M.adjugate.map φ = (M.map φ).adjugate := by
        change (RingHom.mapMatrix φ) M.adjugate = ((RingHom.mapMatrix φ) M).adjugate
        exact RingHom.map_adjugate φ M
      have hv : (fun k ↦ φ (Polynomial.C (v k))) = v.ofLp := by
        ext k; simp [φ]
      rw [hmap, hadj, hM, hv]; rfl
  have hP : (carlesonCofactorPoly A B D v).eval s =
      ∑ i : Fin d, ∑ j : Fin d, D i j * (z i * z j) := by
    simp only [carlesonCofactorPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change D i j * (φ ((M.adjugate *ᵥ _) i) * φ ((M.adjugate *ᵥ _) j)) = _
    rw [hz_eval i, hz_eval j]
  have hinner : ⟪z, D.toEuclideanLin z⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, D i j * (z i * z j) := by
    have h1 : ⟪z, D.toEuclideanLin z⟫_ℝ = z.ofLp ⬝ᵥ D *ᵥ z.ofLp := by
      simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM D z z
    rw [h1]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hP, hinner]

private lemma carlesonCofactorPoly_eval_nonneg {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ (carlesonCofactorPoly A B D v).eval s := by
  rw [carlesonCofactorPoly_eval_eq]
  rw [← Matrix.weightedNorm_sq_of_posSemidef hD]
  exact sq_nonneg _

private lemma weightedNorm_sq_inv_eq_cofactorPoly_div_det_sq {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Matrix.weightedNorm D ((A + s • B)⁻¹.toEuclideanLin v) ^ 2 =
      (carlesonCofactorPoly A B D v).eval s / ((A + s • B).det) ^ 2 := by
  let M := A + s • B
  have hlin : M⁻¹.toEuclideanLin v = M.det⁻¹ • (M.adjugate.toEuclideanLin v) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', map_smul, LinearMap.smul_apply]
  change Matrix.weightedNorm D (M⁻¹.toEuclideanLin v) ^ 2 =
    (carlesonCofactorPoly A B D v).eval s / M.det ^ 2
  rw [hlin, Matrix.weightedNorm_smul, mul_pow, sq_abs,
    Matrix.weightedNorm_sq_of_posSemidef hD, carlesonCofactorPoly_eval_eq,
    inv_pow, div_eq_inv_mul]

private lemma finset_carleson_eq_zero_of_testing_zero {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {F : Finset DyadicInterval}
    {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ I ∈ F, (A I).PosSemidef)
    (htest : ∀ K : DyadicInterval,
      K.length⁻¹ • ∑ I ∈ F with I.toSet ⊆ K.toSet,
        (⨍ x in I.toSet, W x ∂volume) * A I * (⨍ x in I.toSet, W x ∂volume) ≤ 0)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∑ I ∈ F,
      ‖(CFC.sqrt (A I)).toEuclideanLin (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2 =
      0 := by
  let avgW : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun I ↦ ⨍ x in I.toSet, W x ∂volume
  have havgW_pd (I : DyadicInterval) : (avgW I).PosDef :=
    let hWI := hW.isMatrixWeightOn_dyadicInterval I
    Matrix.posDef_setAverage hWI.2.1 I.volume_toSet_pos I.volume_toSet_ne_top hWI.2.2
  have hterm_psd (J : DyadicInterval) (hJF : J ∈ F) :
      (avgW J * A J * avgW J).PosSemidef := by
    simpa only [(havgW_pd J).isHermitian.eq] using
      (hA J hJF).conjTranspose_mul_mul_same (avgW J)
  refine Finset.sum_eq_zero fun I hIF ↦ ?_
  have hII : I ∈ F.filter (fun J ↦ J.toSet ⊆ I.toSet) := Finset.mem_filter.mpr ⟨hIF, Subset.rfl⟩
  have hle_sum : avgW I * A I * avgW I ≤ ∑ J ∈ F with J.toSet ⊆ I.toSet, avgW J * A J * avgW J := by
    rw [← Finset.add_sum_erase _ _ hII, Matrix.le_iff, add_sub_cancel_left]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun J hJ ↦
        hterm_psd J (Finset.mem_filter.mp (Finset.mem_of_mem_erase hJ)).1
  have hle0 : avgW I * A I * avgW I ≤ 0 := by
    have hsmul := smul_le_smul_of_nonneg I.length_pos.le (htest I)
    rw [smul_smul, mul_inv_cancel₀ I.length_pos.ne', one_smul, smul_zero] at hsmul
    exact hle_sum.trans hsmul
  refine le_antisymm ?_ (sq_nonneg _)
  rw [← Matrix.weightedNorm_eq_norm_sqrt (hA I hIF),
    ← Matrix.weightedNorm_sq_mul_mul_inv (havgW_pd I),
    Matrix.weightedNorm_sq_of_posSemidef (hterm_psd I hIF)]
  simpa using (Matrix.le_iff_forall_inner_toEuclideanLin_le
    (hterm_psd I hIF).isHermitian Matrix.PosSemidef.zero.isHermitian).mp hle0 _

private lemma finset_carleson_global_apriori {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hW : IsMatrixWeight W) (hf : MemMatrixWeightedL2 W f)
    {F : Finset DyadicInterval} (hF : F.Nonempty)
    {D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} (hD : ∀ J, (D J).PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) :
    let M : DyadicInterval → Matrix (Fin d) (Fin d) ℝ :=
      fun K ↦ (⨍ x in K.toSet, W x ∂volume) + s • finsetCarlesonPotential F D K
    let v : DyadicInterval → EuclideanSpace ℝ (Fin d) :=
      fun K ↦ ⨍ x in K.toSet, (W x).toEuclideanLin (f x) ∂volume
    s * ∑ I ∈ F, Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2 ≤
      (matrixWeightedL2ENormSq W f).toReal := by
  intro M v
  obtain ⟨hlev, hdisj, _, hbiUnion, hdisj_F⟩ := DyadicInterval.forestRoots_decomposition hF
  let roots := DyadicInterval.forestRoots F hF
  let L_max := F.sup' hF DyadicInterval.level
  obtain ⟨I₀, hI₀⟩ := hF
  have hRL_max {R : DyadicInterval} (hR : R ∈ roots) : R.level ≤ L_max := by
    rw [hlev R hR]
    exact (Finset.inf'_le DyadicInterval.level hI₀).trans (Finset.le_sup' DyadicInterval.level hI₀)
  have henn : ENNReal.ofReal
      (s * ∑ I ∈ F, Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2) ≤
      matrixWeightedL2ENormSq W f := by
    conv_lhs => rw [hbiUnion, Finset.sum_biUnion hdisj_F, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ ↦
      mul_nonneg hs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ R ∈ roots, ENNReal.ofReal (s * ∑ I ∈ F with I.toSet ⊆ R.toSet,
          Matrix.weightedNorm (D I) ((M I)⁻¹.toEuclideanLin (v I)) ^ 2)
        ≤ ∑ R ∈ roots, matrixWeightedL2ENormSqOn R.toSet W f :=
          Finset.sum_le_sum fun R hR ↦
            sum_subtree_defect_le hW hf F (R := R) (fun J _ ↦ hD J) (hRL_max hR)
              (fun I hIF _ ↦ Finset.le_sup' DyadicInterval.level hIF) hs
      _ = matrixWeightedL2ENormSqOn (⋃ R ∈ roots, R.toSet) W f := by
          simp only [matrixWeightedL2ENormSqOn_def]
          exact (lintegral_biUnion_finset hdisj (fun R _ ↦ R.measurableSet_toSet) _).symm
      _ ≤ matrixWeightedL2ENormSq W f := by
          rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def,
            matrixWeightedL2ENormSqOn_def, Measure.restrict_univ]
          exact setLIntegral_le_lintegral _ _
  exact (ENNReal.ofReal_le_iff_le_toReal hf.2.ne).mp henn

private lemma cofactorPoly_det_term_le {d : ℕ} {A₀ B D : Matrix (Fin d) (Fin d) ℝ}
    (hA₀ : A₀.PosDef) (hB : B.PosSemidef) (hBA₀ : B ≤ A₀) (hD : D.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    ((A₀.det) ^ 2)⁻¹ * (carlesonCofactorPoly A₀ B D v).eval s ≤
      (1 + s) ^ (2 * d) * Matrix.weightedNorm D ((A₀ + s • B)⁻¹.toEuclideanLin v) ^ 2 := by
  let Ms := A₀ + s • B
  have hMs_le : Ms ≤ (1 + s) • A₀ := by
    dsimp only [Ms]; rw [add_smul, one_smul]
    exact add_le_add_right (smul_le_smul_of_nonneg hs hBA₀) _
  have hMs_pd : Ms.PosDef := hA₀.add_posSemidef (hB.smul hs)
  have hdet_le : Ms.det ≤ (1 + s) ^ d * A₀.det := by
    simpa only [Matrix.det_smul, Fintype.card_fin] using hMs_pd.posSemidef.det_le_det hMs_le
  have hdet_sq_le : (Ms.det) ^ 2 ≤ (1 + s) ^ (2 * d) * (A₀.det) ^ 2 :=
    (pow_le_pow_left₀ hMs_pd.det_pos.le hdet_le 2).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm d 2])
  have hd_pos : 0 < (A₀.det) ^ 2 := sq_pos_of_pos hA₀.det_pos
  have hm_pos : 0 < (Ms.det) ^ 2 := sq_pos_of_pos hMs_pd.det_pos
  have hinv_le : ((A₀.det) ^ 2)⁻¹ ≤ (1 + s) ^ (2 * d) * ((Ms.det) ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hd_pos]
    have hmul := mul_le_mul_of_nonneg_right hdet_sq_le (inv_nonneg.mpr hm_pos.le)
    rw [mul_inv_cancel₀ hm_pos.ne'] at hmul
    linarith
  calc ((A₀.det) ^ 2)⁻¹ * (carlesonCofactorPoly A₀ B D v).eval s
      ≤ ((1 + s) ^ (2 * d) * ((Ms.det) ^ 2)⁻¹) * (carlesonCofactorPoly A₀ B D v).eval s :=
        mul_le_mul_of_nonneg_right hinv_le (carlesonCofactorPoly_eval_nonneg A₀ B hD v s)
    _ = (1 + s) ^ (2 * d) * Matrix.weightedNorm D (Ms⁻¹.toEuclideanLin v) ^ 2 := by
        rw [weightedNorm_sq_inv_eq_cofactorPoly_div_det_sq A₀ B hD v s, div_eq_inv_mul, mul_assoc]

/-- **Finite-`Finset` Culiuc--Treil matrix Carleson inequality** over `DyadicInterval`:
if `|K|⁻¹ ∑_{I ∈ F, I ⊆ K} ⟨W⟩_I A_I ⟨W⟩_I ≤ c₁ ⟨W⟩_K` for all `K ∈ D(ℝ)` (`c₁ ≥ 0`),
then `∑_{I ∈ F} ‖A_I^{1/2} ⟨W f⟩_I‖^2 ≤ 4 e^2 d^2 c₁ ‖f‖_{L^2_W}^2`. -/
theorem finset_carleson_embedding_le {d : ℕ} {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) (F : Finset DyadicInterval)
    {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ I ∈ F, (A I).PosSemidef)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (htest : ∀ K : DyadicInterval,
      K.length⁻¹ • ∑ I ∈ F with I.toSet ⊆ K.toSet,
        (⨍ x in I.toSet, W x ∂volume) * A I * (⨍ x in I.toSet, W x ∂volume) ≤
        c₁ • ⨍ x in K.toSet, W x ∂volume)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : MemMatrixWeightedL2 W f) :
    ENNReal.ofReal (∑ I ∈ F,
      ‖(CFC.sqrt (A I)).toEuclideanLin (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
      ENNReal.ofReal (4 * Real.exp 2 * (d : ℝ) ^ 2 * c₁) * matrixWeightedL2ENormSq W f := by
  by_cases hF_empty : F = ∅
  · subst hF_empty; simp
  have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
  by_cases hc₁0 : c₁ = 0
  · subst hc₁0
    rw [finset_carleson_eq_zero_of_testing_zero hW hA (fun K ↦ by simpa using htest K) f,
      ENNReal.ofReal_zero]
    exact bot_le
  have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
  let avgW : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun I ↦ ⨍ x in I.toSet, W x ∂volume
  let v : DyadicInterval → EuclideanSpace ℝ (Fin d) :=
    fun I ↦ ⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume
  have havgW_pd (I : DyadicInterval) : (avgW I).PosDef :=
    let hWI := hW.isMatrixWeightOn_dyadicInterval I
    Matrix.posDef_setAverage hWI.2.1 I.volume_toSet_pos I.volume_toSet_ne_top hWI.2.2
  let D : DyadicInterval → Matrix (Fin d) (Fin d) ℝ :=
    fun I ↦ if I ∈ F then c₁⁻¹ • (avgW I * A I * avgW I) else 0
  have hD_psd (I : DyadicInterval) : (D I).PosSemidef := by
    dsimp only [D]; split_ifs with hIF
    · refine (?_ : (avgW I * A I * avgW I).PosSemidef).smul (inv_nonneg.mpr hc₁_pos.le)
      simpa only [(havgW_pd I).isHermitian.eq] using (hA I hIF).conjTranspose_mul_mul_same (avgW I)
    · exact Matrix.PosSemidef.zero
  let B : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := finsetCarlesonPotential F D
  have hB_psd (K : DyadicInterval) : (B K).PosSemidef :=
    finsetCarlesonPotential_posSemidef F (fun J _ ↦ hD_psd J) K
  have hB_le (K : DyadicInterval) : B K ≤ avgW K := by
    have ht := smul_le_smul_of_nonneg (inv_nonneg.mpr hc₁_pos.le) (htest K)
    rw [smul_smul (c₁⁻¹) c₁, inv_mul_cancel₀ hc₁_pos.ne', one_smul] at ht
    refine (?_ : B K = c₁⁻¹ • K.length⁻¹ •
      ∑ I ∈ F with I.toSet ⊆ K.toSet, avgW I * A I * avgW I).trans_le ht
    dsimp only [B, finsetCarlesonPotential, D]; rw [smul_comm]; congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun I hI ↦ by rw [ite_eq_left (Finset.mem_filter.mp hI).1]
  let M : ℝ → DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun s K ↦ avgW K + s • B K
  have hglobal {s : ℝ} (hs : 0 ≤ s) :
      s * ∑ I ∈ F, Matrix.weightedNorm (D I) ((M s I)⁻¹.toEuclideanLin (v I)) ^ 2 ≤
        (matrixWeightedL2ENormSq W f).toReal :=
    finset_carleson_global_apriori hW hf hF_ne hD_psd hs
  set Nf := (matrixWeightedL2ENormSq W f).toReal
  have hzero_term (I : DyadicInterval) (hIF : I ∈ F) :
      Matrix.weightedNorm (D I) ((avgW I)⁻¹.toEuclideanLin (v I)) ^ 2 =
        c₁⁻¹ * ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2 := by
    dsimp only [D]
    rw [ite_eq_left hIF, Matrix.weightedNorm_sq_smul_matrix (inv_nonneg.mpr hc₁_pos.le),
      Matrix.weightedNorm_sq_mul_mul_inv (havgW_pd I), Matrix.weightedNorm_eq_norm_sqrt (hA I hIF)]
  by_cases hNf0 : Nf = 0
  · have hP0 : ∀ I ∈ F, (carlesonCofactorPoly (avgW I) (B I) (D I) (v I)).eval 0 = 0 :=
      fun I hIF ↦ by
        have hPs : ∀ s : ℝ, 0 < s →
            (carlesonCofactorPoly (avgW I) (B I) (D I) (v I)).eval s = 0 := fun s hs ↦ by
          have hap := hglobal hs.le; rw [hNf0] at hap
          have hsum0 := le_antisymm (nonpos_of_mul_nonpos_right hap hs)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hI0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 I hIF
          rw [weightedNorm_sq_inv_eq_cofactorPoly_div_det_sq (avgW I) (B I) (hD_psd I) (v I) s]
            at hI0
          have hM_pd : (M s I).PosDef := (havgW_pd I).add_posSemidef ((hB_psd I).smul hs.le)
          exact (div_eq_zero_iff.mp hI0).resolve_right (pow_ne_zero 2 hM_pd.det_pos.ne')
        exact tendsto_nhds_unique
          ((carlesonCofactorPoly (avgW I) (B I) (D I) (v I)).continuous.continuousWithinAt
            (s := Set.Ioi 0)).tendsto
          (tendsto_const_nhds.congr'
            (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hPs s hs).symm))
    have hsum0 : ∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun I hIF ↦ by
        have h0 := weightedNorm_sq_inv_eq_cofactorPoly_div_det_sq (avgW I) (B I) (hD_psd I) (v I) 0
        rw [zero_smul, add_zero, hP0 I hIF, zero_div, hzero_term I hIF] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hc₁_pos.ne')
    rw [hsum0, ENNReal.ofReal_zero]; exact bot_le
  · have hNf_pos : 0 < Nf := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hNf0)
    let p : ℝ[X] := Polynomial.C Nf⁻¹ * ∑ I ∈ F,
      Polynomial.C (((avgW I).det) ^ 2)⁻¹ * carlesonCofactorPoly (avgW I) (B I) (D I) (v I)
    have hp_eval (s : ℝ) : p.eval s = Nf⁻¹ * ∑ I ∈ F,
        (((avgW I).det) ^ 2)⁻¹ * (carlesonCofactorPoly (avgW I) (B I) (D I) (v I)).eval s := by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    have hp_nn (s : ℝ) : 0 ≤ p.eval s := by
      rw [hp_eval]
      exact mul_nonneg (inv_nonneg.mpr hNf_pos.le) (Finset.sum_nonneg fun I _ ↦
        mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
          (carlesonCofactorPoly_eval_nonneg _ _ (hD_psd I) _ s))
    have hp_bound : ∀ s : ℝ, 0 < s → |p.eval s| ≤ (1 + s) ^ (2 * d) / s := fun s hs ↦ by
      rw [abs_of_nonneg (hp_nn s), le_div_iff₀ hs]
      have hsum_le : p.eval s ≤ Nf⁻¹ * (1 + s) ^ (2 * d) *
          ∑ I ∈ F, Matrix.weightedNorm (D I) ((M s I)⁻¹.toEuclideanLin (v I)) ^ 2 := by
        rw [hp_eval, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNf_pos.le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun I _ ↦
          cofactorPoly_det_term_le (havgW_pd I) (hB_psd I) (hB_le I) (hD_psd I) (v I) hs.le
      calc p.eval s * s
          ≤ Nf⁻¹ * (1 + s) ^ (2 * d) *
              (s * ∑ I ∈ F, Matrix.weightedNorm (D I) ((M s I)⁻¹.toEuclideanLin (v I)) ^ 2) := by
            nlinarith [hsum_le]
        _ ≤ Nf⁻¹ * (1 + s) ^ (2 * d) * Nf :=
            mul_le_mul_of_nonneg_left (hglobal hs.le) (by positivity)
        _ = (1 + s) ^ (2 * d) := by field_simp [hNf_pos.ne']
    have horigin := Polynomial.abs_eval_zero_le_exp_sq_mul_sq_of_bound hp_bound
    have hp0_eq : p.eval 0 =
        Nf⁻¹ * c₁⁻¹ * ∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2 := by
      rw [hp_eval, mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hIF ↦ ?_
      have h0 := weightedNorm_sq_inv_eq_cofactorPoly_div_det_sq (avgW I) (B I) (hD_psd I) (v I) 0
      rw [zero_smul, add_zero, hzero_term I hIF, div_eq_inv_mul] at h0
      exact h0.symm
    rw [abs_of_nonneg (hp_nn 0), hp0_eq, Nat.cast_mul, Nat.cast_ofNat] at horigin
    have hreal_bound : ∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2 ≤
        (4 * Real.exp 2 * (d : ℝ) ^ 2 * c₁) * Nf := by
      have hmul := mul_le_mul_of_nonneg_left horigin (mul_nonneg hc₁_pos.le hNf_pos.le)
      have hcancel : (c₁ * Nf) * (Nf⁻¹ * c₁⁻¹ *
          ∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2) =
          ∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2 := by
        field_simp [hc₁_pos.ne', hNf_pos.ne']
      rw [hcancel] at hmul; linarith
    calc ENNReal.ofReal (∑ I ∈ F, ‖(CFC.sqrt (A I)).toEuclideanLin (v I)‖ ^ 2)
        ≤ ENNReal.ofReal ((4 * Real.exp 2 * (d : ℝ) ^ 2 * c₁) * Nf) :=
          ENNReal.ofReal_le_ofReal hreal_bound
      _ = ENNReal.ofReal (4 * Real.exp 2 * (d : ℝ) ^ 2 * c₁) * matrixWeightedL2ENormSq W f := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf.2.ne]

/-- Nontrivial `Fin 2` witness and sharpness check for `matrixCarlesonDimConst` and
`finset_carleson_embedding_le`: on the singleton `F = {unit}` with `W ≡ I_2` and `A_unit = I_2`,
Carleson testing holds with `c₁ = 1` (yielding the finite embedding bound), whereas testing at
`unit` fails with `c₁ = 1 / 2`. -/
theorem finset_carleson_embedding_fin_two_witness :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let A : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    Nontrivial (Fin 2) ∧
      0 < matrixCarlesonDimConst 2 ∧
      (∀ f : ℝ → EuclideanSpace ℝ (Fin 2), MemMatrixWeightedL2 W f →
        ENNReal.ofReal (∑ I ∈ ({DyadicInterval.unit} : Finset DyadicInterval),
          ‖(CFC.sqrt (A I)).toEuclideanLin
            (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
          ENNReal.ofReal (4 * Real.exp 2 * (2 : ℝ) ^ 2 * 1) * matrixWeightedL2ENormSq W f) ∧
      ¬ (DyadicInterval.unit.length⁻¹ •
          ((⨍ x in DyadicInterval.unit.toSet, W x ∂volume) * A DyadicInterval.unit *
            (⨍ x in DyadicInterval.unit.toSet, W x ∂volume)) ≤
          (1 / 2 : ℝ) • ⨍ x in DyadicInterval.unit.toSet, W x ∂volume) := by
  dsimp only
  have hW : IsMatrixWeight (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨measurable_const, locallyIntegrable_const 1, fun _ ↦ Matrix.PosDef.one⟩
  have havg1 (K : DyadicInterval) :
      (⨍ x in K.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) = 1 :=
    setAverage_const K.volume_toSet_pos.ne' K.volume_toSet_ne_top 1
  have htest1 (K : DyadicInterval) :
      K.length⁻¹ • ∑ I ∈ ({DyadicInterval.unit} : Finset DyadicInterval) with
        I.toSet ⊆ K.toSet,
        (⨍ x in I.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) * 1 *
          (⨍ x in I.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) ≤
        (1 : ℝ) • ⨍ x in K.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume := by
    rw [one_smul, havg1 K]
    by_cases hsub : DyadicInterval.unit.toSet ⊆ K.toSet
    · have hflt : (({DyadicInterval.unit} : Finset DyadicInterval).filter
          fun I ↦ I.toSet ⊆ K.toSet) = {DyadicInterval.unit} := by
        ext I; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hsub⟩⟩
      rw [hflt, Finset.sum_singleton, havg1, Matrix.mul_one, Matrix.mul_one]
      have hlen_ge : 1 ≤ K.length := by
        have hlev := DyadicInterval.level_le_of_subset hsub
        rw [DyadicInterval.length_def]
        have : (0 : ℤ) ≤ -K.level := by simp at hlev; omega
        exact one_le_zpow₀ one_le_two this
      have hinv_le : K.length⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlen_ge
      simpa only [one_smul] using
        smul_le_smul_of_posSemidef hinv_le Matrix.PosSemidef.one
    · have hflt : (({DyadicInterval.unit} : Finset DyadicInterval).filter
          fun I ↦ I.toSet ⊆ K.toSet) = ∅ := by
        ext I; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; exact hsub
      rw [hflt, Finset.sum_empty, smul_zero]
      exact Matrix.PosSemidef.one.nonneg
  refine ⟨inferInstance, matrixCarlesonDimConst_pos 2,
    fun f hf ↦ finset_carleson_embedding_le hW {DyadicInterval.unit}
      (fun _ _ ↦ Matrix.PosSemidef.one) zero_le_one htest1 hf, ?_⟩
  intro hhalf
  rw [havg1, Matrix.mul_one, Matrix.mul_one,
    DyadicInterval.length_unit, inv_one, one_smul] at hhalf
  have hdiag := (Matrix.le_iff.mp hhalf).diag_nonneg (i := (0 : Fin 2))
  simp at hdiag
  linarith

end TreeTelescoping

end MeasureTheory
