module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.OrthogonalFlattening
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Metric, Reflection, Ellipticity, and Lipschitz Estimates for Orthogonal Flattening

Given a globally $C^{1,1}$ graph profile $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with bound
$M > 0$ and the orthogonal flattening diffeomorphism
$\Psi = \mathrm{orthoFlattenMap}\,\varphi\,\delta$ with $\delta = \mathrm{orthoFlattenDelta}\,M$,
this module establishes the analytic matrix estimates needed for the reflected anisotropic
curl-div system on $\mathbb{R}^3$:

* Boundedness and global entrywise Lipschitz regularity of the Jacobian $J$, its determinant
  $\det J$, its inverse $J^{-1}$, and the Piola factors $(\det J)^{-1} J$ and $(\det J) J^{-1}$.
* Symmetry, boundary orthogonality $R A(y',0) R = A(y',0)$, global reflection invariance
  $\bar A(\sigma y) = R \bar A(y) R$ and $B(\sigma y) = R B(y) R$ for $B = \bar A^{-1}$.
* Global uniform ellipticity (`TauCeti.PDE.UniformlyEllipticOn Set.univ`) of both $\bar A$ and $B$.
* Global Lipschitz continuity of $y \mapsto \mathrm{matrixBilinearForm}\,(B(y))$ in operator norm,
  ready for `TauCeti.PDE` Lipschitz $H^2$ regularity.
-/

noncomputable section

namespace MeasureTheory

open Metric Set
open scoped ContDiff InnerProductSpace Matrix NNReal

section MatrixHelpers

private lemma entry_abs_le_opNorm (T : Euclid3 →L[ℝ] Euclid3) (i j : Fin 3) :
    |T (EuclideanSpace.single j 1) i| ≤ ‖T‖ := by
  have hcoord : |T (EuclideanSpace.single j 1) i| ≤ ‖T (EuclideanSpace.single j 1)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T (EuclideanSpace.single j 1)) i
  calc |T (EuclideanSpace.single j 1) i|
      ≤ ‖T (EuclideanSpace.single j 1)‖ := hcoord
    _ ≤ ‖T‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ C_a C_b L_a L_b d : ℝ}
    (ha : |a₁| ≤ C_a) (hb : |b₂| ≤ C_b)
    (hla : |a₁ - a₂| ≤ L_a * d) (hlb : |b₁ - b₂| ≤ L_b * d)
    (hCa : 0 ≤ C_a) :
    |a₁ * b₁ - a₂ * b₂| ≤ (C_a * L_b + C_b * L_a) * d := by
  have hrew : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hrew]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
    _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
    _ ≤ C_a * (L_b * d) + (L_a * d) * C_b := by
        refine add_le_add (mul_le_mul ha hlb (abs_nonneg _) hCa) ?_
        exact mul_le_mul hla hb (abs_nonneg _) ((abs_nonneg (a₁ - a₂)).trans hla)
    _ = (C_a * L_b + C_b * L_a) * d := by ring

private lemma abs_mul3_sub_mul3_le {a₁ a₂ b₁ b₂ c₁ c₂ C L d : ℝ}
    (ha₁ : |a₁| ≤ C) (hb₁ : |b₁| ≤ C) (hb₂ : |b₂| ≤ C) (hc₂ : |c₂| ≤ C)
    (hla : |a₁ - a₂| ≤ L * d) (hlb : |b₁ - b₂| ≤ L * d) (hlc : |c₁ - c₂| ≤ L * d)
    (hC : 0 ≤ C) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤ 3 * C ^ 2 * L * d := by
  have hd_nn : 0 ≤ L * d := (abs_nonneg _).trans hla
  have hrew : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂ + (a₁ - a₂) * b₂ * c₂ := by ring
  rw [hrew]
  have h1 : |a₁ * b₁ * (c₁ - c₂)| ≤ C ^ 2 * (L * d) := by
    rw [abs_mul, abs_mul]
    have hab : |a₁| * |b₁| ≤ C ^ 2 := by
      rw [sq]; exact mul_le_mul ha₁ hb₁ (abs_nonneg _) hC
    exact mul_le_mul hab hlc (abs_nonneg _) (sq_nonneg C)
  have h2 : |a₁ * (b₁ - b₂) * c₂| ≤ C ^ 2 * (L * d) := by
    rw [abs_mul, abs_mul]
    have h12 : |a₁| * |b₁ - b₂| ≤ C * (L * d) := mul_le_mul ha₁ hlb (abs_nonneg _) hC
    calc |a₁| * |b₁ - b₂| * |c₂|
        ≤ (C * (L * d)) * C := mul_le_mul h12 hc₂ (abs_nonneg _) (mul_nonneg hC hd_nn)
      _ = C ^ 2 * (L * d) := by ring
  have h3 : |(a₁ - a₂) * b₂ * c₂| ≤ C ^ 2 * (L * d) := by
    rw [abs_mul, abs_mul]
    have hbc : |b₂| * |c₂| ≤ C ^ 2 := by
      rw [sq]; exact mul_le_mul hb₂ hc₂ (abs_nonneg _) hC
    calc |a₁ - a₂| * |b₂| * |c₂|
        = |a₁ - a₂| * (|b₂| * |c₂|) := mul_assoc _ _ _
      _ ≤ (L * d) * C ^ 2 := mul_le_mul hla hbc (by positivity) hd_nn
      _ = C ^ 2 * (L * d) := mul_comm _ _
  calc |a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂ + (a₁ - a₂) * b₂ * c₂|
      ≤ |a₁ * b₁ * (c₁ - c₂) + a₁ * (b₁ - b₂) * c₂| + |(a₁ - a₂) * b₂ * c₂| := abs_add_le _ _
    _ ≤ |a₁ * b₁ * (c₁ - c₂)| + |a₁ * (b₁ - b₂) * c₂| + |(a₁ - a₂) * b₂ * c₂| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C ^ 2 * (L * d) + C ^ 2 * (L * d) + C ^ 2 * (L * d) := by linarith
    _ = 3 * C ^ 2 * L * d := by ring

private lemma abs_matrix_mul_entry_le (P Q : Matrix (Fin 3) (Fin 3) ℝ) {C_P C_Q : ℝ}
    (hP : ∀ i k, |P i k| ≤ C_P) (hQ : ∀ k j, |Q k j| ≤ C_Q) (hCP : 0 ≤ C_P) (i j : Fin 3) :
    |(P * Q) i j| ≤ 3 * C_P * C_Q := by
  rw [Matrix.mul_apply]
  calc |∑ k : Fin 3, P i k * Q k j|
      ≤ ∑ k : Fin 3, |P i k * Q k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, C_P * C_Q := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) hCP
    _ = 3 * C_P * C_Q := by simp [mul_assoc]

private lemma abs_matrix_mul_sub_entry_le (P₁ P₂ Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ)
    {C_P C_Q L_P L_Q d : ℝ}
    (hP : ∀ i k, |P₁ i k| ≤ C_P) (hQ : ∀ k j, |Q₂ k j| ≤ C_Q)
    (hLP : ∀ i k, |P₁ i k - P₂ i k| ≤ L_P * d) (hLQ : ∀ k j, |Q₁ k j - Q₂ k j| ≤ L_Q * d)
    (hCP : 0 ≤ C_P) (i j : Fin 3) :
    |(P₁ * Q₁) i j - (P₂ * Q₂) i j| ≤ 3 * (C_P * L_Q + C_Q * L_P) * d := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin 3, (P₁ i k * Q₁ k j - P₂ i k * Q₂ k j)|
      ≤ ∑ k : Fin 3, |P₁ i k * Q₁ k j - P₂ i k * Q₂ k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (C_P * L_Q + C_Q * L_P) * d := Finset.sum_le_sum fun k _ ↦
        abs_mul_sub_mul_le (hP i k) (hQ k j) (hLP i k) (hLQ k j) hCP
    _ = 3 * (C_P * L_Q + C_Q * L_P) * d := by simp [mul_assoc]

end MatrixHelpers

section JacobianAndPiola

public lemma orthoFlattenJacMatrix_mulVec (φ : Eucl2D → ℝ) (δ : ℝ) (y v : Euclid3) :
    (orthoFlattenJacMatrix φ δ y).mulVec (WithLp.ofLp v) =
      WithLp.ofLp (fderiv ℝ (orthoFlattenMap φ δ) y v) := by
  ext i
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j 1 := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, orthoFlattenJacMatrix_apply, map_smul,
    Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

public lemma orthoFlattenJacMatrix_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_J L_J : ℝ, 0 < C_J ∧ 0 < L_J ∧
      (∀ y i j, |orthoFlattenJacMatrix φ (orthoFlattenDelta M) y i j| ≤ C_J) ∧
      (∀ y₁ y₂ i j, |orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁ i j -
        orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂ i j| ≤ L_J * ‖y₁ - y₂‖) := by
  have hδ := orthoFlattenDelta_pos hM
  obtain ⟨C_J, hCJ, hbd⟩ := norm_fderiv_orthoFlattenMap_le hM hφ_cd hφ_bd hφ_lip hδ
  obtain ⟨L_J, hLJ, hlip⟩ := lipschitz_fderiv_orthoFlattenMap hM hφ_cd hφ_bd hφ_lip hδ
  refine ⟨C_J, L_J, hCJ, hLJ, fun y i j ↦ ?_, fun y₁ y₂ i j ↦ ?_⟩
  · rw [orthoFlattenJacMatrix_apply]
    exact (entry_abs_le_opNorm _ i j).trans (hbd y)
  · rw [orthoFlattenJacMatrix_apply, orthoFlattenJacMatrix_apply]
    have hsub : fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y₁
          (EuclideanSpace.single j 1) i -
        fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y₂
          (EuclideanSpace.single j 1) i =
        (fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y₁ -
          fderiv ℝ (orthoFlattenMap φ (orthoFlattenDelta M)) y₂)
          (EuclideanSpace.single j 1) i := by
      simp [sub_apply]
    rw [hsub]
    exact (entry_abs_le_opNorm _ i j).trans (hlip y₁ y₂)

public lemma det_orthoFlattenJacMatrix_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_det L_det : ℝ, 0 < C_det ∧ 0 < L_det ∧
      (∀ y, (1 / 4 : ℝ) ≤ (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det ∧
        (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det ≤ C_det) ∧
      (∀ y₁ y₂, |(orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det -
        (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det| ≤ L_det * ‖y₁ - y₂‖) := by
  obtain ⟨C_J, L_J, hCJ, hLJ, hJ_bd, hJ_lip⟩ :=
    orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  refine ⟨6 * C_J ^ 3, 18 * C_J ^ 2 * L_J, by positivity, by positivity,
    fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · refine ⟨det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y, ?_⟩
    rw [Matrix.det_fin_three]
    have hprod : ∀ a b c : ℝ, |a| ≤ C_J → |b| ≤ C_J → |c| ≤ C_J → |a * b * c| ≤ C_J ^ 3 :=
      fun a b c ha hb hc ↦ by
        rw [abs_mul, abs_mul, show C_J ^ 3 = (C_J * C_J) * C_J by ring]
        exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hCJ.le) hc (abs_nonneg _) (by positivity)
    have h1 := (le_abs_self _).trans (hprod _ _ _ (hJ_bd y 0 0) (hJ_bd y 1 1) (hJ_bd y 2 2))
    have h2 := (le_abs_self _).trans (hprod _ _ _ (hJ_bd y 0 1) (hJ_bd y 1 2) (hJ_bd y 2 0))
    have h3 := (le_abs_self _).trans (hprod _ _ _ (hJ_bd y 0 2) (hJ_bd y 1 0) (hJ_bd y 2 1))
    have h4 := (neg_le_abs _).trans (hprod _ _ _ (hJ_bd y 0 0) (hJ_bd y 1 2) (hJ_bd y 2 1))
    have h5 := (neg_le_abs _).trans (hprod _ _ _ (hJ_bd y 0 1) (hJ_bd y 1 0) (hJ_bd y 2 2))
    have h6 := (neg_le_abs _).trans (hprod _ _ _ (hJ_bd y 0 2) (hJ_bd y 1 1) (hJ_bd y 2 0))
    linarith
  · let J₁ := orthoFlattenJacMatrix φ δ y₁
    let J₂ := orthoFlattenJacMatrix φ δ y₂
    have hdiff : ∀ i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3,
        |J₁ i₁ j₁ * J₁ i₂ j₂ * J₁ i₃ j₃ - J₂ i₁ j₁ * J₂ i₂ j₂ * J₂ i₃ j₃| ≤
          3 * C_J ^ 2 * L_J * ‖y₁ - y₂‖ :=
      fun i₁ j₁ i₂ j₂ i₃ j₃ ↦ abs_mul3_sub_mul3_le
        (hJ_bd y₁ i₁ j₁) (hJ_bd y₁ i₂ j₂) (hJ_bd y₂ i₂ j₂) (hJ_bd y₂ i₃ j₃)
        (hJ_lip y₁ y₂ i₁ j₁) (hJ_lip y₁ y₂ i₂ j₂) (hJ_lip y₁ y₂ i₃ j₃) hCJ.le
    have hrew : J₁.det - J₂.det =
        (J₁ 0 0 * J₁ 1 1 * J₁ 2 2 - J₂ 0 0 * J₂ 1 1 * J₂ 2 2) +
        (J₁ 0 1 * J₁ 1 2 * J₁ 2 0 - J₂ 0 1 * J₂ 1 2 * J₂ 2 0) +
        (J₁ 0 2 * J₁ 1 0 * J₁ 2 1 - J₂ 0 2 * J₂ 1 0 * J₂ 2 1) -
        (J₁ 0 0 * J₁ 1 2 * J₁ 2 1 - J₂ 0 0 * J₂ 1 2 * J₂ 2 1) -
        (J₁ 0 1 * J₁ 1 0 * J₁ 2 2 - J₂ 0 1 * J₂ 1 0 * J₂ 2 2) -
        (J₁ 0 2 * J₁ 1 1 * J₁ 2 0 - J₂ 0 2 * J₂ 1 1 * J₂ 2 0) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]; ring
    change |J₁.det - J₂.det| ≤ _
    rw [hrew]
    have h1 := hdiff 0 0 1 1 2 2
    have h2 := hdiff 0 1 1 2 2 0
    have h3 := hdiff 0 2 1 0 2 1
    have h4 := hdiff 0 0 1 2 2 1
    have h5 := hdiff 0 1 1 0 2 2
    have h6 := hdiff 0 2 1 1 2 0
    have habs : ∀ a b c d e f : ℝ,
        |a + b + c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f ↦ by
      calc |a + b + c - d - e - f|
          ≤ |a + b + c - d - e| + |f| := abs_sub _ _
        _ ≤ |a + b + c - d| + |e| + |f| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |a + b + c| + |d| + |e| + |f| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ |a + b| + |c| + |d| + |e| + |f| :=
            add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
        _ ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
            add_le_add (add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl)
              le_rfl) le_rfl
    exact (habs _ _ _ _ _ _).trans (by linarith)

public lemma detInv_orthoFlattenJacMatrix_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_di L_di : ℝ, 0 < C_di ∧ 0 < L_di ∧
      (∀ y, 0 < ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det)⁻¹ ∧
        ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det)⁻¹ ≤ C_di) ∧
      (∀ y₁ y₂, |((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det)⁻¹ -
        ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det)⁻¹| ≤ L_di * ‖y₁ - y₂‖) := by
  obtain ⟨_, L_det, _, hLdet, hdet_bd, hdet_lip⟩ :=
    det_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  refine ⟨4, 16 * L_det, by norm_num, by positivity, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · have hge := (hdet_bd y).1
    have hpos : 0 < (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det := by linarith
    refine ⟨inv_pos.mpr hpos, ?_⟩
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  · have h1 := (hdet_bd y₁).1
    have h2 := (hdet_bd y₂).1
    have hp1 : 0 < (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det := by linarith
    have hp2 : 0 < (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det := by linarith
    have hsub : ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det)⁻¹ -
        ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det)⁻¹ =
        ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det -
          (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det) /
          ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det *
            (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det) := by
      field_simp
    rw [hsub, abs_div, abs_sub_comm, abs_of_pos (mul_pos hp1 hp2)]
    have hprod_ge : (1 / 16 : ℝ) ≤
        (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det *
          (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det := by nlinarith
    rw [div_le_iff₀ (mul_pos hp1 hp2)]
    calc |(orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det -
          (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det|
        ≤ L_det * ‖y₁ - y₂‖ := hdet_lip y₁ y₂
      _ = (16 * L_det * ‖y₁ - y₂‖) * (1 / 16) := by ring
      _ ≤ (16 * L_det * ‖y₁ - y₂‖) *
          ((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det *
            (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)

public lemma orthoFlattenPiolaForward_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_P L_P : ℝ, 0 < C_P ∧ 0 < L_P ∧
      (∀ y i j, |(((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y).det)⁻¹ •
        orthoFlattenJacMatrix φ (orthoFlattenDelta M) y) i j| ≤ C_P) ∧
      (∀ y₁ y₂ i j, |(((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det)⁻¹ •
        orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁) i j -
        (((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂).det)⁻¹ •
        orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂) i j| ≤ L_P * ‖y₁ - y₂‖) := by
  obtain ⟨C_J, L_J, hCJ, hLJ, hJ_bd, hJ_lip⟩ :=
    orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_di, L_di, hCdi, hLdi, hdi_bd, hdi_lip⟩ :=
    detInv_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  refine ⟨C_di * C_J, C_di * L_J + C_J * L_di, by positivity, by positivity,
    fun y i j ↦ ?_, fun y₁ y₂ i j ↦ ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hdi_bd y).1]
    exact mul_le_mul (hdi_bd y).2 (hJ_bd y i j) (abs_nonneg _) hCdi.le
  · simp only [Matrix.smul_apply, smul_eq_mul]
    have ha : |((orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁).det)⁻¹| ≤ C_di := by
      rw [abs_of_pos (hdi_bd y₁).1]; exact (hdi_bd y₁).2
    exact abs_mul_sub_mul_le ha (hJ_bd y₂ i j) (hdi_lip y₁ y₂) (hJ_lip y₁ y₂ i j) hCdi.le

public lemma inv_orthoFlattenJacMatrix_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_inv L_inv : ℝ, 0 < C_inv ∧ 0 < L_inv ∧
      (∀ y i j, |(orthoFlattenJacMatrix φ (orthoFlattenDelta M) y)⁻¹ i j| ≤ C_inv) ∧
      (∀ y₁ y₂ i j, |(orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₁)⁻¹ i j -
        (orthoFlattenJacMatrix φ (orthoFlattenDelta M) y₂)⁻¹ i j| ≤ L_inv * ‖y₁ - y₂‖) := by
  obtain ⟨Θ, _, _, _, ⟨C_inv, hCinv, hΘ_bd⟩, _, _, hcomp_left, _⟩ :=
    exists_orthoFlattenInv hM hφ_cd hφ_bd hφ_lip
  obtain ⟨_, L_J, _, hLJ, _, hJ_lip⟩ :=
    orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  have hinv_eq : ∀ y : Euclid3, (orthoFlattenJacMatrix φ δ y)⁻¹ =
      Matrix.of fun i j ↦ fderiv ℝ Θ (orthoFlattenMap φ δ y) (EuclideanSpace.single j 1) i := by
    intro y
    let K : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ Θ (orthoFlattenMap φ δ y) (EuclideanSpace.single j 1) i
    have hKJ : K * orthoFlattenJacMatrix φ δ y = 1 := by
      ext i j
      have h1 := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T (EuclideanSpace.single j 1) i)
        (hcomp_left y)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      have hde : fderiv ℝ (orthoFlattenMap φ δ) y (EuclideanSpace.single j 1) =
          ∑ k : Fin 3, orthoFlattenJacMatrix φ δ y k j • EuclideanSpace.single k 1 := by
        ext m; fin_cases m <;> simp [Fin.sum_univ_three, orthoFlattenJacMatrix_apply]
      rw [hde, map_sum] at h1
      have hsum : (K * orthoFlattenJacMatrix φ δ y) i j =
          (∑ k : Fin 3, fderiv ℝ Θ (orthoFlattenMap φ δ y)
            (orthoFlattenJacMatrix φ δ y k j • EuclideanSpace.single k 1)) i := by
        simp only [Matrix.mul_apply, K, Matrix.of_apply, map_smul, Fin.sum_univ_three,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hsum, h1]
      fin_cases i <;> fin_cases j <;> simp
    have hdet_pos : 0 < (orthoFlattenJacMatrix φ δ y).det :=
      lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y)
    have hunit : IsUnit (orthoFlattenJacMatrix φ δ y).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    calc (orthoFlattenJacMatrix φ δ y)⁻¹
        = 1 * (orthoFlattenJacMatrix φ δ y)⁻¹ := (Matrix.one_mul _).symm
      _ = (K * orthoFlattenJacMatrix φ δ y) * (orthoFlattenJacMatrix φ δ y)⁻¹ := by rw [hKJ]
      _ = K * (orthoFlattenJacMatrix φ δ y * (orthoFlattenJacMatrix φ δ y)⁻¹) :=
          Matrix.mul_assoc _ _ _
      _ = K := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  have hbd : ∀ y i j, |(orthoFlattenJacMatrix φ δ y)⁻¹ i j| ≤ C_inv := fun y i j ↦ by
    rw [hinv_eq y, Matrix.of_apply]
    exact (entry_abs_le_opNorm _ i j).trans (hΘ_bd _)
  refine ⟨C_inv, 9 * C_inv ^ 2 * L_J, hCinv, by positivity, hbd, fun y₁ y₂ i j ↦ ?_⟩
  let J₁ := orthoFlattenJacMatrix φ δ y₁
  let J₂ := orthoFlattenJacMatrix φ δ y₂
  have hu1 : IsUnit J₁.det := isUnit_iff_ne_zero.mpr
    (lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y₁)).ne'
  have hu2 : IsUnit J₂.det := isUnit_iff_ne_zero.mpr
    (lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip y₂)).ne'
  have hsub : J₁⁻¹ - J₂⁻¹ = J₁⁻¹ * (J₂ - J₁) * J₂⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc J₁⁻¹ J₂ J₂⁻¹,
      Matrix.mul_nonsing_inv J₂ hu2, Matrix.mul_one, Matrix.nonsing_inv_mul J₁ hu1, Matrix.one_mul]
  have hmid : ∀ a b, |(J₁⁻¹ * (J₂ - J₁)) a b| ≤ 3 * C_inv * (L_J * ‖y₁ - y₂‖) := fun a b ↦
    abs_matrix_mul_entry_le J₁⁻¹ (J₂ - J₁) (hbd y₁) (fun k j' ↦ by
      rw [Matrix.sub_apply, abs_sub_comm]; exact hJ_lip y₁ y₂ k j') hCinv.le a b
  have htot := abs_matrix_mul_entry_le (J₁⁻¹ * (J₂ - J₁)) J₂⁻¹ hmid (hbd y₂)
    (by positivity) i j
  rw [← hsub] at htot
  simpa [Matrix.sub_apply, show 3 * (3 * C_inv * (L_J * ‖y₁ - y₂‖)) * C_inv =
    9 * C_inv ^ 2 * L_J * ‖y₁ - y₂‖ by ring] using htot

end JacobianAndPiola

section MetricAndReflection

public lemma orthoFlattenMetric_transpose (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    (orthoFlattenMetric φ δ y)ᵀ = orthoFlattenMetric φ δ y := by
  rw [orthoFlattenMetric_eq, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

public lemma orthoFlattenMetric_quadForm (φ : Eucl2D → ℝ) (δ : ℝ) (y v : Euclid3) :
    (orthoFlattenMetric φ δ y).toQuadraticForm' v =
      ((orthoFlattenJacMatrix φ δ y).det)⁻¹ * ‖fderiv ℝ (orthoFlattenMap φ δ) y v‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, orthoFlattenMetric_eq, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    orthoFlattenJacMatrix_mulVec]
  have hsq : WithLp.ofLp (fderiv ℝ (orthoFlattenMap φ δ) y v) ⬝ᵥ
      WithLp.ofLp (fderiv ℝ (orthoFlattenMap φ δ) y v) =
      ‖fderiv ℝ (orthoFlattenMap φ δ) y v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [hsq]

public lemma orthoFlattenMetric_bilinForm (φ : Eucl2D → ℝ) (δ : ℝ) (y η ξ : Euclid3) :
    WithLp.ofLp η ⬝ᵥ (orthoFlattenMetric φ δ y *ᵥ WithLp.ofLp ξ) =
      ((orthoFlattenJacMatrix φ δ y).det)⁻¹ *
        ⟪fderiv ℝ (orthoFlattenMap φ δ) y η, fderiv ℝ (orthoFlattenMap φ δ) y ξ⟫_ℝ := by
  rw [orthoFlattenMetric_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    orthoFlattenJacMatrix_mulVec, orthoFlattenJacMatrix_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial, dotProduct_comm]

public lemma reflectMatrix_mul_orthoFlattenMetric_at_zero {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) {y : Euclid3} (hy : verticalCoord y = 0) :
    reflectMatrix * orthoFlattenMetric φ δ y * reflectMatrix = orthoFlattenMetric φ δ y := by
  have hoff : ∀ i : Fin 2,
      orthoFlattenMetric φ δ y ⟨i.1, by omega⟩ 2 = 0 ∧
      orthoFlattenMetric φ δ y 2 ⟨i.1, by omega⟩ = 0 := by
    intro i
    have h0 := inner_fderiv_orthoFlattenMap_cols_at_zero hM hφ_cd hφ_bd hφ_lip hδ hy i
    have h1 : orthoFlattenMetric φ δ y ⟨i.1, by omega⟩ 2 =
        WithLp.ofLp (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin 3) (1 : ℝ)) ⬝ᵥ
          (orthoFlattenMetric φ δ y *ᵥ
            WithLp.ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
      simp [Matrix.mulVec, dotProduct]
    rw [orthoFlattenMetric_bilinForm, h0, mul_zero] at h1
    have h2 : orthoFlattenMetric φ δ y 2 ⟨i.1, by omega⟩ =
        orthoFlattenMetric φ δ y ⟨i.1, by omega⟩ 2 := by
      have ht := congrFun (congrFun (orthoFlattenMetric_transpose φ δ y) 2) ⟨i.1, by omega⟩
      simpa using ht.symm
    exact ⟨h1, h2.trans h1⟩
  have h02 : orthoFlattenMetric φ δ y 0 2 = 0 := (hoff 0).1
  have h12 : orthoFlattenMetric φ δ y 1 2 = 0 := (hoff 1).1
  have h20 : orthoFlattenMetric φ δ y 2 0 = 0 := (hoff 0).2
  have h21 : orthoFlattenMetric φ δ y 2 1 = 0 := (hoff 1).2
  ext i j
  rw [reflectMatrix_conj_apply]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp [h02]
  · simp
  · simp
  · simp [h12]
  · simp [h20]
  · simp [h21]
  · simp

public lemma orthoFlattenMetric_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_A L_A : ℝ, 0 < C_A ∧ 0 < L_A ∧
      (∀ y i j, |orthoFlattenMetric φ (orthoFlattenDelta M) y i j| ≤ C_A) ∧
      (∀ y₁ y₂ i j, |orthoFlattenMetric φ (orthoFlattenDelta M) y₁ i j -
        orthoFlattenMetric φ (orthoFlattenDelta M) y₂ i j| ≤ L_A * ‖y₁ - y₂‖) := by
  obtain ⟨C_J, L_J, hCJ, hLJ, hJ_bd, hJ_lip⟩ :=
    orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨C_di, L_di, hCdi, hLdi, hdi_bd, hdi_lip⟩ :=
    detInv_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  have hG_bd : ∀ y i j, |((orthoFlattenJacMatrix φ δ y)ᵀ * orthoFlattenJacMatrix φ δ y) i j| ≤
      3 * C_J ^ 2 := fun y i j ↦ by
    simpa [sq, mul_assoc] using abs_matrix_mul_entry_le
      (orthoFlattenJacMatrix φ δ y)ᵀ (orthoFlattenJacMatrix φ δ y)
      (fun a b ↦ hJ_bd y b a) (hJ_bd y) hCJ.le i j
  have hG_lip : ∀ y₁ y₂ i j,
      |((orthoFlattenJacMatrix φ δ y₁)ᵀ * orthoFlattenJacMatrix φ δ y₁) i j -
        ((orthoFlattenJacMatrix φ δ y₂)ᵀ * orthoFlattenJacMatrix φ δ y₂) i j| ≤
      6 * C_J * L_J * ‖y₁ - y₂‖ := fun y₁ y₂ i j ↦ by
    have h := abs_matrix_mul_sub_entry_le
      (orthoFlattenJacMatrix φ δ y₁)ᵀ (orthoFlattenJacMatrix φ δ y₂)ᵀ
      (orthoFlattenJacMatrix φ δ y₁) (orthoFlattenJacMatrix φ δ y₂)
      (fun a b ↦ hJ_bd y₁ b a) (hJ_bd y₂)
      (fun a b ↦ hJ_lip y₁ y₂ b a) (hJ_lip y₁ y₂) hCJ.le i j
    simpa [show 3 * (C_J * L_J + C_J * L_J) * ‖y₁ - y₂‖ = 6 * C_J * L_J * ‖y₁ - y₂‖ by ring]
      using h
  refine ⟨C_di * (3 * C_J ^ 2), C_di * (6 * C_J * L_J) + (3 * C_J ^ 2) * L_di,
    by positivity, by positivity, fun y i j ↦ ?_, fun y₁ y₂ i j ↦ ?_⟩
  · rw [orthoFlattenMetric_eq, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hdi_bd y).1]
    exact mul_le_mul (hdi_bd y).2 (hG_bd y i j) (abs_nonneg _) hCdi.le
  · rw [orthoFlattenMetric_eq, orthoFlattenMetric_eq, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have ha : |((orthoFlattenJacMatrix φ δ y₁).det)⁻¹| ≤ C_di := by
      rw [abs_of_pos (hdi_bd y₁).1]; exact (hdi_bd y₁).2
    exact abs_mul_sub_mul_le ha (hG_bd y₂ i j) (hdi_lip y₁ y₂) (hG_lip y₁ y₂ i j) hCdi.le

public lemma orthoFlattenReflectedMetric_transpose (φ : Eucl2D → ℝ) (δ : ℝ) (y : Euclid3) :
    (orthoFlattenReflectedMetric φ δ y)ᵀ = orthoFlattenReflectedMetric φ δ y := by
  by_cases hy : 0 ≤ verticalCoord y
  · rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy, orthoFlattenMetric_transpose]
  · rw [orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy),
      Matrix.transpose_mul, Matrix.transpose_mul, reflectMatrix_transpose,
      orthoFlattenMetric_transpose, Matrix.mul_assoc]

public lemma orthoFlattenReflectedMetric_reflect {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖)
    {δ : ℝ} (hδ : 0 < δ) (y : Euclid3) :
    orthoFlattenReflectedMetric φ δ (reflectVertical y) =
      reflectMatrix * orthoFlattenReflectedMetric φ δ y * reflectMatrix := by
  rcases lt_trichotomy (verticalCoord y) 0 with hy_neg | hy_zero | hy_pos
  · have hsig : 0 ≤ verticalCoord (reflectVertical y) := by
      rw [verticalCoord_reflectVertical]; linarith
    rw [orthoFlattenReflectedMetric_of_nonneg φ δ hsig,
      orthoFlattenReflectedMetric_of_neg φ δ hy_neg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc reflectMatrix reflectMatrix, reflectMatrix_mul_self, Matrix.one_mul,
      Matrix.mul_one]
  · have hsig : reflectVertical y = y := by
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (reflectVertical y),
        tangentialCoord_reflectVertical, verticalCoord_reflectVertical, hy_zero, neg_zero,
        ← hy_zero, euclideanSplitJoin_tangentialCoord_verticalCoord]
    rw [hsig, orthoFlattenReflectedMetric_of_nonneg φ δ hy_zero.ge,
      reflectMatrix_mul_orthoFlattenMetric_at_zero hM hφ_cd hφ_bd hφ_lip hδ hy_zero]
  · have hsig : verticalCoord (reflectVertical y) < 0 := by
      rw [verticalCoord_reflectVertical]; linarith
    rw [orthoFlattenReflectedMetric_of_neg φ δ hsig, reflectVertical_involutive,
      orthoFlattenReflectedMetric_of_nonneg φ δ hy_pos.le]

public lemma orthoFlattenReflectedMetric_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_A L_A : ℝ, 0 < C_A ∧ 0 < L_A ∧
      (∀ y i j, |orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y i j| ≤ C_A) ∧
      (∀ y₁ y₂ i j, |orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y₁ i j -
        orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y₂ i j| ≤ L_A * ‖y₁ - y₂‖) := by
  obtain ⟨C_A, L_A, hCA, hLA, hA_bd, hA_lip⟩ :=
    orthoFlattenMetric_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  have habs_conj : ∀ (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
      |(reflectMatrix * X * reflectMatrix) i j| = |X i j| := fun X i j ↦ by
    rw [reflectMatrix_conj_apply, abs_mul, abs_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hcross : ∀ {y₁ y₂ : Euclid3}, 0 ≤ verticalCoord y₁ → verticalCoord y₂ < 0 →
      ∀ i j, |orthoFlattenReflectedMetric φ δ y₁ i j -
        orthoFlattenReflectedMetric φ δ y₂ i j| ≤ L_A * ‖y₁ - y₂‖ := by
    intro y₁ y₂ hy₁ hy₂ i j
    let t : ℝ := verticalCoord y₁ / (verticalCoord y₁ - verticalCoord y₂)
    have hden_pos : 0 < verticalCoord y₁ - verticalCoord y₂ := by linarith
    have ht0 : 0 ≤ t := div_nonneg hy₁ hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    let y₀ : Euclid3 := (1 - t) • y₁ + t • y₂
    have hy₀ : verticalCoord y₀ = 0 := by
      have hlin : verticalCoord y₀ = (1 - t) * verticalCoord y₁ + t * verticalCoord y₂ := by
        simp [y₀]
      rw [hlin]
      dsimp only [t]
      field_simp [hden_pos.ne']
      ring
    have hsig0 : reflectVertical y₀ = y₀ := by
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (reflectVertical y₀),
        tangentialCoord_reflectVertical, verticalCoord_reflectVertical, hy₀, neg_zero,
        ← hy₀, euclideanSplitJoin_tangentialCoord_verticalCoord]
    have hA0 : orthoFlattenMetric φ δ y₀ =
        reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y₀) * reflectMatrix := by
      rw [hsig0, reflectMatrix_mul_orthoFlattenMetric_at_zero hM hφ_cd hφ_bd hφ_lip hδ hy₀]
    rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy₁,
      orthoFlattenReflectedMetric_of_neg φ δ hy₂]
    have hsplit : orthoFlattenMetric φ δ y₁ i j -
        (reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y₂) * reflectMatrix) i j =
        (orthoFlattenMetric φ δ y₁ i j - orthoFlattenMetric φ δ y₀ i j) +
        ((reflectMatrix * (orthoFlattenMetric φ δ (reflectVertical y₀) -
          orthoFlattenMetric φ δ (reflectVertical y₂)) * reflectMatrix) i j) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, ← hA0]; ring
    rw [hsplit]
    have h1 : |orthoFlattenMetric φ δ y₁ i j - orthoFlattenMetric φ δ y₀ i j| ≤
        L_A * ‖y₁ - y₀‖ := hA_lip y₁ y₀ i j
    have h2 : |(reflectMatrix * (orthoFlattenMetric φ δ (reflectVertical y₀) -
        orthoFlattenMetric φ δ (reflectVertical y₂)) * reflectMatrix) i j| ≤
        L_A * ‖y₀ - y₂‖ := by
      rw [habs_conj, Matrix.sub_apply, ← norm_reflectVertical_sub y₀ y₂]
      exact hA_lip (reflectVertical y₀) (reflectVertical y₂) i j
    have hsub1 : y₁ - y₀ = t • (y₁ - y₂) := by dsimp only [y₀]; module
    have hsub2 : y₀ - y₂ = (1 - t) • (y₁ - y₂) := by dsimp only [y₀]; module
    have hnorm_sum : ‖y₁ - y₀‖ + ‖y₀ - y₂‖ = ‖y₁ - y₂‖ := by
      rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      ring
    calc _ ≤ |orthoFlattenMetric φ δ y₁ i j - orthoFlattenMetric φ δ y₀ i j| +
          |(reflectMatrix * (orthoFlattenMetric φ δ (reflectVertical y₀) -
            orthoFlattenMetric φ δ (reflectVertical y₂)) * reflectMatrix) i j| := abs_add_le _ _
      _ ≤ L_A * ‖y₁ - y₀‖ + L_A * ‖y₀ - y₂‖ := add_le_add h1 h2
      _ = L_A * (‖y₁ - y₀‖ + ‖y₀ - y₂‖) := by ring
      _ = L_A * ‖y₁ - y₂‖ := by rw [hnorm_sum]
  refine ⟨C_A, L_A, hCA, hLA, fun y i j ↦ ?_, fun y₁ y₂ i j ↦ ?_⟩
  · by_cases hy : 0 ≤ verticalCoord y
    · rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy]; exact hA_bd y i j
    · rw [orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy), habs_conj]
      exact hA_bd (reflectVertical y) i j
  · by_cases hy₁ : 0 ≤ verticalCoord y₁ <;> by_cases hy₂ : 0 ≤ verticalCoord y₂
    · rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy₁,
        orthoFlattenReflectedMetric_of_nonneg φ δ hy₂]
      exact hA_lip y₁ y₂ i j
    · exact hcross hy₁ (lt_of_not_ge hy₂) i j
    · rw [abs_sub_comm, norm_sub_rev]
      exact hcross hy₂ (lt_of_not_ge hy₁) i j
    · rw [orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy₁),
        orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy₂)]
      have hsub :
          (reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y₁) * reflectMatrix) i j -
          (reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y₂) * reflectMatrix) i j =
          (reflectMatrix * (orthoFlattenMetric φ δ (reflectVertical y₁) -
            orthoFlattenMetric φ δ (reflectVertical y₂)) * reflectMatrix) i j := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      rw [hsub, habs_conj, Matrix.sub_apply, ← norm_reflectVertical_sub y₁ y₂]
      exact hA_lip (reflectVertical y₁) (reflectVertical y₂) i j

public lemma isUnit_det_orthoFlattenReflectedMetric {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    IsUnit (orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y).det := by
  let δ := orthoFlattenDelta M
  have hA_det : ∀ z : Euclid3, 0 < (orthoFlattenMetric φ δ z).det := fun z ↦ by
    have hdet_pos : 0 < (orthoFlattenJacMatrix φ δ z).det :=
      lt_of_lt_of_le (by norm_num) (det_orthoFlattenJacMatrix_ge hM hφ_cd hφ_bd hφ_lip z)
    rw [orthoFlattenMetric_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
      Matrix.det_transpose]
    positivity
  by_cases hy : 0 ≤ verticalCoord y
  · rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy]
    exact isUnit_iff_ne_zero.mpr (hA_det y).ne'
  · rw [orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy),
      Matrix.det_mul, Matrix.det_mul, reflectMatrix_det]
    exact isUnit_iff_ne_zero.mpr (by nlinarith [hA_det (reflectVertical y)])

public lemma orthoFlattenReflectedMetric_mul_inv {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y *
      orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y = 1 := by
  rw [orthoFlattenReflectedInvMetric_eq]
  exact Matrix.mul_nonsing_inv _
    (isUnit_det_orthoFlattenReflectedMetric hM hφ_cd hφ_bd hφ_lip y)

public lemma orthoFlattenReflectedInvMetric_mul {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y *
      orthoFlattenReflectedMetric φ (orthoFlattenDelta M) y = 1 := by
  rw [orthoFlattenReflectedInvMetric_eq]
  exact Matrix.nonsing_inv_mul _
    (isUnit_det_orthoFlattenReflectedMetric hM hφ_cd hφ_bd hφ_lip y)

public lemma orthoFlattenReflectedInvMetric_transpose {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    (orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y)ᵀ =
      orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y := by
  let δ := orthoFlattenDelta M
  let A := orthoFlattenReflectedMetric φ δ y
  let B := orthoFlattenReflectedInvMetric φ δ y
  have hAB : A * B = 1 := orthoFlattenReflectedMetric_mul_inv hM hφ_cd hφ_bd hφ_lip y
  have hAt : Aᵀ = A := orthoFlattenReflectedMetric_transpose φ δ y
  have hBtA : Bᵀ * A = 1 := by
    have h := congrArg Matrix.transpose hAB
    rwa [Matrix.transpose_mul, Matrix.transpose_one, hAt] at h
  calc Bᵀ = Bᵀ * 1 := (Matrix.mul_one _).symm
    _ = Bᵀ * (A * B) := by rw [hAB]
    _ = (Bᵀ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [hBtA, Matrix.one_mul]

public lemma orthoFlattenReflectedInvMetric_reflect {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) (y : Euclid3) :
    orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) (reflectVertical y) =
      reflectMatrix * orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y * reflectMatrix := by
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  let A := orthoFlattenReflectedMetric φ δ
  let B := orthoFlattenReflectedInvMetric φ δ
  have hmul : A (reflectVertical y) * (reflectMatrix * B y * reflectMatrix) = 1 := by
    dsimp only [A, B]
    rw [orthoFlattenReflectedMetric_reflect hM hφ_cd hφ_bd hφ_lip hδ y]
    calc (reflectMatrix * A y * reflectMatrix) * (reflectMatrix * B y * reflectMatrix)
        = reflectMatrix * (A y * ((reflectMatrix * reflectMatrix) * B y)) * reflectMatrix := by
          simp only [Matrix.mul_assoc]
      _ = reflectMatrix * (A y * B y) * reflectMatrix := by
          rw [reflectMatrix_mul_self, Matrix.one_mul]
      _ = reflectMatrix * reflectMatrix := by
          rw [orthoFlattenReflectedMetric_mul_inv hM hφ_cd hφ_bd hφ_lip y, Matrix.mul_one]
      _ = 1 := reflectMatrix_mul_self
  calc B (reflectVertical y)
      = B (reflectVertical y) * 1 := (Matrix.mul_one _).symm
    _ = B (reflectVertical y) *
        (A (reflectVertical y) * (reflectMatrix * B y * reflectMatrix)) := by rw [hmul]
    _ = (B (reflectVertical y) * A (reflectVertical y)) *
        (reflectMatrix * B y * reflectMatrix) := (Matrix.mul_assoc _ _ _).symm
    _ = reflectMatrix * B y * reflectMatrix := by
        rw [orthoFlattenReflectedInvMetric_mul hM hφ_cd hφ_bd hφ_lip (reflectVertical y),
          Matrix.one_mul]

end MetricAndReflection

section EllipticityAndLipschitzB

public theorem uniformlyEllipticOn_orthoFlattenReflectedMetric {φ : Eucl2D → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn Set.univ
      (orthoFlattenReflectedMetric φ (orthoFlattenDelta M)) lam Lam := by
  let δ := orthoFlattenDelta M
  have hδ := orthoFlattenDelta_pos hM
  obtain ⟨C_Ψ, hCΨ, hΨ_bd⟩ := norm_fderiv_orthoFlattenMap_le hM hφ_cd hφ_bd hφ_lip hδ
  obtain ⟨C_det, _, hCdet, _, hdet_bd, _⟩ :=
    det_orthoFlattenJacMatrix_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨Θ, _, _, _, ⟨C_inv, hCinv, hΘ_bd⟩, _, _, hcomp_left, _⟩ :=
    exists_orthoFlattenInv hM hφ_cd hφ_bd hφ_lip
  let lam : ℝ := (C_det * C_inv ^ 2)⁻¹
  let Lam : ℝ := 4 * C_Ψ ^ 2 + lam
  have hlam_pos : 0 < lam := by positivity
  have hA_ell : ∀ z : Euclid3,
      (∀ ξ : Euclid3, lam * ‖ξ‖ ^ 2 ≤ (orthoFlattenMetric φ δ z).toQuadraticForm' ξ) ∧
      (∀ η ξ : Euclid3, |WithLp.ofLp η ⬝ᵥ (orthoFlattenMetric φ δ z *ᵥ WithLp.ofLp ξ)| ≤
        Lam * ‖η‖ * ‖ξ‖) := by
    intro z
    have hdet_pos : 0 < (orthoFlattenJacMatrix φ δ z).det := by linarith [(hdet_bd z).1]
    constructor
    · intro ξ
      rw [orthoFlattenMetric_quadForm]
      have hξ_le : ‖ξ‖ ≤ C_inv * ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ := by
        have h1 := congrArg (fun T : Euclid3 →L[ℝ] Euclid3 ↦ T ξ) (hcomp_left z)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
        conv_lhs => rw [← h1]
        exact ((fderiv ℝ Θ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hΘ_bd _) (norm_nonneg _))
      have hsq : ‖ξ‖ ^ 2 ≤ C_inv ^ 2 * ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hξ_le
        rwa [mul_pow] at this
      have hdet_inv : C_det⁻¹ ≤ ((orthoFlattenJacMatrix φ δ z).det)⁻¹ :=
        (inv_le_inv₀ hCdet hdet_pos).mpr (hdet_bd z).2
      have hlow : (C_inv ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ ^ 2 := by
        rw [inv_mul_le_iff₀ (by positivity)]
        exact hsq
      calc lam * ‖ξ‖ ^ 2
          = C_det⁻¹ * ((C_inv ^ 2)⁻¹ * ‖ξ‖ ^ 2) := by
              dsimp only [lam]; rw [mul_inv, mul_assoc]
        _ ≤ ((orthoFlattenJacMatrix φ δ z).det)⁻¹ * ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ ^ 2 :=
            mul_le_mul hdet_inv hlow (by positivity) (inv_nonneg.mpr hdet_pos.le)
    · intro η ξ
      rw [orthoFlattenMetric_bilinForm, abs_mul, abs_of_pos (inv_pos.mpr hdet_pos)]
      have hdi : ((orthoFlattenJacMatrix φ δ z).det)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ hdet_pos (by norm_num)]; linarith [(hdet_bd z).1]
      have hη : ‖fderiv ℝ (orthoFlattenMap φ δ) z η‖ ≤ C_Ψ * ‖η‖ :=
        ((fderiv ℝ _ z).le_opNorm η).trans (mul_le_mul_of_nonneg_right (hΨ_bd z) (norm_nonneg η))
      have hξ : ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ ≤ C_Ψ * ‖ξ‖ :=
        ((fderiv ℝ _ z).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hΨ_bd z) (norm_nonneg ξ))
      have hin : |⟪fderiv ℝ (orthoFlattenMap φ δ) z η, fderiv ℝ (orthoFlattenMap φ δ) z ξ⟫_ℝ| ≤
          C_Ψ ^ 2 * ‖η‖ * ‖ξ‖ := by
        calc _ ≤ ‖fderiv ℝ (orthoFlattenMap φ δ) z η‖ * ‖fderiv ℝ (orthoFlattenMap φ δ) z ξ‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (C_Ψ * ‖η‖) * (C_Ψ * ‖ξ‖) := mul_le_mul hη hξ (norm_nonneg _) (by positivity)
          _ = C_Ψ ^ 2 * ‖η‖ * ‖ξ‖ := by ring
      calc _ ≤ 4 * (C_Ψ ^ 2 * ‖η‖ * ‖ξ‖) := mul_le_mul hdi hin (abs_nonneg _) (by norm_num)
        _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
            have hnn : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg η) (norm_nonneg ξ)
            dsimp only [Lam]; nlinarith
  refine ⟨lam, Lam, TauCeti.PDE.uniformlyEllipticOn_iff.mpr
    ⟨hlam_pos, by dsimp only [Lam]; nlinarith, fun y _ ↦ ?_⟩⟩
  by_cases hy : 0 ≤ verticalCoord y
  · rw [orthoFlattenReflectedMetric_of_nonneg φ δ hy]
    exact hA_ell y
  · rw [orthoFlattenReflectedMetric_of_neg φ δ (lt_of_not_ge hy)]
    constructor
    · intro ξ
      rw [Matrix.toQuadraticForm'_apply]
      let ξ' : Euclid3 := WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp ξ)
      have hrew : WithLp.ofLp ξ ⬝ᵥ
          ((reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y) * reflectMatrix) *ᵥ
            WithLp.ofLp ξ) =
          (orthoFlattenMetric φ δ (reflectVertical y)).toQuadraticForm' ξ' := by
        rw [Matrix.toQuadraticForm'_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, ← reflectMatrix_transpose, Matrix.dotProduct_transpose_mulVec,
          reflectMatrix_transpose, dotProduct_comm]
      rw [hrew, ← norm_reflectMatrix_mulVec ξ]
      exact (hA_ell (reflectVertical y)).1 ξ'
    · intro η ξ
      let η' : Euclid3 := WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp η)
      let ξ' : Euclid3 := WithLp.toLp 2 (reflectMatrix *ᵥ WithLp.ofLp ξ)
      have hrew : WithLp.ofLp η ⬝ᵥ
          ((reflectMatrix * orthoFlattenMetric φ δ (reflectVertical y) * reflectMatrix) *ᵥ
            WithLp.ofLp ξ) =
          WithLp.ofLp η' ⬝ᵥ (orthoFlattenMetric φ δ (reflectVertical y) *ᵥ WithLp.ofLp ξ') := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← reflectMatrix_transpose, Matrix.dotProduct_transpose_mulVec,
          reflectMatrix_transpose, dotProduct_comm]
      rw [hrew, ← norm_reflectMatrix_mulVec η, ← norm_reflectMatrix_mulVec ξ]
      exact (hA_ell (reflectVertical y)).2 η' ξ'

public theorem uniformlyEllipticOn_orthoFlattenReflectedInvMetric {φ : Eucl2D → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn Set.univ
      (orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M)) lam Lam := by
  let δ := orthoFlattenDelta M
  obtain ⟨lam_A, Lam_A, hA_ell⟩ :=
    uniformlyEllipticOn_orthoFlattenReflectedMetric hM hφ_cd hφ_bd hφ_lip
  have hlamA : 0 < lam_A := hA_ell.pos
  have hleA : lam_A ≤ Lam_A := hA_ell.le
  have hLamA : 0 < Lam_A := lt_of_lt_of_le hlamA hleA
  let lam_B : ℝ := lam_A / Lam_A ^ 2
  let Lam_B : ℝ := lam_A⁻¹
  have hlamB_pos : 0 < lam_B := by positivity
  have hleB : lam_B ≤ Lam_B := by
    dsimp only [lam_B, Lam_B]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hlamA]
    nlinarith
  refine ⟨lam_B, Lam_B, TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hlamB_pos, hleB, fun y _ ↦ ?_⟩⟩
  let A := orthoFlattenReflectedMetric φ δ y
  let B := orthoFlattenReflectedInvMetric φ δ y
  have hAB : A * B = 1 := orthoFlattenReflectedMetric_mul_inv hM hφ_cd hφ_bd hφ_lip y
  have hnorm_B : ∀ ξ : Euclid3,
      ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp ξ)‖ ≤ lam_A⁻¹ * ‖ξ‖ := fun ξ ↦ by
    let w : Euclid3 := WithLp.toLp 2 (B *ᵥ WithLp.ofLp ξ)
    have hAw : A *ᵥ WithLp.ofLp w = WithLp.ofLp ξ := by
      change A *ᵥ (B *ᵥ WithLp.ofLp ξ) = WithLp.ofLp ξ
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have hlow : lam_A * ‖w‖ ^ 2 ≤ ‖w‖ * ‖ξ‖ := by
      have h1 := hA_ell.lower_bound (mem_univ y) w
      rw [Matrix.toQuadraticForm'_apply, hAw] at h1
      have h2 : WithLp.ofLp w ⬝ᵥ WithLp.ofLp ξ ≤ ‖w‖ * ‖ξ‖ := by
        have hin : WithLp.ofLp w ⬝ᵥ WithLp.ofLp ξ = ⟪w, ξ⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
        rw [hin]; exact real_inner_le_norm w ξ
      exact h1.trans h2
    by_cases hw : ‖w‖ = 0
    · rw [hw]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      have hmul : lam_A * ‖w‖ ≤ ‖ξ‖ := le_of_mul_le_mul_right (by nlinarith) hw_pos
      rwa [le_inv_mul_iff₀ hlamA]
  constructor
  · intro ξ
    let w : Euclid3 := WithLp.toLp 2 (B *ᵥ WithLp.ofLp ξ)
    have hAw : A *ᵥ WithLp.ofLp w = WithLp.ofLp ξ := by
      change A *ᵥ (B *ᵥ WithLp.ofLp ξ) = WithLp.ofLp ξ
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have hξ_le : ‖ξ‖ ≤ Lam_A * ‖w‖ := by
      have hsq : ‖ξ‖ ^ 2 ≤ Lam_A * ‖ξ‖ * ‖w‖ := by
        have h1 : ‖ξ‖ ^ 2 = WithLp.ofLp ξ ⬝ᵥ (A *ᵥ WithLp.ofLp w) := by
          rw [hAw, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
        rw [h1]
        exact (le_abs_self _).trans (hA_ell.upper_bound (mem_univ y) ξ w)
      by_cases hξ : ‖ξ‖ = 0
      · rw [hξ]; positivity
      · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ)
        exact le_of_mul_le_mul_right (by nlinarith) hξ_pos
    have hsq_le : ‖ξ‖ ^ 2 ≤ Lam_A ^ 2 * ‖w‖ ^ 2 := by
      have := (sq_le_sq₀ (norm_nonneg ξ) (by positivity)).mpr hξ_le
      rwa [mul_pow] at this
    have hq_eq : B.toQuadraticForm' ξ = A.toQuadraticForm' w := by
      rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, hAw, dotProduct_comm]
    rw [hq_eq]
    calc lam_B * ‖ξ‖ ^ 2
        = lam_A * (‖ξ‖ ^ 2 / Lam_A ^ 2) := by dsimp only [lam_B]; ring
      _ ≤ lam_A * ‖w‖ ^ 2 := by
          gcongr; rw [div_le_iff₀ (by positivity)]; linarith
      _ ≤ A.toQuadraticForm' w := hA_ell.lower_bound (mem_univ y) w
  · intro η ξ
    let w : Euclid3 := WithLp.toLp 2 (B *ᵥ WithLp.ofLp ξ)
    have hin : WithLp.ofLp η ⬝ᵥ (B *ᵥ WithLp.ofLp ξ) = ⟪η, w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [w]
    rw [hin]
    calc |⟪η, w⟫_ℝ| ≤ ‖η‖ * ‖w‖ := abs_real_inner_le_norm η w
      _ ≤ ‖η‖ * (lam_A⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_left (hnorm_B ξ) (norm_nonneg η)
      _ = Lam_B * ‖η‖ * ‖ξ‖ := by dsimp only [Lam_B]; ring

public lemma orthoFlattenReflectedInvMetric_bounds_and_lipschitz {φ : Eucl2D → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ) (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ C_B L_B : ℝ, 0 < C_B ∧ 0 < L_B ∧
      (∀ y i j, |orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y i j| ≤ C_B) ∧
      (∀ y₁ y₂ i j, |orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y₁ i j -
        orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y₂ i j| ≤ L_B * ‖y₁ - y₂‖) := by
  let δ := orthoFlattenDelta M
  obtain ⟨_, L_A, _, hLA, _, hA_lip⟩ :=
    orthoFlattenReflectedMetric_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  obtain ⟨_, Lam_B, hB_ell⟩ :=
    uniformlyEllipticOn_orthoFlattenReflectedInvMetric hM hφ_cd hφ_bd hφ_lip
  have hLamB : 0 < Lam_B := lt_of_lt_of_le hB_ell.pos hB_ell.le
  have hB_bd : ∀ y i j, |orthoFlattenReflectedInvMetric φ δ y i j| ≤ Lam_B := fun y i j ↦ by
    have h := hB_ell.upper_bound (mem_univ y)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [Matrix.mulVec, dotProduct] using h
  refine ⟨Lam_B, 9 * Lam_B ^ 2 * L_A, hLamB, by positivity, hB_bd, fun y₁ y₂ i j ↦ ?_⟩
  let A₁ := orthoFlattenReflectedMetric φ δ y₁
  let A₂ := orthoFlattenReflectedMetric φ δ y₂
  let B₁ := orthoFlattenReflectedInvMetric φ δ y₁
  let B₂ := orthoFlattenReflectedInvMetric φ δ y₂
  have hsub : B₁ - B₂ = B₁ * (A₂ - A₁) * B₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc B₁ A₂ B₂,
      orthoFlattenReflectedMetric_mul_inv hM hφ_cd hφ_bd hφ_lip y₂, Matrix.mul_one,
      orthoFlattenReflectedInvMetric_mul hM hφ_cd hφ_bd hφ_lip y₁, Matrix.one_mul]
  have hmid : ∀ a b, |(B₁ * (A₂ - A₁)) a b| ≤ 3 * Lam_B * (L_A * ‖y₁ - y₂‖) := fun a b ↦
    abs_matrix_mul_entry_le B₁ (A₂ - A₁) (hB_bd y₁) (fun k j' ↦ by
      rw [Matrix.sub_apply, abs_sub_comm]; exact hA_lip y₁ y₂ k j') hLamB.le a b
  have htot := abs_matrix_mul_entry_le (B₁ * (A₂ - A₁)) B₂ hmid (hB_bd y₂) (by positivity) i j
  rw [← hsub] at htot
  simpa [Matrix.sub_apply, show 3 * (3 * Lam_B * (L_A * ‖y₁ - y₂‖)) * Lam_B =
    9 * Lam_B ^ 2 * L_A * ‖y₁ - y₂‖ by ring] using htot

public theorem lipschitzWith_matrixBilinearForm_orthoFlattenReflectedInvMetric
    {φ : Eucl2D → ℝ} {M : ℝ} (hM : 0 < M) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_bd : ∀ y', ‖fderiv ℝ φ y'‖ ≤ M)
    (hφ_lip : ∀ a b, ‖fderiv ℝ φ a - fderiv ℝ φ b‖ ≤ M * ‖a - b‖) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun y : Euclid3 ↦ TauCeti.PDE.matrixBilinearForm
        (orthoFlattenReflectedInvMetric φ (orthoFlattenDelta M) y)) := by
  let δ := orthoFlattenDelta M
  obtain ⟨_, L_B, _, hLB, _, hB_lip⟩ :=
    orthoFlattenReflectedInvMetric_bounds_and_lipschitz hM hφ_cd hφ_bd hφ_lip
  let K : ℝ≥0 := NNReal.mk (9 * L_B) (by positivity)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← TauCeti.PDE.matrixBilinearForm_sub]
  calc ‖TauCeti.PDE.matrixBilinearForm
        (orthoFlattenReflectedInvMetric φ δ y₁ - orthoFlattenReflectedInvMetric φ δ y₂)‖
      ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          |(orthoFlattenReflectedInvMetric φ δ y₁ - orthoFlattenReflectedInvMetric φ δ y₂) i j| :=
        TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, L_B * ‖y₁ - y₂‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB_lip y₁ y₂ i j
    _ = (K : ℝ) * ‖y₁ - y₂‖ := by
        simp [K, NNReal.coe_mk]; ring

end EllipticityAndLipschitzB

end MeasureTheory
