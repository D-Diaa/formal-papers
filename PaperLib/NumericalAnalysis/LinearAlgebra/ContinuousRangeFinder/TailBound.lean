module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ContinuousRangeFinder.CovarianceHelpers
public import PaperLib.NumericalAnalysis.LinearAlgebra.Quasimatrix
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedRangeFinder
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Boullé–Townsend Continuous Randomized Range Finder Frobenius Tail Bounds

This module proves the Boullé–Townsend (2022) Frobenius tail bounds for the Continuous Randomized
Range Finder applied to a Hilbert–Schmidt operator `F : H₁ →L[ℝ] H₂` sketched with `k + p` i.i.d.
samples `g ~ μ^⊗(k+p)` from a centered Gaussian measure `μ` on a separable Hilbert space `H₁`:

1. **Deterministic structural Schur-complement bound**: on the full-row-rank event
   `(Ω₁ * Ω₁ᵀ).PosDef`,
   `‖complRangeProj (F ∘ g) ∘L F‖_HS² ≤ ‖F ∘L complRangeProj V‖_HS² + S(Ω₁, X₂)²`.
2. **Conditional Gaussian Lipschitz concentration**: for each good `Ω₁`, `S(Ω₁, ·)` is
   `‖T‖_HS √(tr(K_V⁻¹ (Ω₁ Ω₁ᵀ)⁻¹))`-Lipschitz with second moment bounded by
   `‖T‖_HS² α (1 + 3 t² / (p + 1))`, yielding conditional tail `≤ exp (-s ^ 2)`.
3. **General-subspace and SVD-optimal Frobenius tail bounds**: Tonelli integration and a union
   bound with the weighted inverse-Wishart tail yield probability at least `1 - t^(-p) - exp(-s²)`
   for any orthonormal `V` with `K_V.PosDef`, and Schmidt decomposition extracts top-`k` right
   singular vectors attaining `√(∑' n, (F.singularValue (n + k) : ℝ) ^ 2)`.

## Main declarations

- `ProbabilityTheory.measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le_of_orthonormal`
- `ProbabilityTheory.measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le`
- `ProbabilityTheory.exists_top_rightSingularVectors_complRangeProj_tail`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

namespace ProbabilityTheory

section ContinuousRangeFinderBounds

/-! ### 1. Algebraic and Deterministic Structural Bounds -/

private lemma boulleTownsend_alg_const {p : ℕ} (hp : 4 ≤ p) {t s : ℝ} (ht : 1 ≤ t) (hs : 2 ≤ s) :
    (Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) +
        Real.sqrt (6 / ((p : ℝ) + 1)) * t * s) ^ 2 ≤ 3 * t ^ 2 * s ^ 2 := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hp
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have h1 : 1 + 3 * t ^ 2 / ((p : ℝ) + 1) ≤ (2 / 5 : ℝ) * (t * s) ^ 2 := by
    have hdiv : 3 * t ^ 2 / ((p : ℝ) + 1) ≤ 3 * t ^ 2 / 5 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpR
    nlinarith
  have h2 : 6 / ((p : ℝ) + 1) ≤ (6 / 5 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  have hsum : Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) +
      Real.sqrt (6 / ((p : ℝ) + 1)) * t * s ≤
      (Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) * (t * s) := by
    rw [mul_assoc (Real.sqrt (6 / ((p : ℝ) + 1))) t s]
    calc Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) + Real.sqrt (6 / ((p : ℝ) + 1)) * (t * s)
        ≤ Real.sqrt ((2 / 5 : ℝ) * (t * s) ^ 2) + Real.sqrt (6 / 5) * (t * s) := by gcongr
      _ = (Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) * (t * s) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
  have h_coeff : (Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) ^ 2 ≤ 3 := by
    have hmul : Real.sqrt (2 / 5) * Real.sqrt (6 / 5) = Real.sqrt 12 / 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 / 5 : ℝ) * (6 / 5) = 12 / 25 by norm_num,
        Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h12 : Real.sqrt 12 < 7 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    calc (Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) ^ 2
        = Real.sqrt (2 / 5) ^ 2 + Real.sqrt (6 / 5) ^ 2 +
            2 * (Real.sqrt (2 / 5) * Real.sqrt (6 / 5)) := by ring
      _ = 2 / 5 + 6 / 5 + 2 * (Real.sqrt 12 / 5) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), hmul]
      _ ≤ 3 := by linarith
  calc (Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) + Real.sqrt (6 / ((p : ℝ) + 1)) * t * s) ^ 2
      ≤ ((Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) * (t * s)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
    _ = (Real.sqrt (2 / 5) + Real.sqrt (6 / 5)) ^ 2 * (t * s) ^ 2 := by ring
    _ ≤ 3 * (t * s) ^ 2 := mul_le_mul_of_nonneg_right h_coeff (sq_nonneg _)
    _ = 3 * t ^ 2 * s ^ 2 := by ring

private lemma abs_sqrt_sum_norm_sq_sub_le {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    (v w : Fin k → H) :
    |Real.sqrt (∑ r : Fin k, ‖v r‖ ^ 2) - Real.sqrt (∑ r : Fin k, ‖w r‖ ^ 2)| ≤
      Real.sqrt (∑ r : Fin k, ‖v r - w r‖ ^ 2) := by
  let v' : PiLp 2 (fun _ : Fin k ↦ H) := (WithLp.equiv 2 (Fin k → H)).symm v
  let w' : PiLp 2 (fun _ : Fin k ↦ H) := (WithLp.equiv 2 (Fin k → H)).symm w
  have hnorm (u : PiLp 2 (fun _ : Fin k ↦ H)) :
      ‖u‖ = Real.sqrt (∑ r : Fin k, ‖u r‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2]
  simpa [v', w', hnorm] using abs_norm_sub_norm_le v' w'

private lemma hilbertSchmidtNorm_complRangeProj_comp_sq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {k p : ℕ} {V : Fin k → H₁} (hV : Orthonormal ℝ V)
    (K : H₁ →L[ℝ] H₁)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, K (V j)⟫_ℝ).PosDef)
    {F : H₁ →L[ℝ] H₂} (hF : F.IsHilbertSchmidt) (g : Fin (k + p) → H₁)
    (hpd : (whitenedSketchMap K V g * (whitenedSketchMap K V g)ᵀ).PosDef) :
    let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
    let Ω₁ := whitenedSketchMap K V g
    let Z := Ω₁.pinv * (CFC.sqrt K_V)⁻¹
    (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm ^ 2 ≤
      (F ∘L HilbertQuasimatrix.complRangeProj V).hilbertSchmidtNorm ^ 2 +
        ∑ r : Fin k, ‖(F ∘L HilbertQuasimatrix.complRangeProj V)
          (schurRegressionCLM K V (EuclideanSpace.single r 1) +
            ∑ j : Fin (k + p), Z j r • schurResidualCLM K V (g j))‖ ^ 2 := by
  intro K_V Ω₁ Z
  let A_V := HilbertQuasimatrix.analysisCLM V
  let M_V := schurRegressionCLM K V
  let L₂ := schurResidualCLM K V
  let R_K := CFC.sqrt K_V
  let R_K_inv := R_K⁻¹
  have hRK_mul : R_K * R_K = K_V := CFC.sqrt_mul_sqrt_self K_V hKV.posSemidef.nonneg
  have hKV_unit : IsUnit K_V := hKV.isUnit
  have hRK_det : IsUnit R_K.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_left (hRK_mul.symm ▸ hKV_unit))
  have hRK_inv : R_K * R_K_inv = 1 := Matrix.mul_nonsing_inv R_K hRK_det
  let G_V : Matrix (Fin k) (Fin (k + p)) ℝ := Matrix.of fun i j ↦ ⟪V i, g j⟫_ℝ
  have hΩ_eq : Ω₁ = R_K_inv * G_V := by
    ext i j
    simp [Ω₁, whitenedSketchMap_apply, R_K_inv, R_K, K_V, G_V, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  have hGZ : G_V * Z = 1 := by
    have h1 := (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hpd).2.2.1
    calc G_V * Z = (R_K * (R_K_inv * G_V)) * (Ω₁.pinv * R_K_inv) := by
          rw [← Matrix.mul_assoc R_K, hRK_inv, Matrix.one_mul]
      _ = R_K * (Ω₁ * Ω₁.pinv) * R_K_inv := by rw [← hΩ_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hRK_inv]
  let z (r : Fin k) : H₁ := ∑ j : Fin (k + p), Z j r • g j
  have hAV_z (r : Fin k) : A_V (z r) = EuclideanSpace.single r 1 := by
    ext i; simp only [A_V, HilbertQuasimatrix.analysisCLM_apply, z, inner_sum, inner_smul_right]
    calc ∑ j : Fin (k + p), Z j r * ⟪V i, g j⟫_ℝ = (G_V * Z) i r := by
          simp [G_V, Matrix.mul_apply, mul_comm]
      _ = if i = r then 1 else 0 := by rw [hGZ, Matrix.one_apply]
      _ = (EuclideanSpace.single r (1 : ℝ)) i := by
          rw [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hz_eq (r : Fin k) :
      z r = M_V (EuclideanSpace.single r 1) + ∑ j : Fin (k + p), Z j r • L₂ (g j) := by
    have hsplit (j : Fin (k + p)) : g j = M_V (A_V (g j)) + L₂ (g j) := by
      simp [L₂, M_V, A_V, schurResidualCLM_apply]
    have hsum_A : ∑ j : Fin (k + p), Z j r • A_V (g j) = EuclideanSpace.single r 1 := by
      rw [← hAV_z r]; ext i; simp [z, A_V]
    have hz1 : z r = ∑ j : Fin (k + p), (M_V (Z j r • A_V (g j)) + Z j r • L₂ (g j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ← smul_add, ← hsplit]
    rw [hz1, Finset.sum_add_distrib, ← map_sum, hsum_A]
  have hcompl_z (r : Fin k) : HilbertQuasimatrix.complRangeProj V (z r) = z r - V r := by
    rw [HilbertQuasimatrix.complRangeProj_def, sub_apply, ContinuousLinearMap.id_apply,
      HilbertQuasimatrix.rangeProj_apply_eq_sum_of_orthonormal hV]
    congr 1
    have hcoord (i : Fin k) : ⟪V i, z r⟫_ℝ = if i = r then 1 else 0 := by
      simpa [A_V, EuclideanSpace.single, PiLp.single_apply, eq_comm] using
        congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u i) (hAV_z r)
    simp [hcoord]
  let W : H₁ →L[ℝ] H₂ := ∑ r : Fin k, InnerProductSpace.rankOne ℝ (F (z r)) (V r)
  have hW_mem (x : H₁) : W x ∈ HilbertQuasimatrix.colSpan (F ∘ g) := by
    simp only [W, sum_apply, InnerProductSpace.rankOne_apply]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    rw [show F (z r) = ∑ j : Fin (k + p), Z j r • (F ∘ g) j by simp [z, map_sum, map_smul]]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (HilbertQuasimatrix.mem_colSpan_self _ j)
  have h_pt (x : H₁) : ‖(HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F) x‖ ≤ ‖(F - W) x‖ := by
    have horth : ⟪F x - (HilbertQuasimatrix.colSpan (F ∘ g)).starProjection (F x),
        (HilbertQuasimatrix.colSpan (F ∘ g)).starProjection (F x) - W x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.sub_starProjection_mem_orthogonal (F x)) _
        ((HilbertQuasimatrix.colSpan (F ∘ g)).sub_mem
          (Submodule.starProjection_apply_mem _ _) (hW_mem x))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sub_add_sub_cancel] at hpyth
    have hsq : ‖(HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F) x‖ ^ 2 ≤ ‖(F - W) x‖ ^ 2 := by
      rw [ContinuousLinearMap.comp_apply, HilbertQuasimatrix.complRangeProj_def, sub_apply,
        ContinuousLinearMap.id_apply, HilbertQuasimatrix.rangeProj_def, sub_apply]
      simp_rw [sq]; rw [hpyth]
      linarith [mul_self_nonneg ‖(HilbertQuasimatrix.colSpan (F ∘ g)).starProjection (F x) - W x‖]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hV_inj : Function.Injective V := hV.linearIndependent.injective
  obtain ⟨B, b, hsub, hb_coe⟩ :=
    ((orthonormal_subtype_range hV_inj).2 hV).exists_hilbertBasis_extension
  let v_idx (r : Fin k) : B := ⟨V r, hsub ⟨r, rfl⟩⟩
  have hv_idx_inj : Function.Injective v_idx := fun _ _ h ↦ hV_inj (congrArg Subtype.val h)
  have hb_v (r : Fin k) : b (v_idx r) = V r := by rw [hb_coe]
  let T := F ∘L HilbertQuasimatrix.complRangeProj V
  have hFW_v (r : Fin k) : ‖(F - W) (b (v_idx r))‖ =
      ‖T (M_V (EuclideanSpace.single r 1) + ∑ j : Fin (k + p), Z j r • L₂ (g j))‖ := by
    have hW_v : W (V r) = F (z r) := by
      simp only [W, sum_apply, InnerProductSpace.rankOne_apply]
      rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [hV.2 hi])
        (fun h ↦ (h (Finset.mem_univ r)).elim)]
      simp [hV.1 r]
    rw [hb_v r, sub_apply, hW_v, ← map_sub, ← neg_sub (z r) (V r), map_neg, norm_neg,
      ← hcompl_z r, ← hz_eq r]; rfl
  have hFW_other (i : B) (hi : i ∉ Set.range v_idx) : (F - W) (b i) = T (b i) := by
    have horth (r : Fin k) : ⟪V r, b i⟫_ℝ = 0 := (hb_v r) ▸ b.orthonormal.2 fun h ↦ hi ⟨r, h⟩
    have hW0 : W (b i) = 0 := by simp [W, InnerProductSpace.rankOne_apply, horth]
    have hP0 : HilbertQuasimatrix.complRangeProj V (b i) = b i := by
      rw [HilbertQuasimatrix.complRangeProj_def, sub_apply, ContinuousLinearMap.id_apply,
        HilbertQuasimatrix.rangeProj_apply_eq_sum_of_orthonormal hV]; simp [horth]
    simp [T, hW0, hP0]
  have hT_fin : T.hilbertSchmidtEnergy b ≠ ⊤ :=
    (T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).1 (hF.comp_right _)
  have hFW_energy : (F - W).hilbertSchmidtEnergy b = T.hilbertSchmidtEnergy b +
      ∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1) +
        ∑ j : Fin (k + p), Z j r • L₂ (g j))‖ₑ ^ 2 := by
    classical
    let c (r : Fin k) : ℝ≥0∞ := ‖T (M_V (EuclideanSpace.single r 1) +
      ∑ j : Fin (k + p), Z j r • L₂ (g j))‖ₑ ^ 2
    have hterm (i : B) : ‖(F - W) (b i)‖ₑ ^ 2 =
        ‖T (b i)‖ₑ ^ 2 + ∑ r : Fin k, if i = v_idx r then c r else 0 := by
      by_cases hi : ∃ r : Fin k, i = v_idx r
      · obtain ⟨r, rfl⟩ := hi
        have hT0 : T (b (v_idx r)) = 0 := by rw [hb_v r]; simp [T]
        rw [hT0, eNorm_zero, zero_pow two_ne_zero, zero_add,
          Finset.sum_eq_single r
            (fun q _ hq ↦ by
              have hne : v_idx r ≠ v_idx q := fun h ↦ hq (hv_idx_inj h).symm
              simp only [hne, ↓reduceIte])
            (fun h ↦ (h (Finset.mem_univ r)).elim)]
        simp only [↓reduceIte, c]
        rw [← ofReal_norm, ← ofReal_norm, hFW_v r]
      · have hi' : i ∉ Set.range v_idx := fun ⟨r, hr⟩ ↦ hi ⟨r, hr.symm⟩
        rw [hFW_other i hi',
          Finset.sum_eq_zero fun r _ ↦ by
            have hne : i ≠ v_idx r := fun h ↦ hi ⟨r, h⟩
            simp only [hne, ↓reduceIte],
          add_zero]
    simp_rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, hterm]
    rw [tsum_add]
    congr 1
    rw [Summable.tsum_finsetSum (f := fun r a ↦ if a = v_idx r then c r else 0)
      (fun _ _ ↦ CompleteLattice.summable)]
    exact Finset.sum_congr rfl fun r _ ↦ tsum_ite_eq (v_idx r) (fun _ ↦ c r)
  have hcomp_le : (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtEnergy b ≤
      (F - W).hilbertSchmidtEnergy b := by
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_le_tsum fun i ↦ by
      gcongr; simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (h_pt (b i))
  have hFW_fin : (F - W).hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [hFW_energy]
    exact ENNReal.add_ne_top.2
      ⟨hT_fin, (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.pow_lt_top eNorm_lt_top).ne⟩
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b, ContinuousLinearMap.sq_hilbertSchmidtNorm T b]
  calc ((HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtEnergy b).toReal
      ≤ ((F - W).hilbertSchmidtEnergy b).toReal := ENNReal.toReal_mono hFW_fin hcomp_le
    _ = (T.hilbertSchmidtEnergy b).toReal + ∑ r : Fin k,
          ‖T (M_V (EuclideanSpace.single r 1) + ∑ j : Fin (k + p), Z j r • L₂ (g j))‖ ^ 2 := by
        rw [hFW_energy, ENNReal.toReal_add hT_fin
          (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.pow_lt_top eNorm_lt_top).ne,
          ENNReal.toReal_sum fun _ _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne]
        simp_rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

/-! ### 2. Conditional Gaussian Lipschitz Concentration Helpers -/

private lemma frobenius_sq_pseudoinverse_weighted {k m : ℕ}
    {K_V : Matrix (Fin k) (Fin k) ℝ} (hKV : K_V.PosDef)
    {Ω₁ : Matrix (Fin k) (Fin m) ℝ} (hpd : (Ω₁ * Ω₁ᵀ).PosDef) :
    let Z_pd := Ω₁ᵀ * (Ω₁ * Ω₁ᵀ)⁻¹ * (CFC.sqrt K_V)⁻¹
    ∑ r : Fin k, ∑ j : Fin m, (Z_pd j r) ^ 2 = (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace := by
  intro Z_pd
  let R_K := CFC.sqrt K_V
  let R_K_inv := R_K⁻¹
  have hRK_mul : R_K * R_K = K_V := CFC.sqrt_mul_sqrt_self K_V hKV.posSemidef.nonneg
  have hRK_det : IsUnit R_K.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_mul_isUnit_left (hRK_mul.symm ▸ hKV.isUnit))
  have hRK_inv : R_K * R_K_inv = 1 := Matrix.mul_nonsing_inv R_K hRK_det
  have hRK_symm : R_Kᵀ = R_K :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K_V)).isHermitian.isSymm
  have hRK_inv_symm : R_K_invᵀ = R_K_inv := by rw [Matrix.transpose_nonsing_inv, hRK_symm]
  have hpinv := TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hpd
  have hZ_eq : Z_pd = Ω₁.pinv * R_K_inv := by simp [Z_pd, R_K_inv, R_K, hpinv.2.1]
  have hR_inv_sq : R_K_inv * R_K_inv = K_V⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc K_V * (R_K_inv * R_K_inv) = (R_K * R_K) * (R_K_inv * R_K_inv) := by rw [hRK_mul]
      _ = R_K * ((R_K * R_K_inv) * R_K_inv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRK_inv, Matrix.one_mul, hRK_inv]
  have hmat : Z_pdᵀ * Z_pd = R_K_inv * (Ω₁ * Ω₁ᵀ)⁻¹ * R_K_inv := by
    rw [hZ_eq, Matrix.transpose_mul, hRK_inv_symm, Matrix.mul_assoc,
      ← Matrix.mul_assoc Ω₁.pinvᵀ, hpinv.2.2.2, Matrix.mul_assoc]
  have htr1 : (Z_pdᵀ * Z_pd).trace = ∑ r : Fin k, ∑ j : Fin m, (Z_pd j r) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [← htr1, hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR_inv_sq]

private lemma lipschitzWith_schurResidualNorm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {k m : ℕ} (T : H₁ →L[ℝ] H₂) (hT : T.IsHilbertSchmidt)
    (u₀ : Fin k → H₁) (Z : Matrix (Fin m) (Fin k) ℝ) {trZ : ℝ}
    (htr : ∑ r : Fin k, ∑ j : Fin m, (Z j r) ^ 2 = trZ) :
    LipschitzWith (T.hilbertSchmidtNorm * Real.sqrt trZ).toNNReal
      (fun y : PiLp 2 (fun _ : Fin m ↦ H₁) ↦
        Real.sqrt (∑ r : Fin k, ‖T (u₀ r + ∑ j : Fin m, Z j r • y j)‖ ^ 2)) := by
  obtain ⟨ι₁, b₁, -⟩ := exists_hilbertBasis ℝ H₁
  have hT_fin : T.hilbertSchmidtEnergy b₁ ≠ ⊤ :=
    (T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₁).1 hT
  have hT_op_le : ‖T‖ ≤ T.hilbertSchmidtNorm := T.norm_le_hilbertSchmidtNorm b₁ hT_fin
  have htr_nn : 0 ≤ trZ := htr ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hKL_nn : 0 ≤ T.hilbertSchmidtNorm * Real.sqrt trZ :=
    mul_nonneg T.hilbertSchmidtNorm_nonneg (Real.sqrt_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hKL_nn]
  refine (abs_sqrt_sum_norm_sq_sub_le _ _).trans ?_
  have hdiff_sum : ∑ r : Fin k, ‖T (u₀ r + ∑ j : Fin m, Z j r • y₁ j) -
        T (u₀ r + ∑ j : Fin m, Z j r • y₂ j)‖ ^ 2 ≤
      (T.hilbertSchmidtNorm * Real.sqrt trZ) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    have hterm_le (r : Fin k) : ‖T (u₀ r + ∑ j : Fin m, Z j r • y₁ j) -
          T (u₀ r + ∑ j : Fin m, Z j r • y₂ j)‖ ^ 2 ≤
        T.hilbertSchmidtNorm ^ 2 * (∑ j : Fin m, (Z j r) ^ 2) * ‖y₁ - y₂‖ ^ 2 := by
      have heq : T (u₀ r + ∑ j : Fin m, Z j r • y₁ j) - T (u₀ r + ∑ j : Fin m, Z j r • y₂ j) =
          T (∑ j : Fin m, Z j r • (y₁ j - y₂ j)) := by
        rw [← map_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact congrArg T (Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm)
      rw [heq]
      have h1 : ‖T (∑ j : Fin m, Z j r • (y₁ j - y₂ j))‖ ≤
          T.hilbertSchmidtNorm * ∑ j : Fin m, |Z j r| * ‖y₁ j - y₂ j‖ := by
        calc ‖T (∑ j : Fin m, Z j r • (y₁ j - y₂ j))‖
            ≤ ‖T‖ * ‖∑ j : Fin m, Z j r • (y₁ j - y₂ j)‖ := T.le_opNorm _
          _ ≤ T.hilbertSchmidtNorm * ‖∑ j : Fin m, Z j r • (y₁ j - y₂ j)‖ :=
              mul_le_mul_of_nonneg_right hT_op_le (norm_nonneg _)
          _ ≤ T.hilbertSchmidtNorm * ∑ j : Fin m, ‖Z j r • (y₁ j - y₂ j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) T.hilbertSchmidtNorm_nonneg
          _ = T.hilbertSchmidtNorm * ∑ j : Fin m, |Z j r| * ‖y₁ j - y₂ j‖ := by
              simp_rw [norm_smul, Real.norm_eq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun j ↦ |Z j r|) (fun j ↦ ‖y₁ j - y₂ j‖)
      simp_rw [sq_abs] at hcs
      have hy_norm : ∑ j : Fin m, ‖y₁ j - y₂ j‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hy_norm] at hcs
      calc ‖T (∑ j : Fin m, Z j r • (y₁ j - y₂ j))‖ ^ 2
          ≤ (T.hilbertSchmidtNorm * ∑ j : Fin m, |Z j r| * ‖y₁ j - y₂ j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = T.hilbertSchmidtNorm ^ 2 * (∑ j : Fin m, |Z j r| * ‖y₁ j - y₂ j‖) ^ 2 := by ring
        _ ≤ T.hilbertSchmidtNorm ^ 2 * ((∑ j : Fin m, (Z j r) ^ 2) * ‖y₁ - y₂‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = T.hilbertSchmidtNorm ^ 2 * (∑ j : Fin m, (Z j r) ^ 2) * ‖y₁ - y₂‖ ^ 2 := by ring
    calc ∑ r : Fin k, ‖T (u₀ r + ∑ j : Fin m, Z j r • y₁ j) -
            T (u₀ r + ∑ j : Fin m, Z j r • y₂ j)‖ ^ 2
        ≤ ∑ r : Fin k, T.hilbertSchmidtNorm ^ 2 * (∑ j : Fin m, (Z j r) ^ 2) * ‖y₁ - y₂‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm_le r
      _ = T.hilbertSchmidtNorm ^ 2 * (∑ r : Fin k, ∑ j : Fin m, (Z j r) ^ 2) * ‖y₁ - y₂‖ ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (T.hilbertSchmidtNorm * Real.sqrt trZ) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
          rw [htr, mul_pow, Real.sq_sqrt htr_nn]
  rw [← Real.sqrt_sq (mul_nonneg hKL_nn (norm_nonneg (y₁ - y₂))), mul_pow]
  exact Real.sqrt_le_sqrt hdiff_sum

private lemma sum_norm_comp_schurRegressionCLM_sq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {k : ℕ} {V : Fin k → H₁} {K : H₁ →L[ℝ] H₁} (hK_pos : K.IsPositive)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, K (V j)⟫_ℝ).PosDef)
    {T : H₁ →L[ℝ] H₂} (hT : T.IsHilbertSchmidt) :
    ∑ r : Fin k, ‖T (schurRegressionCLM K V (EuclideanSpace.single r 1))‖ ^ 2 ≤
      T.hilbertSchmidtNorm ^ 2 *
        ((Matrix.of fun i j : Fin k ↦ ⟪V i, K (V j)⟫_ℝ)⁻¹.trace * ‖K‖) := by
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
  let A_V := HilbertQuasimatrix.analysisCLM V
  let S_V := HilbertQuasimatrix.synthesisCLM V
  have hKV_unit : IsUnit K_V.det := (Matrix.isUnit_iff_isUnit_det _).1 hKV.isUnit
  have hAK : A_V ∘L K ∘L S_V = Matrix.toEuclideanCLM (𝕜 := ℝ) K_V := by
    ext c r; simp [A_V, S_V, K_V, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨ι₁, b₁, -⟩ := exists_hilbertBasis ℝ H₁
  have hT_op_le : ‖T‖ ≤ T.hilbertSchmidtNorm :=
    T.norm_le_hilbertSchmidtNorm b₁ ((T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₁).1 hT)
  have hterm (r : Fin k) : ‖T (schurRegressionCLM K V (EuclideanSpace.single r 1))‖ ^ 2 ≤
      T.hilbertSchmidtNorm ^ 2 * ‖K‖ * K_V⁻¹ r r := by
    let v_r := S_V (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (EuclideanSpace.single r 1))
    have hKv := hK_pos.norm_apply_sq_le v_r
    have hin : ⟪v_r, K v_r⟫_ℝ = K_V⁻¹ r r := by
      dsimp only [v_r]; rw [HilbertQuasimatrix.inner_synthesisCLM_left]
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (EuclideanSpace.single r 1),
        (A_V ∘L K ∘L S_V)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (EuclideanSpace.single r 1))⟫_ℝ = _
      rw [hAK]
      have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) K_V
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K_V⁻¹ (EuclideanSpace.single r 1)) =
          EuclideanSpace.single r 1 := by
        ext i
        simp [Matrix.mulVec, dotProduct, ← Matrix.mul_apply,
          Matrix.mul_nonsing_inv K_V hKV_unit, Matrix.one_apply, eq_comm]
      rw [heq, EuclideanSpace.inner_single_right]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [hin] at hKv
    have hTKv : ‖T (K v_r)‖ ^ 2 ≤ (T.hilbertSchmidtNorm * ‖K v_r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT_op_le (norm_nonneg _))) 2
    calc ‖T (schurRegressionCLM K V (EuclideanSpace.single r 1))‖ ^ 2 = ‖T (K v_r)‖ ^ 2 := by
          rw [schurRegressionCLM_apply]
      _ ≤ (T.hilbertSchmidtNorm * ‖K v_r‖) ^ 2 := hTKv
      _ = T.hilbertSchmidtNorm ^ 2 * ‖K v_r‖ ^ 2 := by ring
      _ ≤ T.hilbertSchmidtNorm ^ 2 * (‖K‖ * K_V⁻¹ r r) :=
          mul_le_mul_of_nonneg_left hKv (sq_nonneg _)
      _ = T.hilbertSchmidtNorm ^ 2 * ‖K‖ * K_V⁻¹ r r := by ring
  calc ∑ r : Fin k, ‖T (schurRegressionCLM K V (EuclideanSpace.single r 1))‖ ^ 2
      ≤ ∑ r : Fin k, T.hilbertSchmidtNorm ^ 2 * ‖K‖ * K_V⁻¹ r r :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = T.hilbertSchmidtNorm ^ 2 * (K_V⁻¹.trace * ‖K‖) := by
        rw [← Finset.mul_sum]; simp only [Matrix.trace, Matrix.diag_apply]; ring

private lemma integral_sq_schurResidual_term {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {m : ℕ} (L : H₁ →L[ℝ] H₂) (u₀ : H₂) (c : Fin m → ℝ) :
    ∫ g : Fin m → H₁, ‖u₀ + ∑ j : Fin m, c j • L (g j)‖ ^ 2 ∂(Measure.pi fun _ : Fin m ↦ μ) =
      ‖u₀‖ ^ 2 + (∑ j : Fin m, c j ^ 2) * ∫ z : H₁, ‖L z‖ ^ 2 ∂μ := by
  let P_gp : Measure (Fin m → H₁) := Measure.pi fun _ ↦ μ
  have hP_eval_map (j : Fin m) : P_gp.map (fun g ↦ g j) = μ :=
    (measurePreserving_eval (fun _ : Fin m ↦ μ) j).map_eq
  have hP_eval_gauss (j : Fin m) : HasGaussianLaw (fun g : Fin m → H₁ ↦ g j) P_gp :=
    { aemeasurable := (measurable_pi_apply j).aemeasurable
      isGaussian_map := by rw [hP_eval_map j]; infer_instance }
  let W_j (j : Fin m) (g : Fin m → H₁) : H₂ := c j • L (g j)
  have hW_m2 (j : Fin m) : MemLp (W_j j) 2 P_gp :=
    (L.comp_memLp' (hP_eval_gauss j).memLp_two).const_smul (c j)
  have hW_mean0 (j : Fin m) : ∫ g, W_j j g ∂P_gp = 0 := by
    let L_j : H₁ →L[ℝ] H₂ := c j • L
    have hmap : ∫ g, W_j j g ∂P_gp = ∫ z, L_j z ∂μ := by
      rw [← hP_eval_map j, integral_map (measurable_pi_apply j).aemeasurable
        L_j.continuous.aestronglyMeasurable]
      rfl
    rw [hmap, L_j.integral_comp_id_comm IsGaussian.integrable_id]
    change L_j (μ[id]) = 0
    rw [hμ_mean, map_zero]
  have hpt (g : Fin m → H₁) : ‖u₀ + ∑ j : Fin m, W_j j g‖ ^ 2 =
      ‖u₀‖ ^ 2 + 2 * ∑ j : Fin m, ⟪u₀, W_j j g⟫_ℝ +
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ⟪W_j j₁ g, W_j j₂ g⟫_ℝ := by
    rw [@norm_add_sq_real H₂ _ _ u₀, inner_sum,
      ← real_inner_self_eq_norm_sq (∑ j : Fin m, W_j j g), sum_inner]
    simp_rw [inner_sum]
  have hint1 (j : Fin m) : Integrable (fun g ↦ ⟪u₀, W_j j g⟫_ℝ) P_gp :=
    ((innerSL ℝ u₀).comp_memLp' (hW_m2 j)).integrable one_le_two
  have hint2 (j₁ j₂ : Fin m) : Integrable (fun g ↦ ⟪W_j j₁ g, W_j j₂ g⟫_ℝ) P_gp :=
    (((hW_m2 j₁).norm.integrable_mul (hW_m2 j₂).norm).mono'
      ((hW_m2 j₁).aestronglyMeasurable.inner (hW_m2 j₂).aestronglyMeasurable)
      (.of_forall fun g ↦ norm_inner_le_norm _ _))
  have hint12 : Integrable (fun g ↦ ‖u₀‖ ^ 2 + 2 * ∑ j : Fin m, ⟪u₀, W_j j g⟫_ℝ) P_gp :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ ↦ hint1 j).const_mul 2)
  have hint3 : Integrable (fun g ↦
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, ⟪W_j j₁ g, W_j j₂ g⟫_ℝ) P_gp :=
    integrable_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint2 j₁ j₂
  have hsum_eq : (fun g : Fin m → H₁ ↦ ‖u₀ + ∑ j : Fin m, c j • L (g j)‖ ^ 2) =
      fun g ↦ ‖u₀‖ ^ 2 + 2 * ∑ j : Fin m, ⟪u₀, W_j j g⟫_ℝ +
        ∑ j₁ : Fin m, ∑ j₂ : Fin m, ⟪W_j j₁ g, W_j j₂ g⟫_ℝ := funext hpt
  change ∫ g, ‖u₀ + ∑ j : Fin m, c j • L (g j)‖ ^ 2 ∂P_gp = _
  rw [hsum_eq, integral_add hint12 hint3,
    integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ ↦ hint1 j).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hint1 j,
    integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint2 j₁ j₂]
  have hcross1 (j : Fin m) : ∫ g, ⟪u₀, W_j j g⟫_ℝ ∂P_gp = 0 := by
    change ∫ g, (innerSL ℝ u₀) (W_j j g) ∂P_gp = 0
    rw [(innerSL ℝ u₀).integral_comp_comm ((hW_m2 j).integrable one_le_two), hW_mean0 j, map_zero]
  have hcross2 (j₁ j₂ : Fin m) :
      ∫ g, ⟪W_j j₁ g, W_j j₂ g⟫_ℝ ∂P_gp =
        if j₁ = j₂ then c j₁ ^ 2 * ∫ z : H₁, ‖L z‖ ^ 2 ∂μ else 0 := by
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      have hnorm (g : Fin m → H₁) : ⟪W_j j₁ g, W_j j₁ g⟫_ℝ = c j₁ ^ 2 * ‖L (g j₁)‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hnorm, integral_const_mul]; congr 1
      rw [← hP_eval_map j₁, integral_map (measurable_pi_apply j₁).aemeasurable
        ((continuous_norm.comp L.continuous).pow 2).aestronglyMeasurable]
    · simp only [hj, ↓reduceIte]
      have hmul_in (g : Fin m → H₁) :
          ⟪W_j j₁ g, W_j j₂ g⟫_ℝ = (c j₁ * c j₂) * ⟪L (g j₁), L (g j₂)⟫_ℝ := by
        simp only [W_j, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      simp_rw [hmul_in, integral_const_mul]
      have hind_j : IndepFun (fun g : Fin m → H₁ ↦ g j₁) (fun g ↦ g j₂) P_gp :=
        (iIndepFun_pi (X := fun _ : Fin m ↦ id) fun _ ↦ aemeasurable_id).indepFun hj
      let Φ : H₁ × H₁ → ℝ := fun q ↦ ⟪L q.1, L q.2⟫_ℝ
      have hΦ_cont : Continuous Φ :=
        (L.continuous.comp continuous_fst).inner (L.continuous.comp continuous_snd)
      have hΦ_int : Integrable Φ (μ.prod μ) := by
        have h1 : Integrable (fun z : H₁ ↦ ‖L z‖) μ :=
          ((L.comp_memLp' IsGaussian.memLp_two_id).norm.integrable one_le_two)
        exact (h1.mul_prod h1).mono' hΦ_cont.aestronglyMeasurable
          (.of_forall fun q ↦ norm_inner_le_norm _ _)
      have hmap_prod : ∫ g, Φ (g j₁, g j₂) ∂P_gp = ∫ q : H₁ × H₁, Φ q ∂(μ.prod μ) := by
        have hmp : P_gp.map (fun g ↦ (g j₁, g j₂)) = μ.prod μ := by
          rw [hind_j.map_prod_eq_prod_map_map (measurable_pi_apply j₁).aemeasurable
            (measurable_pi_apply j₂).aemeasurable, hP_eval_map j₁, hP_eval_map j₂]
        rw [← hmp, integral_map
          ((measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂)).aemeasurable
          hΦ_cont.aestronglyMeasurable]
      have hzero_prod : ∫ q : H₁ × H₁, Φ q ∂(μ.prod μ) = 0 := by
        rw [MeasureTheory.integral_prod _ hΦ_int]
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
        change ∫ y : H₁, ((innerSL ℝ (L x)).comp L) y ∂μ = 0
        rw [((innerSL ℝ (L x)).comp L).integral_comp_id_comm IsGaussian.integrable_id]
        change ((innerSL ℝ (L x)).comp L) (μ[id]) = 0
        rw [hμ_mean, map_zero]
      change (c j₁ * c j₂) * ∫ g, Φ (g j₁, g j₂) ∂P_gp = 0
      rw [hmap_prod, hzero_prod, mul_zero]
  simp only [hcross1, Finset.sum_const_zero, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun j₁ _ ↦ integral_finsetSum _ fun j₂ _ ↦ hint2 j₁ j₂]
  simp only [hcross2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]

private lemma fixed_omega1_tail {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) {V : Fin k → H₁} (hV_orth : Orthonormal ℝ V)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef)
    {F : H₁ →L[ℝ] H₂} (hF : F.IsHilbertSchmidt) {t s : ℝ} (ht : 1 ≤ t) (hs : 2 ≤ s)
    (Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ) (hpd : (Ω₁ * Ω₁ᵀ).PosDef)
    (htr_le : Real.sqrt ((Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹ *
      (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤
      t * Real.sqrt (3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace /
        ((p : ℝ) + 1))) :
    let K := covarianceOperator μ
    let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
    let T := F ∘L HilbertQuasimatrix.complRangeProj V
    let ν₂ := (Measure.pi fun _ : Fin (k + p) ↦ μ).map (schurResidualPiCLM K V (k + p))
    let Z_pd := Ω₁ᵀ * (Ω₁ * Ω₁ᵀ)⁻¹ * (CFC.sqrt K_V)⁻¹
    let S_fn (y : PiLp 2 (fun _ : Fin (k + p) ↦ H₁)) : ℝ :=
      Real.sqrt (∑ r : Fin k, ‖T (schurRegressionCLM K V (EuclideanSpace.single r 1) +
        ∑ j : Fin (k + p), Z_pd j r • y j)‖ ^ 2)
    ν₂.real {y | Real.sqrt (3 * t ^ 2 * s ^ 2 * (K_V⁻¹.trace * ‖K‖)) * T.hilbertSchmidtNorm <
      S_fn y} ≤ Real.exp (-s ^ 2) := by
  intro K K_V T ν₂ Z_pd S_fn
  let M_V := schurRegressionCLM K V
  let L₂ := schurResidualCLM K V
  let X₂_clm := schurResidualPiCLM K V (k + p)
  let P_gp : Measure (Fin (k + p) → H₁) := Measure.pi fun _ ↦ μ
  let E₂ := PiLp 2 (fun _ : Fin (k + p) ↦ H₁)
  have hE₂_sc : SecondCountableTopology E₂ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k + p) ↦ H₁)).toHomeomorph.secondCountableTopology
  have hT_hs : T.IsHilbertSchmidt := hF.comp_right _
  have hK_eq_c : K = centeredCovarianceOperator μ := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_inner IsGaussian.memLp_two_id,
      inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hμ_mean]
    simp [real_inner_comm]
  have hK_posOp : K.IsPositive := hK_eq_c ▸ isPositive_centeredCovarianceOperator (μ := μ)
  obtain ⟨hν₂_gauss, hν₂_mean, hC₂_norm⟩ :=
    opNorm_centeredCovarianceOperator_map_schurResidualPiCLM_le (m := k + p) μ hμ_mean hKV
  let α : ℝ := K_V⁻¹.trace * ‖K‖
  have hα_pos : 0 < α := by
    have := one_le_norm_mul_trace_inv_gramMatrix hk hV_orth rfl hKV
    dsimp only [α]; linarith
  obtain ⟨ι₁, b₁, -⟩ := exists_hilbertBasis ℝ H₁
  have hT_op_le : ‖T‖ ≤ T.hilbertSchmidtNorm :=
    T.norm_le_hilbertSchmidtNorm b₁
      ((T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₁).1 hT_hs)
  by_cases hT0 : T.hilbertSchmidtNorm = 0
  · have hT_zero : T = 0 := by
      rw [← norm_eq_zero]; exact le_antisymm (hT_op_le.trans_eq hT0) (norm_nonneg _)
    have hS0 (y : E₂) : S_fn y = 0 := by simp [S_fn, hT_zero]
    simp [hS0, hT0, (Real.exp_pos _).le]
  have hT_pos : 0 < T.hilbertSchmidtNorm :=
    lt_of_le_of_ne T.hilbertSchmidtNorm_nonneg (Ne.symm hT0)
  have hZ_tr : ∑ r : Fin k, ∑ j : Fin (k + p), (Z_pd j r) ^ 2 =
      (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace := frobenius_sq_pseudoinverse_weighted hKV hpd
  have htr_nn : 0 ≤ (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace := by
    rw [← hZ_tr]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hKV_tr_nn : 0 ≤ 3 * K_V⁻¹.trace / ((p : ℝ) + 1) :=
    div_nonneg (mul_nonneg (by norm_num) hKV.inv.trace_pos.le) (by positivity)
  have htr_sq_le : (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t ^ 2 * (3 * K_V⁻¹.trace / ((p : ℝ) + 1)) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_le 2
    rwa [Real.sq_sqrt htr_nn, mul_pow, Real.sq_sqrt hKV_tr_nn] at hsq
  let K_Lip : ℝ := T.hilbertSchmidtNorm * Real.sqrt (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace
  have hKL_nn : 0 ≤ K_Lip := mul_nonneg T.hilbertSchmidtNorm_nonneg (Real.sqrt_nonneg _)
  have hLip : LipschitzWith K_Lip.toNNReal S_fn :=
    lipschitzWith_schurResidualNorm T hT_hs (fun r ↦ M_V (EuclideanSpace.single r 1)) Z_pd hZ_tr
  have hMV_bound : ∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1))‖ ^ 2 ≤
      T.hilbertSchmidtNorm ^ 2 * α :=
    sum_norm_comp_schurRegressionCLM_sq_le hK_posOp hKV hT_hs
  have hS_sq_int : ∫ y, S_fn y ^ 2 ∂ν₂ ≤
      T.hilbertSchmidtNorm ^ 2 * α * (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) := by
    have hmS : AEStronglyMeasurable (fun y : E₂ ↦ S_fn y ^ 2) ν₂ :=
      (hLip.continuous.pow 2).aestronglyMeasurable
    rw [integral_map X₂_clm.continuous.aemeasurable hmS]
    have hsq_sum (g : Fin (k + p) → H₁) : S_fn (X₂_clm g) ^ 2 =
        ∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1)) +
          ∑ j : Fin (k + p), Z_pd j r • (T ∘L L₂) (g j)‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      simp only [X₂_clm, schurResidualPiCLM_apply, map_add, map_sum, map_smul,
        ContinuousLinearMap.comp_apply, L₂, M_V]
    simp_rw [hsq_sum]
    have hP_gauss : HasGaussianLaw (id : (Fin (k + p) → H₁) → Fin (k + p) → H₁) P_gp :=
      (iIndepFun_pi (X := fun _ : Fin (k + p) ↦ id) fun _ ↦ aemeasurable_id).hasGaussianLaw
        fun j ↦ { aemeasurable := (measurable_pi_apply j).aemeasurable
                  isGaussian_map := by
                    change IsGaussian ((Measure.pi fun _ : Fin (k + p) ↦ μ).map (Function.eval j))
                    rw [(measurePreserving_eval (fun _ : Fin (k + p) ↦ μ) j).map_eq]
                    infer_instance }
    have hint_r (r : Fin k) : Integrable (fun g ↦ ‖T (M_V (EuclideanSpace.single r 1)) +
        ∑ j : Fin (k + p), Z_pd j r • (T ∘L L₂) (g j)‖ ^ 2) P_gp := by
      let G_r : (Fin (k + p) → H₁) →L[ℝ] H₂ :=
        ∑ j : Fin (k + p), Z_pd j r • (T ∘L L₂ ∘L ContinuousLinearMap.proj j)
      have hG_m2 : MemLp (fun g ↦ T (M_V (EuclideanSpace.single r 1)) + G_r g) 2 P_gp :=
        (memLp_const _).add (G_r.comp_memLp' hP_gauss.memLp_two)
      have heq_r (g : Fin (k + p) → H₁) : T (M_V (EuclideanSpace.single r 1)) +
          ∑ j : Fin (k + p), Z_pd j r • (T ∘L L₂) (g j) =
          T (M_V (EuclideanSpace.single r 1)) + G_r g := by simp [G_r]
      simp_rw [heq_r]
      exact (memLp_two_iff_integrable_sq_norm hG_m2.aestronglyMeasurable).1 hG_m2
    rw [integral_finsetSum _ fun r _ ↦ hint_r r]
    have hsum_terms : ∑ r : Fin k, ∫ g : Fin (k + p) → H₁,
          ‖T (M_V (EuclideanSpace.single r 1)) +
            ∑ j : Fin (k + p), Z_pd j r • (T ∘L L₂) (g j)‖ ^ 2 ∂P_gp =
        (∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1))‖ ^ 2) +
          (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace * ∫ z : H₁, ‖(T ∘L L₂) z‖ ^ 2 ∂μ := by
      rw [Finset.sum_congr rfl fun r _ ↦
        integral_sq_schurResidual_term μ hμ_mean (T ∘L L₂)
          (T (M_V (EuclideanSpace.single r 1))) (fun j ↦ Z_pd j r),
        Finset.sum_add_distrib, ← Finset.sum_mul, hZ_tr]
    rw [hsum_terms]
    have hL2_int : ∫ z : H₁, ‖(T ∘L L₂) z‖ ^ 2 ∂μ ≤ ‖K‖ * T.hilbertSchmidtNorm ^ 2 :=
      integral_sq_norm_comp_schurResidualCLM_le μ hμ_mean hKV hT_hs
    have hL2_bound : (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace * ∫ z : H₁, ‖(T ∘L L₂) z‖ ^ 2 ∂μ ≤
        T.hilbertSchmidtNorm ^ 2 * α * (3 * t ^ 2 / ((p : ℝ) + 1)) := by
      calc (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace * ∫ z : H₁, ‖(T ∘L L₂) z‖ ^ 2 ∂μ
          ≤ (t ^ 2 * (3 * K_V⁻¹.trace / ((p : ℝ) + 1))) * (‖K‖ * T.hilbertSchmidtNorm ^ 2) :=
            mul_le_mul htr_sq_le hL2_int (integral_nonneg fun _ ↦ sq_nonneg _)
              (mul_nonneg (sq_nonneg _) hKV_tr_nn)
        _ = T.hilbertSchmidtNorm ^ 2 * α * (3 * t ^ 2 / ((p : ℝ) + 1)) := by
            dsimp only [α]; ring
    linarith [hMV_bound, hL2_bound]
  have hS_memLp : MemLp S_fn 2 ν₂ := by
    have hm0 : MemLp (fun y : E₂ ↦ S_fn 0 + K_Lip * ‖y‖) 2 ν₂ :=
      (memLp_const _).add ((IsGaussian.memLp_two_id (μ := ν₂)).norm.const_mul K_Lip)
    refine hm0.mono hLip.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hdist : |S_fn y - S_fn 0| ≤ K_Lip * ‖y‖ := by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hKL_nn] using hLip.dist_le_mul y 0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    linarith [(abs_le.1 hdist).2]
  have hS_int1 : Integrable S_fn ν₂ := hS_memLp.integrable one_le_two
  have hS_int2 : Integrable (fun y : E₂ ↦ S_fn y ^ 2) ν₂ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hS_memLp.aestronglyMeasurable).1 hS_memLp
  have hS_mean_sq : (∫ y, S_fn y ∂ν₂) ^ 2 ≤ ∫ y, S_fn y ^ 2 ∂ν₂ := by
    set mS := ∫ y, S_fn y ∂ν₂
    have hvar : 0 ≤ ∫ y, (S_fn y - mS) ^ 2 ∂ν₂ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp (y : E₂) : (S_fn y - mS) ^ 2 = S_fn y ^ 2 - 2 * mS * S_fn y + mS ^ 2 := by ring
    rw [show (fun y : E₂ ↦ (S_fn y - mS) ^ 2) = _ from funext hexp,
      integral_add _ (integrable_const _), integral_sub hS_int2 (hS_int1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
    · linarith
    · exact hS_int2.sub (hS_int1.const_mul _)
  have hS_mean_le : ∫ y, S_fn y ∂ν₂ ≤
      T.hilbertSchmidtNorm * Real.sqrt α * Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) := by
    have hsq : (∫ y, S_fn y ∂ν₂) ^ 2 ≤
        (T.hilbertSchmidtNorm * Real.sqrt α * Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1))) ^ 2 := by
      calc (∫ y, S_fn y ∂ν₂) ^ 2 ≤ ∫ y, S_fn y ^ 2 ∂ν₂ := hS_mean_sq
        _ ≤ T.hilbertSchmidtNorm ^ 2 * α * (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) := hS_sq_int
        _ = (T.hilbertSchmidtNorm * Real.sqrt α *
              Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le, Real.sq_sqrt (by positivity)]
    have hS_nn : 0 ≤ ∫ y, S_fn y ∂ν₂ := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    exact (Real.sqrt_sq hS_nn).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  let ε₀ : ℝ := T.hilbertSchmidtNorm * Real.sqrt α * (Real.sqrt (6 / ((p : ℝ) + 1)) * t * s)
  have hε₀_nn : 0 ≤ ε₀ := by positivity
  have hε₀_le : ∫ y, S_fn y ∂ν₂ + ε₀ ≤
      Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm := by
    have halg : Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) +
        Real.sqrt (6 / ((p : ℝ) + 1)) * t * s ≤ Real.sqrt (3 * t ^ 2 * s ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt (boulleTownsend_alg_const hp ht hs))
    have hmul := mul_le_mul_of_nonneg_left halg (mul_nonneg hT_pos.le (Real.sqrt_nonneg α))
    calc ∫ y, S_fn y ∂ν₂ + ε₀
        ≤ T.hilbertSchmidtNorm * Real.sqrt α * Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) +
            T.hilbertSchmidtNorm * Real.sqrt α * (Real.sqrt (6 / ((p : ℝ) + 1)) * t * s) := by
          gcongr
      _ = T.hilbertSchmidtNorm * Real.sqrt α *
            (Real.sqrt (1 + 3 * t ^ 2 / ((p : ℝ) + 1)) +
              Real.sqrt (6 / ((p : ℝ) + 1)) * t * s) := by ring
      _ ≤ T.hilbertSchmidtNorm * Real.sqrt α * Real.sqrt (3 * t ^ 2 * s ^ 2) := hmul
      _ = Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]; ring_nf
  have hS0_lt : S_fn 0 < Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm := by
    have h0_sq : S_fn 0 ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 * α := by
      simpa only [S_fn, PiLp.zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hMV_bound
    have h1_lt : T.hilbertSchmidtNorm ^ 2 * α <
        (Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
      have hs2 : 4 ≤ s ^ 2 := by nlinarith only [hs]
      have hts1 : 1 < 3 * t ^ 2 * s ^ 2 := by nlinarith only [ht2, hs2]
      rw [mul_comm (T.hilbertSchmidtNorm ^ 2) α]
      exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hα_pos hts1) (sq_pos_of_pos hT_pos)
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_lt
      ((Real.sqrt_lt_sqrt (sq_nonneg _) (h0_sq.trans_lt h1_lt)).trans_eq
        (Real.sqrt_sq (by positivity)))
  by_cases hC0 : ‖centeredCovarianceOperator ν₂‖ = 0
  · have hν₂_dirac : ν₂ = Measure.dirac 0 :=
      IsGaussian.ext_centeredCovarianceOperator (by rw [integral_dirac]; exact hν₂_mean)
        (by simp only [norm_eq_zero.1 hC0, centeredCovarianceOperator_dirac])
    have hsub_empty : {y : E₂ | Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm < S_fn y} ⊆
        ({0}ᶜ : Set E₂) := fun y hy h0 ↦ absurd (h0 ▸ hy) hS0_lt.not_gt
    have h0_meas : ν₂.real ({0}ᶜ : Set E₂) = 0 := by
      rw [hν₂_dirac, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
      simp
    exact ((measureReal_mono hsub_empty).trans_eq h0_meas).trans (Real.exp_pos _).le
  · by_cases hKL0 : K_Lip = 0
    · have hZ0 : Z_pd = 0 := by
        have htr0 : (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace = 0 := by
          rcases mul_eq_zero.1 hKL0 with h | h
          · exact absurd h hT_pos.ne'
          · rwa [Real.sqrt_eq_zero htr_nn] at h
        rw [htr0] at hZ_tr
        have hsq0 (r : Fin k) (j : Fin (k + p)) : Z_pd j r = 0 := by
          have hr := Finset.sum_eq_zero_iff_of_nonneg
            (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.1 hZ_tr r (Finset.mem_univ r)
          have hj := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.1 hr j
            (Finset.mem_univ j)
          exact sq_eq_zero_iff.1 hj
        ext j r; exact hsq0 r j
      have hconst (y : E₂) : S_fn y = S_fn 0 := by
        simp only [S_fn, hZ0, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      have hempty :
          {y : E₂ | Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm < S_fn y} = ∅ := by
        ext y; simp [hconst y, hS0_lt.le]
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    · have _hC_pos : 0 < ‖centeredCovarianceOperator ν₂‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hC0)
      have _hKL_pos : 0 < K_Lip := lt_of_le_of_ne hKL_nn (Ne.symm hKL0)
      have hsub : {y : E₂ | Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm < S_fn y} ⊆
          {y : E₂ | ε₀ ≤ S_fn y - ∫ z, S_fn z ∂ν₂} := fun y hy ↦ by
        change _ < _ at hy; change _ ≤ _; linarith
      refine (measureReal_mono hsub).trans
        ((measureReal_sub_integral_ge_le_of_lipschitzWith_isGaussian ν₂ hLip hε₀_nn).trans ?_)
      refine Real.exp_le_exp.2 ?_
      rw [Real.coe_toNNReal _ hKL_nn]
      have hden_pos : 0 < 2 * K_Lip ^ 2 * ‖centeredCovarianceOperator ν₂‖ := by positivity
      have hden_le : 2 * K_Lip ^ 2 * ‖centeredCovarianceOperator ν₂‖ ≤
          T.hilbertSchmidtNorm ^ 2 * α * (6 / ((p : ℝ) + 1)) * t ^ 2 := by
        calc 2 * K_Lip ^ 2 * ‖centeredCovarianceOperator ν₂‖
            = 2 * (T.hilbertSchmidtNorm ^ 2 * (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace) *
                ‖centeredCovarianceOperator ν₂‖ := by
              dsimp only [K_Lip]; rw [mul_pow, Real.sq_sqrt htr_nn]
          _ ≤ 2 * (T.hilbertSchmidtNorm ^ 2 * (t ^ 2 * (3 * K_V⁻¹.trace / ((p : ℝ) + 1)))) *
                ‖K‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htr_sq_le (sq_nonneg _)) (by norm_num))
                hC₂_norm (norm_nonneg _) (by positivity)
          _ = T.hilbertSchmidtNorm ^ 2 * α * (6 / ((p : ℝ) + 1)) * t ^ 2 := by
              dsimp only [α]; ring
      have hnum : ε₀ ^ 2 =
          (T.hilbertSchmidtNorm ^ 2 * α * (6 / ((p : ℝ) + 1)) * t ^ 2) * s ^ 2 := by
        dsimp only [ε₀]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hα_pos.le,
          Real.sq_sqrt (div_nonneg (by norm_num) (by positivity))]
        ring
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos, hnum]
      exact (mul_le_mul_of_nonneg_left hden_le (sq_nonneg s)).trans_eq (mul_comm _ _)

/-! ### 3. Main Boullé–Townsend Continuous Randomized Range Finder Tail Bounds -/

/-- **Continuous Randomized Range Finder Frobenius tail bound (orthonormal subspace form).**
For a centered Gaussian measure `μ` on a separable complete real Hilbert space `H₁` with covariance
`K := covarianceOperator μ`, `1 ≤ k`, `4 ≤ p`, orthonormal `V : Fin k → H₁` with `K_V` positive
definite, Hilbert–Schmidt `F : H₁ →L[ℝ] H₂`, and `t ≥ 1`, `s ≥ 2`, drawing `k + p` i.i.d. samples
`g ~ Measure.pi fun _ ↦ μ` yields
`‖complRangeProj (F ∘ g) ∘L F‖_HS ≤ √(1 + 3 t² s² tr(K_V⁻¹) ‖K‖) ‖F ∘L complRangeProj V‖_HS`
with probability at least `1 - t ^ (-p) - exp (-s ^ 2)`. -/
theorem measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le_of_orthonormal
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {V : Fin k → H₁} (hV_orth : Orthonormal ℝ V)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef)
    {F : H₁ →L[ℝ] H₂} (hF : F.IsHilbertSchmidt)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 2 ≤ s) :
    (Measure.pi fun _ : Fin (k + p) ↦ μ).real
        {g : Fin (k + p) → H₁ |
          Real.sqrt (1 + 3 * t ^ 2 * s ^ 2 *
            (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
              ‖covarianceOperator μ‖) *
            (F ∘L HilbertQuasimatrix.complRangeProj V).hilbertSchmidtNorm <
          (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  let K := covarianceOperator μ
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, K (V j)⟫_ℝ
  let T := F ∘L HilbertQuasimatrix.complRangeProj V
  let M_V := schurRegressionCLM K V
  let L₂ := schurResidualCLM K V
  let P_gp : Measure (Fin (k + p) → H₁) := Measure.pi fun _ ↦ μ
  let Ω₁_fn : (Fin (k + p) → H₁) → Matrix (Fin k) (Fin (k + p)) ℝ := whitenedSketchMap K V
  let E₂ := PiLp 2 (fun _ : Fin (k + p) ↦ H₁)
  let X₂_clm : (Fin (k + p) → H₁) →L[ℝ] E₂ := schurResidualPiCLM K V (k + p)
  let ν₂ := P_gp.map X₂_clm
  have hΩ₁_meas : Measurable Ω₁_fn := measurable_whitenedSketchMap K V
  have hΩ₁_law : P_gp.map Ω₁_fn = TauCeti.Probability.stdGaussianMatrix k (k + p) :=
    map_whitenedSketchMap_eq_stdGaussianMatrix μ hμ_mean hKV
  have h_indep : IndepFun Ω₁_fn X₂_clm P_gp :=
    indepFun_whitenedSketchMap_schurResidualPiCLM μ hμ_mean hKV
  have hWish := Matrix.measureReal_weighted_wishart_trace_inv_gt_le hk hp hKV ht
  let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := {Ω₁ |
    (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt (K_V⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤
      t * Real.sqrt (3 * K_V⁻¹.trace / ((p : ℝ) + 1))}
  let Z_pd (Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ) : Matrix (Fin (k + p)) (Fin k) ℝ :=
    Ω₁ᵀ * (Ω₁ * Ω₁ᵀ)⁻¹ * (CFC.sqrt K_V)⁻¹
  let S_fn (Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ) (y : E₂) : ℝ :=
    Real.sqrt (∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1) +
      ∑ j : Fin (k + p), Z_pd Ω₁ j r • y j)‖ ^ 2)
  have htr_meas : Measurable (fun Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ ↦ Ω₁ᵀ) :=
    measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ Matrix.measurable_apply
  have hZ_pd_meas : Measurable Z_pd :=
    TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp (htr_meas.prodMk
      (TauCeti.measurable_matrix_inv.comp
        (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk htr_meas))))).prodMk
      measurable_const)
  have hS_meas : Measurable (Function.uncurry S_fn) := by
    refine Measurable.sqrt (Finset.measurable_sum _ fun r _ ↦ ?_)
    have hlin : Measurable (fun q : Matrix (Fin k) (Fin (k + p)) ℝ × E₂ ↦
        M_V (EuclideanSpace.single r 1) + ∑ j : Fin (k + p), Z_pd q.1 j r • q.2 j) :=
      measurable_const.add (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply r).comp ((measurable_pi_apply j).comp hZ_pd_meas)).comp measurable_fst
          |>.smul ((PiLp.continuous_apply 2 (fun _ ↦ H₁) j).measurable.comp measurable_snd))
    exact ((continuous_norm.comp T.continuous).measurable.comp hlin).pow_const 2
  let α : ℝ := K_V⁻¹.trace * ‖K‖
  have hα_pos : 0 < α := by
    have := one_le_norm_mul_trace_inv_gramMatrix hk hV_orth rfl hKV
    dsimp only [α]; linarith
  let Bad : Set (Fin (k + p) → H₁) := {g : Fin (k + p) → H₁ |
    Real.sqrt (1 + 3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm <
      (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm}
  let S_bad : Set (Matrix (Fin k) (Fin (k + p)) ℝ × E₂) :=
    {q | q.1 ∈ E ∧ Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm < S_fn q.1 q.2}
  have hBad_sub : Bad ⊆ (Ω₁_fn ⁻¹' Eᶜ) ∪ ((fun g ↦ (Ω₁_fn g, X₂_clm g)) ⁻¹' S_bad) := by
    intro g hg
    change Real.sqrt (1 + 3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm <
      (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm at hg
    by_cases hE : Ω₁_fn g ∈ E
    · right; refine ⟨hE, ?_⟩
      have hsq_g := hilbertSchmidtNorm_complRangeProj_comp_sq_le hV_orth K hKV hF g hE.1
      have hpinv_g := (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hE.1).2.1
      have hS_eq : ∑ r : Fin k, ‖T (M_V (EuclideanSpace.single r 1) +
          ∑ j : Fin (k + p), ((Ω₁_fn g).pinv * (CFC.sqrt K_V)⁻¹) j r • L₂ (g j))‖ ^ 2 =
          S_fn (Ω₁_fn g) (X₂_clm g) ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun r _ ↦
          congrArg (fun v : H₁ ↦ ‖T v‖ ^ 2) <|
            congrArg (M_V (EuclideanSpace.single r 1) + ·) <|
              Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Z_pd, hpinv_g, X₂_clm, L₂]
        rfl
      have hbad_sq : (1 + 3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm ^ 2 <
          (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm ^ 2 := by
        have hlt := pow_lt_pow_left₀ hg
          (mul_nonneg (Real.sqrt_nonneg _) T.hilbertSchmidtNorm_nonneg) two_ne_zero
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at hlt
      have hS_lt : 3 * t ^ 2 * s ^ 2 * α * T.hilbertSchmidtNorm ^ 2 <
          S_fn (Ω₁_fn g) (X₂_clm g) ^ 2 := by
        dsimp only [T, M_V, L₂, K_V, K, Ω₁_fn] at *; linarith [hsq_g, hS_eq]
      have hlt2 : (Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm) ^ 2 <
          S_fn (Ω₁_fn g) (X₂_clm g) ^ 2 := by rwa [mul_pow, Real.sq_sqrt (by positivity)]
      exact (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
        T.hilbertSchmidtNorm_nonneg)).symm.trans_lt
        ((Real.sqrt_lt_sqrt (sq_nonneg _) hlt2).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
    · left; exact hE
  have hS_bad_meas : MeasurableSet S_bad :=
    (hWish.1.preimage measurable_fst).inter (measurableSet_lt measurable_const hS_meas)
  have h_prod_meas : P_gp.map (fun g ↦ (Ω₁_fn g, X₂_clm g)) = (P_gp.map Ω₁_fn).prod ν₂ :=
    h_indep.map_prod_eq_prod_map_map hΩ₁_meas.aemeasurable X₂_clm.continuous.measurable.aemeasurable
  have hΩ₁_bad : P_gp.real (Ω₁_fn ⁻¹' Eᶜ) ≤ t ^ (-(p : ℝ)) := by
    rw [Measure.real, ← Measure.map_apply hΩ₁_meas hWish.1.compl, hΩ₁_law]
    exact hWish.2
  have hS_bad_le : P_gp.real ((fun g ↦ (Ω₁_fn g, X₂_clm g)) ⁻¹' S_bad) ≤ Real.exp (-s ^ 2) := by
    have hmeas_pair : Measurable (fun g : Fin (k + p) → H₁ ↦ (Ω₁_fn g, X₂_clm g)) :=
      hΩ₁_meas.prodMk X₂_clm.continuous.measurable
    rw [Measure.real, ← Measure.map_apply hmeas_pair hS_bad_meas, h_prod_meas,
      Measure.prod_apply hS_bad_meas]
    have hle_lint : ∫⁻ Ω₁, ν₂ (Prod.mk Ω₁ ⁻¹' S_bad) ∂(P_gp.map Ω₁_fn) ≤
        ENNReal.ofReal (Real.exp (-s ^ 2)) := by
      calc ∫⁻ Ω₁, ν₂ (Prod.mk Ω₁ ⁻¹' S_bad) ∂(P_gp.map Ω₁_fn)
          ≤ ∫⁻ _Ω₁, ENNReal.ofReal (Real.exp (-s ^ 2)) ∂(P_gp.map Ω₁_fn) := by
            refine lintegral_mono fun Ω₁ ↦ ?_
            by_cases hΩ₁ : Ω₁ ∈ E
            · have hslice : Prod.mk Ω₁ ⁻¹' S_bad =
                  {y : E₂ | Real.sqrt (3 * t ^ 2 * s ^ 2 * α) * T.hilbertSchmidtNorm <
                    S_fn Ω₁ y} := by ext y; simp [S_bad, hΩ₁]
              rw [hslice, ← ENNReal.ofReal_toReal (measure_ne_top ν₂ _)]
              exact ENNReal.ofReal_le_ofReal
                (fixed_omega1_tail μ hμ_mean hk hp hV_orth hKV hF ht hs Ω₁ hΩ₁.1 hΩ₁.2)
            · have hslice : Prod.mk Ω₁ ⁻¹' S_bad = ∅ := by ext y; simp [S_bad, hΩ₁]
              simp [hslice]
        _ = ENNReal.ofReal (Real.exp (-s ^ 2)) := by simp [hΩ₁_law]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hle_lint
  have hBad_eq : Bad = {g : Fin (k + p) → H₁ |
      Real.sqrt (1 + 3 * t ^ 2 * s ^ 2 * K_V⁻¹.trace * ‖K‖) * T.hilbertSchmidtNorm <
        (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm} := by
    ext g; simp only [Bad, α, mul_assoc]
  rw [← hBad_eq]
  exact (measureReal_mono hBad_sub).trans
    ((measureReal_union_le _ _).trans (add_le_add hΩ₁_bad hS_bad_le))

/-- **Boullé–Townsend Continuous Randomized Range Finder Frobenius tail bound.** Under the
hypotheses of `measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le_of_orthonormal`,
`‖complRangeProj (F ∘ g) ∘L F‖_HS` is bounded by
`√(1 + t² s² · 3 tr(K_V⁻¹) tr(K) (k + p) / (p + 1)) * ‖F ∘L complRangeProj V‖_HS`
with probability at least `1 - t ^ (-p) - exp (-s ^ 2)`. -/
theorem measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {V : Fin k → H₁} (hV_orth : Orthonormal ℝ V)
    (hKV : (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef)
    {F : H₁ →L[ℝ] H₂} (hF : F.IsHilbertSchmidt)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 2 ≤ s) :
    (Measure.pi fun _ : Fin (k + p) ↦ μ).real
        {g : Fin (k + p) → H₁ |
          Real.sqrt (1 + t ^ 2 * s ^ 2 *
            (3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
              (covarianceOperator μ).operatorTrace * (((k : ℝ) + p) / ((p : ℝ) + 1)))) *
            (F ∘L HilbertQuasimatrix.complRangeProj V).hilbertSchmidtNorm <
          (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  refine (measureReal_mono fun g hg ↦ ?_).trans
    (measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le_of_orthonormal
      μ hμ_mean hk hp hV_orth hKV hF ht hs)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) hg
  have htr_pos := (opNorm_covarianceOperator_pos_of_posDef_gramMatrix hk μ hV_orth hKV).2
  have hnorm_le := opNorm_covarianceOperator_le_operatorTrace μ
  have htr_op_nn : 0 ≤ (covarianceOperator μ).operatorTrace := (norm_nonneg _).trans hnorm_le
  have hkp : (1 : ℝ) ≤ ((k : ℝ) + p) / ((p : ℝ) + 1) := by
    rw [one_le_div (by positivity)]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hprod : 3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
      ‖covarianceOperator μ‖ ≤
      3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
        (covarianceOperator μ).operatorTrace * (((k : ℝ) + p) / ((p : ℝ) + 1)) := by
    calc 3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
          ‖covarianceOperator μ‖
        ≤ 3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
            (covarianceOperator μ).operatorTrace := by gcongr
      _ ≤ 3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
            (covarianceOperator μ).operatorTrace * (((k : ℝ) + p) / ((p : ℝ) + 1)) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) htr_pos.le) htr_op_nn) hkp
  have hts : 0 ≤ t ^ 2 * s ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hprod hts]

private lemma exists_embedding_decreasingRearrangement {ι : Type*} (r : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hnull : Tendsto r cofinite (𝓝 0)) {k : ℕ}
    (hk : (k : Cardinal) ≤ Cardinal.mk ι) :
    ∃ f : Fin k ↪ ι, ∀ j : Fin k, r (f j) = TauCeti.decreasingRearrangement r j.1 := by
  classical
  have hbdd := hnull.bddAbove_range_of_cofinite
  have hmain : ∀ m ≤ k, ∃ f : Fin m ↪ ι,
      (∀ j : Fin m, r (f j) = TauCeti.decreasingRearrangement r j.1) ∧
      ∀ i ∉ Finset.univ.image f, r i ≤ TauCeti.decreasingRearrangement r m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a⟩, fun a ↦ Fin.elim0 a, fun i _ ↦ ?_⟩
      exact TauCeti.le_decreasingRearrangement hbdd (s := {i}) rfl (by simp)
    | succ m ih =>
      intro hm
      obtain ⟨f, hf_eq, hf_le⟩ := ih (Nat.le_of_succ_le hm)
      let s : Finset ι := Finset.univ.image f
      have hs_card : s.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hne_compl : ∃ i₀, i₀ ∉ s := by
        by_contra! hall
        by_cases hfin : Finite ι
        · have := Fintype.ofFinite ι
          have hcard : Fintype.card ι ≤ m := by
            rw [← hs_card, ← Finset.card_univ]
            exact Finset.card_le_card fun i _ ↦ hall i
          have hk_le : k ≤ Fintype.card ι := by simpa using hk
          omega
        · have := not_finite_iff_infinite.1 hfin
          obtain ⟨i₀, hi₀⟩ := (Set.Finite.infinite_compl s.finite_toSet).nonempty
          exact hi₀ (hall i₀)
      obtain ⟨i₀, hi₀⟩ := hne_compl
      have hmax : ∃ i₁ ∉ s, ∀ i ∉ s, r i ≤ r i₁ := by
        by_cases hpos : ∃ i₂ ∉ s, 0 < r i₂
        · obtain ⟨i₂, hi₂s, hi₂pos⟩ := hpos
          have hfin : {j | r i₂ ≤ r j}.Finite := by
            simpa only [Filter.eventually_cofinite, not_lt] using hnull.eventually_lt_const hi₂pos
          let u : Finset ι := hfin.toFinset \ s
          have hu : u.Nonempty :=
            ⟨i₂, Finset.mem_sdiff.2 ⟨hfin.mem_toFinset.2 (show r i₂ ≤ r i₂ from le_rfl), hi₂s⟩⟩
          obtain ⟨i₁, hi₁u, hi₁_max⟩ := Finset.exists_max_image u r hu
          refine ⟨i₁, (Finset.mem_sdiff.1 hi₁u).2, fun i his ↦ ?_⟩
          by_cases hi : r i₂ ≤ r i
          · exact hi₁_max i (Finset.mem_sdiff.2 ⟨hfin.mem_toFinset.2 hi, his⟩)
          · exact (not_le.1 hi).le.trans
              (hi₁_max i₂ (Finset.mem_sdiff.2
                ⟨hfin.mem_toFinset.2 (show r i₂ ≤ r i₂ from le_rfl), hi₂s⟩))
        · push Not at hpos
          refine ⟨i₀, hi₀, fun i his ↦ ?_⟩
          have := le_antisymm (hpos i his) (hr0 i)
          rw [this]; exact hr0 i₀
      obtain ⟨i₁, hi₁s, hi₁_max⟩ := hmax
      have hr₁ : r i₁ = TauCeti.decreasingRearrangement r m :=
        le_antisymm (hf_le i₁ hi₁s)
          (TauCeti.decreasingRearrangement_le_of_card_le (hr0 i₁) (by omega : s.card ≤ m) hi₁_max)
      let f' : Fin (m + 1) ↪ ι :=
        ⟨Fin.snoc f i₁, fun a b hab ↦ by
          induction a using Fin.lastCases with
          | last =>
            induction b using Fin.lastCases with
            | last => rfl
            | cast j =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd (hab.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hi₁s
          | cast i =>
            induction b using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd (hab ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi₁s
            | cast j =>
              simp only [Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (f.injective hab)⟩
      refine ⟨f', fun j ↦ ?_, fun i hi ↦ ?_⟩
      · induction j using Fin.lastCases with
        | last =>
          change r (Fin.snoc (α := fun _ ↦ ι) f i₁ (Fin.last m)) =
            TauCeti.decreasingRearrangement r m
          rw [Fin.snoc_last, hr₁]
        | cast j₀ =>
          change r (Fin.snoc (α := fun _ ↦ ι) f i₁ j₀.castSucc) =
            TauCeti.decreasingRearrangement r j₀.1
          rw [Fin.snoc_castSucc, hf_eq j₀]
      · have his : i ∉ s := fun h ↦ hi <| by
          obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.1 h
          exact Finset.mem_image.2 ⟨j₀.castSucc, Finset.mem_univ _, by
            change Fin.snoc (α := fun _ ↦ ι) f i₁ j₀.castSucc = i
            rw [Fin.snoc_castSucc, hj₀]⟩
        have hne1 : i ≠ i₁ := fun h ↦ hi <|
          Finset.mem_image.2 ⟨Fin.last m, Finset.mem_univ _, by
            change Fin.snoc (α := fun _ ↦ ι) f i₁ (Fin.last m) = i
            rw [Fin.snoc_last, h]⟩
        let t : Finset ι := insert i (insert i₁ s)
        have ht_card : t.card = m + 2 := by
          have h1 : i ∉ insert i₁ s := by simp [his, hne1]
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hi₁s, hs_card]
        refine TauCeti.le_decreasingRearrangement hbdd ht_card fun x hx ↦ ?_
        rcases Finset.mem_insert.1 hx with rfl | hx1
        · exact le_rfl
        · rcases Finset.mem_insert.1 hx1 with rfl | hxs
          · exact hi₁_max i his
          · obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.1 hxs
            refine (hi₁_max i his).trans (hr₁.symm ▸ ?_)
            rw [hf_eq j₀]
            exact TauCeti.antitone_decreasingRearrangement (Nat.le_of_lt j₀.2)
  exact ⟨(hmain k le_rfl).choose, (hmain k le_rfl).choose_spec.1⟩

/-- **SVD-optimal Boullé–Townsend Continuous Randomized Range Finder tail bound.** For a centered
Gaussian measure `μ` on a separable Hilbert space `H₁` with injective covariance operator
`K := covarianceOperator μ` (`ker K = ⊥`), `1 ≤ k`, `4 ≤ p`, `(k : Cardinal) ≤ Module.rank ℝ H₁`,
and Hilbert–Schmidt `F : H₁ →L[ℝ] H₂`, there exists an orthonormal `k`-column quasimatrix
`V : Fin k → H₁` of top `k` right singular vectors of `F` with `K_V` positive definite,
`‖F ∘L complRangeProj V‖_HS = √(∑' n, (F.singularValue (n + k) : ℝ) ^ 2)`, and probability at
least `1 - t ^ (-p) - exp (-s ^ 2)` that `‖complRangeProj (F ∘ g) ∘L F‖_HS` satisfies the
Boullé–Townsend (2022) Theorem 1 bound. -/
theorem exists_top_rightSingularVectors_complRangeProj_tail
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (μ : Measure H₁) [IsGaussian μ] (hμ_mean : μ[id] = 0)
    (hK_ker : LinearMap.ker (covarianceOperator μ : H₁ →ₗ[ℝ] H₁) = ⊥)
    {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (hk_rank : (k : Cardinal) ≤ Module.rank ℝ H₁)
    {F : H₁ →L[ℝ] H₂} (hF : F.IsHilbertSchmidt) {t s : ℝ} (ht : 1 ≤ t) (hs : 2 ≤ s) :
    ∃ V : Fin k → H₁, Orthonormal ℝ V ∧
      (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ).PosDef ∧
      (F ∘L HilbertQuasimatrix.complRangeProj V).hilbertSchmidtNorm =
        Real.sqrt (∑' n : ℕ, (F.singularValue (n + k) : ℝ) ^ 2) ∧
      (Measure.pi fun _ : Fin (k + p) ↦ μ).real
          {g : Fin (k + p) → H₁ |
            Real.sqrt (1 + t ^ 2 * s ^ 2 *
              (3 * (Matrix.of fun i j : Fin k ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ)⁻¹.trace *
                (covarianceOperator μ).operatorTrace * (((k : ℝ) + p) / ((p : ℝ) + 1)))) *
              Real.sqrt (∑' n : ℕ, (F.singularValue (n + k) : ℝ) ^ 2) <
            (HilbertQuasimatrix.complRangeProj (F ∘ g) ∘L F).hilbertSchmidtNorm} ≤
        t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  classical
  obtain ⟨ι₀, b₀, -⟩ := exists_hilbertBasis ℝ H₁
  have hF_fin₀ : F.hilbertSchmidtEnergy b₀ ≠ ⊤ :=
    (F.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀).1 hF
  have hFc : IsCompactOperator F := F.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hF_fin₀
  obtain ⟨ι, b, -, hF_orth⟩ := hFc.exists_hilbertBasis_pairwise_inner_eq_zero
  have hnull : Tendsto (fun i : ι ↦ ‖F (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hFc
  obtain ⟨f, hf_dr⟩ := exists_embedding_decreasingRearrangement (fun i : ι ↦ ‖F (b i)‖)
    (fun _ ↦ norm_nonneg _) hnull (HilbertQuasimatrix.le_card_of_hilbertBasis b hk_rank)
  let V : Fin k → H₁ := b ∘ f
  have hV_orth : Orthonormal ℝ V := b.orthonormal.comp f f.injective
  have hK_eq_c : covarianceOperator μ = centeredCovarianceOperator μ := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [covarianceOperator_inner IsGaussian.memLp_two_id,
      inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id, hμ_mean]
    simp [real_inner_comm]
  have hK_posOp : (covarianceOperator μ).IsPositive :=
    hK_eq_c ▸ isPositive_centeredCovarianceOperator (μ := μ)
  let K_V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ ⟪V i, covarianceOperator μ (V j)⟫_ℝ
  have hKV : K_V.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, K_V, Matrix.of_apply]
      exact (hK_posOp.isSymmetric (V j) (V i)).symm.trans (real_inner_comm _ _)
    · let x : H₁ := ∑ i : Fin k, c i • V i
      have hx0 : x ≠ 0 := by
        intro hx
        have := (linearIndependent_iff'.1 hV_orth.linearIndependent) Finset.univ c hx
        exact hc (funext fun i ↦ this i (Finset.mem_univ i))
      have hKx0 : covarianceOperator μ x ≠ 0 := fun h ↦ hx0 <|
        (Submodule.mem_bot ℝ).1
          (hK_ker ▸ (LinearMap.mem_ker (f := (covarianceOperator μ : H₁ →ₗ[ℝ] H₁))).2 h)
      have hquad : star c ⬝ᵥ (K_V *ᵥ c) = ⟪x, covarianceOperator μ x⟫_ℝ := by
        simp only [x, dotProduct, Matrix.mulVec, K_V, Matrix.of_apply, star_trivial,
          sum_inner, map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : ⟪V i, covarianceOperator μ (V j)⟫_ℝ = ⟪V j, covarianceOperator μ (V i)⟫_ℝ :=
          (real_inner_comm _ _).trans (hK_posOp.isSymmetric (V j) (V i))
        rw [hsym]; ring
      rw [hquad]
      have hpos := hK_posOp.norm_apply_sq_le x
      have hnorm_pos : 0 < ‖covarianceOperator μ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hKx0)
      have hK_pos : 0 < ‖covarianceOperator μ‖ :=
        pos_of_mul_pos_left ((norm_pos_iff.2 hKx0).trans_le ((covarianceOperator μ).le_opNorm x))
          (norm_nonneg x)
      nlinarith [hK_posOp.inner_nonneg_right x]
  let T := F ∘L HilbertQuasimatrix.complRangeProj V
  have _hT_hs : T.IsHilbertSchmidt := hF.comp_right _
  have hF_fin : F.hilbertSchmidtEnergy b ≠ ⊤ :=
    (F.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).1 hF
  have hsumm_F : Summable fun i : ι ↦ ‖F (b i)‖ ^ 2 := by
    have hsumm_nn : Summable fun i : ι ↦ ‖F (b i)‖₊ ^ 2 := by
      have : (fun i : ι ↦ ((‖F (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) = fun i ↦ ‖F (b i)‖ₑ ^ 2 := by
        ext i; simp [eNorm_eq_nnNorm]
      rw [← ENNReal.tsum_coe_ne_top_iff_summable, this,
        ← ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact hF_fin
    simpa [NNReal.coe_pow] using NNReal.summable_coe.2 hsumm_nn
  have hF_sq : F.hilbertSchmidtNorm ^ 2 = ∑' i : ι, ‖F (b i)‖ ^ 2 := by
    rw [F.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne]
    exact tsum_congr fun i ↦ by
      rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hT_sq : T.hilbertSchmidtNorm ^ 2 = ∑' i : ι, ‖T (b i)‖ ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun _ ↦ (ENNReal.pow_lt_top eNorm_lt_top).ne]
    exact tsum_congr fun i ↦ by
      rw [ENNReal.toReal_pow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  let s_f : Finset ι := Finset.univ.image f
  have hT_col (i : ι) : ‖T (b i)‖ ^ 2 = if i ∈ s_f then 0 else ‖F (b i)‖ ^ 2 := by
    by_cases hi : i ∈ s_f
    · simp only [hi, ↓reduceIte]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      have h0 : T (b (f j)) = 0 := by
        change F (HilbertQuasimatrix.complRangeProj V (V j)) = 0
        rw [HilbertQuasimatrix.complRangeProj_apply_col, map_zero]
      rw [h0, norm_zero, zero_pow two_ne_zero]
    · simp only [hi, ↓reduceIte]
      have horth (j : Fin k) : ⟪V j, b i⟫_ℝ = 0 :=
        b.orthonormal.2 fun h ↦ hi (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h⟩)
      have hP : HilbertQuasimatrix.complRangeProj V (b i) = b i := by
        rw [HilbertQuasimatrix.complRangeProj_def, sub_apply, ContinuousLinearMap.id_apply,
          HilbertQuasimatrix.rangeProj_apply_eq_sum_of_orthonormal hV_orth]
        simp [horth]
      simp [T, hP]
  have hsplit_F : ∑' i : ι, ‖T (b i)‖ ^ 2 =
      (∑' i : ι, ‖F (b i)‖ ^ 2) - ∑ j : Fin k, ‖F (b (f j))‖ ^ 2 := by
    have hdiff_eq : (fun i : ι ↦ ‖T (b i)‖ ^ 2) =
        fun i ↦ ‖F (b i)‖ ^ 2 - (if i ∈ s_f then ‖F (b i)‖ ^ 2 else 0) := by
      ext i; rw [hT_col i]; by_cases hi : i ∈ s_f <;> simp [hi]
    have hfin_summ : Summable fun i : ι ↦ if i ∈ s_f then ‖F (b i)‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := s_f) fun i hi ↦ by simp only [hi, ↓reduceIte]
    have htsum_sf : ∑' i : ι, (if i ∈ s_f then ‖F (b i)‖ ^ 2 else 0) =
        ∑ j : Fin k, ‖F (b (f j))‖ ^ 2 := by
      calc ∑' i : ι, (if i ∈ s_f then ‖F (b i)‖ ^ 2 else 0)
          = ∑ i ∈ s_f, (if i ∈ s_f then ‖F (b i)‖ ^ 2 else 0) :=
            tsum_eq_sum fun i hi ↦ by simp only [hi, ↓reduceIte]
        _ = ∑ i ∈ s_f, ‖F (b i)‖ ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
        _ = ∑ j : Fin k, ‖F (b (f j))‖ ^ 2 :=
            Finset.sum_image fun a _ b _ h ↦ f.injective h
    rw [hdiff_eq, hsumm_F.tsum_sub hfin_summ, htsum_sf]
  have htop_sum : ∑ j : Fin k, ‖F (b (f j))‖ ^ 2 =
      ∑ n ∈ Finset.range k, (F.singularValue n : ℝ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf_dr j, b.singularValue_eq_decreasingRearrangement hF_orth j.1]
  have hsumm_sv : Summable fun n : ℕ ↦ (F.singularValue n : ℝ) ^ 2 :=
    (F.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).1 hF_fin
  have htail_sq : T.hilbertSchmidtNorm ^ 2 = ∑' n : ℕ, (F.singularValue (n + k) : ℝ) ^ 2 := by
    have hts := hsumm_sv.sum_add_tsum_nat_add k
    rw [← F.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq] at hts
    rw [hT_sq, hsplit_F, ← hF_sq, htop_sum]
    linarith
  have hnorm_eq : T.hilbertSchmidtNorm =
      Real.sqrt (∑' n : ℕ, (F.singularValue (n + k) : ℝ) ^ 2) := by
    rw [← htail_sq, Real.sqrt_sq T.hilbertSchmidtNorm_nonneg]
  refine ⟨V, hV_orth, hKV, hnorm_eq, ?_⟩
  simpa only [← hnorm_eq] using
    measureReal_hilbertSchmidtNorm_complRangeProj_comp_gt_le
      μ hμ_mean hk hp hV_orth hKV hF ht hs

end ContinuousRangeFinderBounds

end ProbabilityTheory
