module

public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import PaperLib.Probability.SpinGlassConformalKPZ.LaguerreKernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Airy-Edge Steepest Descent Asymptotics for the Conjugated Laguerre Kernel

Pure-proof under standard Lean axioms of the Airy-edge Tracy–Widom GUE scaling limit for
`laguerreConjKernel (N k)
(M k - N k)` when `M k = γ N k + O(1)` (`γ ≥ 1`), via two-circle factorization, steepest-descent
Gaussian bounds, cubic saddle convergence to `airyContour 1`, Hadamard bounds, and Tannery's
theorem.

## Main declarations
- `fredholmTerm_affine_Ioi`, `fredholmTerm_gauge`: affine & gauge invariances of `fredholmTerm`.
- `abs_det_le_hadamard_const`, `tendsto_fredholmDet_of_exp_bound`: Hadamard determinant bound and
  general Fredholm determinant convergence on `(0, ∞)` under `C * exp (-u - v)` domination.
- `tendsto_fredholmDet_laguerreConjKernel_tracyWidomGUE`: Airy-edge scaling limit to
  `tracyWidomGUECdf s`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Fredholm Term Invariances, Hadamard Bound, and General Convergence -/

section FredholmConvergence

private lemma measure_pi_smul_nnreal {n : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] (d : ℝ≥0) :
    Measure.pi (fun _ : Fin n ↦ d • ν) = d ^ n • Measure.pi (fun _ : Fin n ↦ ν) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.coe_pow]

private lemma map_volume_restrict_Ioi_affine (a c : ℝ) (hc : 0 < c) :
    (volume.restrict (Ioi (0 : ℝ))).map (fun u : ℝ ↦ a + c * u) =
      (Real.toNNReal c⁻¹) • volume.restrict (Ioi a) := by
  let f : ℝ → ℝ := fun u ↦ a + c * u
  have hf_meas : Measurable f := (measurable_const_mul c).const_add a
  have hpre : f ⁻¹' Ioi a = Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioi, f]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hmap_vol : (volume : Measure ℝ).map f = (Real.toNNReal c⁻¹) • (volume : Measure ℝ) := by
    have hmul : (volume : Measure ℝ).map (fun u : ℝ ↦ c * u) =
        (Real.toNNReal c⁻¹) • (volume : Measure ℝ) := by
      have h := Real.map_volume_mul_left hc.ne'
      rw [abs_of_pos (inv_pos.mpr hc)] at h
      ext s _; rw [h, smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]; rfl
    rw [show f = (fun u : ℝ ↦ a + u) ∘ (fun u : ℝ ↦ c * u) from rfl,
      ← Measure.map_map (measurable_const_add a) (measurable_const_mul c), hmul, Measure.map_smul,
      (measurePreserving_add_left (volume : Measure ℝ) a).map_eq]
    exact (measurable_const_add a).aemeasurable
  rw [← hpre, ← Measure.restrict_map hf_meas measurableSet_Ioi, hmap_vol, Measure.restrict_smul]

/-- Affine change of variables for `fredholmTerm` on right half-lines `(a, ∞)`:
pulling `c > 0` inside the `n × n` determinant maps `Ioi a` to `Ioi 0`. -/
theorem fredholmTerm_affine_Ioi (a c : ℝ) (hc : 0 < c) (K : ℝ → ℝ → ℝ) (n : ℕ) :
    fredholmTerm (volume.restrict (Ioi a)) K n =
      fredholmTerm (volume.restrict (Ioi (0 : ℝ)))
        (fun u v ↦ c * K (a + c * u) (a + c * v)) n := by
  rw [fredholmTerm_def, fredholmTerm_def]
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (MeasurableEquiv.mulLeft₀ c hc.ne').trans
      (MeasurableEquiv.addLeft a)
  have _ : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).map (fun u : ℝ ↦ a + c * u)) := by
    rw [map_volume_restrict_Ioi_affine a c hc]; infer_instance
  have hmap : (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))).map e =
      (Real.toNNReal c⁻¹) ^ n • Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioi a)) := by
    change (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))).map
      (fun u i ↦ a + c * u i) = _
    rw [Measure.pi_map_pi (fun _ ↦ ((measurable_const_mul c).const_add a).aemeasurable)]
    simp_rw [map_volume_restrict_Ioi_affine a c hc]
    exact measure_pi_smul_nnreal (volume.restrict (Ioi a)) (Real.toNNReal c⁻¹)
  have hdet : ∀ u : Fin n → ℝ,
      (Matrix.of fun i j : Fin n ↦ c * K (a + c * u i) (a + c * u j)).det =
        c ^ n * (Matrix.of fun i j : Fin n ↦ K (e u i) (e u j)).det := fun u ↦ by
    rw [show (Matrix.of fun i j : Fin n ↦ c * K (a + c * u i) (a + c * u j)) =
      c • Matrix.of fun i j : Fin n ↦ K (e u i) (e u j) by ext i j; rfl,
      Matrix.det_smul, Fintype.card_fin]
  simp_rw [hdet, integral_const_mul]
  have hint_eq := integral_map_equiv e
    (μ := Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ)))
    (fun x ↦ (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)
  rw [hmap, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_pow,
    Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), smul_eq_mul] at hint_eq
  rw [← hint_eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]

/-- Diagonal gauge invariance of `fredholmTerm`: conjugating `K u v` by `g u / g v` with `g`
nowhere vanishing leaves every `fredholmTerm μ K n` unchanged. -/
theorem fredholmTerm_gauge (μ : Measure ℝ) (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ x, g x ≠ 0) (n : ℕ) :
    fredholmTerm μ (fun u v ↦ (g u / g v) * K u v) n = fredholmTerm μ K n := by
  rw [fredholmTerm_def, fredholmTerm_def]; congr 1; ext x
  have hmat : (Matrix.of fun i j : Fin n ↦ (g (x i) / g (x j)) * K (x i) (x j)) =
      Matrix.diagonal (fun i ↦ g (x i)) * (Matrix.of fun i j : Fin n ↦ K (x i) (x j)) *
        Matrix.diagonal (fun i ↦ (g (x i))⁻¹) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']; ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : (∏ i : Fin n, g (x i)) * (∏ i : Fin n, (g (x i))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hg (x i))
  linear_combination (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det * hprod

/-- Hadamard determinant bound for real `n × n` matrices with entrywise bound `|M i j| ≤ C`. -/
theorem abs_det_le_hadamard_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j, |M i j| ≤ C) : |M.det| ≤ (Real.sqrt n * C) ^ n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ M i j)
  have hhad := b.norm_det_le_prod_norm v
  rw [Module.Basis.det_apply, show b.toBasis.toMatrix v = M by
    ext i j; simp [b, v, Module.Basis.toMatrix_apply], Real.norm_eq_abs] at hhad
  refine hhad.trans ((Finset.prod_le_prod₀ (g := fun _ ↦ Real.sqrt n * C)
    (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans_eq (by simp))
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖(v j).ofLp i‖ ^ 2 ≤ (n : ℝ) * C ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      simpa [v, Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2).trans_eq
      (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hC])

private lemma abs_det_le_exp_hadamard {n : ℕ} {K : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ u ≥ 0, ∀ v ≥ 0, |K u v| ≤ C * Real.exp (-u - v))
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    |(Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det| ≤
      (Real.sqrt n * C) ^ n * ∏ i : Fin n, Real.exp (-2 * x i) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Real.exp (x i + x j) * K (x i) (x j)
  have hmat : (Matrix.of fun i j : Fin n ↦ K (x i) (x j)) =
      Matrix.diagonal (fun i ↦ Real.exp (-x i)) * M *
        Matrix.diagonal (fun i ↦ Real.exp (-x i)) := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    have hexp : Real.exp (-x i) * Real.exp (x i + x j) * Real.exp (-x j) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination -K (x i) (x j) * hexp
  have hM_bd : ∀ i j, |M i j| ≤ C := fun i j ↦ by
    dsimp only [M, Matrix.of_apply]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hK _ (hx i) _ (hx j)) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add, show x i + x j + (-x i - x j) = 0 by ring,
        Real.exp_zero, mul_one])
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    abs_mul, abs_mul, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)]
  have hprod : (∏ i : Fin n, Real.exp (-x i)) * (∏ i : Fin n, Real.exp (-x i)) =
      ∏ i : Fin n, Real.exp (-2 * x i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring
  exact (by rw [← hprod]; ring : _ = |M.det| * ∏ i : Fin n, Real.exp (-2 * x i)).trans_le
    (mul_le_mul_of_nonneg_right (abs_det_le_hadamard_const M hC hM_bd)
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))

private lemma summable_hadamard_series (D : ℝ) (hD : 0 ≤ D) :
    Summable (fun n : ℕ ↦ (Real.sqrt n * D) ^ n / (n.factorial : ℝ)) := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [zero_pow (by simpa using hn)]
  · refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil ((4 * D) ^ 2) + 1))] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hn)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h4D : 4 * D ≤ Real.sqrt (n + 1 : ℕ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * D)]
      have hle : Nat.ceil ((4 * D) ^ 2) ≤ n := by have := le_trans (le_max_right _ _) hn; omega
      exact Real.sqrt_le_sqrt
        ((Nat.le_ceil _).trans (by exact_mod_cast le_trans hle (Nat.le_succ n)))
    have hratio_sqrt : (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ^ n ≤ 2 := by
      have hpow : (1 + (n : ℝ)⁻¹) ^ n ≤ 4 :=
        (pow_le_pow_left₀ (b := Real.exp ((n : ℝ)⁻¹)) (by positivity)
          (by linarith [Real.add_one_le_exp ((n : ℝ)⁻¹)]) n).trans
          (by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn_pos.ne']; linarith [Real.exp_one_lt_three])
      have hsq : ((Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ^ n) ^ 2 ≤ 2 ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, Real.sq_sqrt hn1_pos.le,
          Real.sq_sqrt hn_pos.le, show ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ by
            push_cast; field_simp [hn_pos.ne']]
        exact hpow.trans (by norm_num)
      nlinarith [show 0 ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ^ n by positivity]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (Real.sqrt ((n + 1 : ℕ) : ℝ) * D) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        (D / Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ^ n) *
        ((Real.sqrt (n : ℝ) * D) ^ n / (n.factorial : ℝ)) by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_pow, mul_pow, div_pow]
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsn1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
        field_simp [hsn, hsn1, (by positivity : (n.factorial : ℝ) ≠ 0), pow_ne_zero n hsn,
          hn1_pos.ne']
        exact Real.sq_sqrt hn1_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hD_le : D / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn1_pos) (by norm_num : (0 : ℝ) < 4)]; linarith
    nlinarith [div_nonneg hD_pos.le (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ))]

/-- General Fredholm determinant convergence on `(0, ∞)`: if continuous kernels `K k` converge
pointwise to `K_lim` on `(0, ∞) × (0, ∞)` and satisfy a uniform exponential bound
`|K k u v| ≤ C * exp (-u - v)` eventually, then `fredholmDet (Ioi 0) (K k)` converges to
`fredholmDet (Ioi 0) K_lim`. -/
theorem tendsto_fredholmDet_of_exp_bound
    {K : ℕ → ℝ → ℝ → ℝ} {K_lim : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hK_cont : ∀ᶠ k in atTop, Continuous (Function.uncurry (K k)))
    (hK_bd : ∀ᶠ k in atTop, ∀ u ≥ 0, ∀ v ≥ 0, |K k u v| ≤ C * Real.exp (-u - v))
    (hK_lim : ∀ u > 0, ∀ v > 0, Tendsto (fun k ↦ K k u v) atTop (nhds (K_lim u v))) :
    Tendsto (fun k ↦ fredholmDet (volume.restrict (Ioi (0 : ℝ))) (K k))
      atTop (nhds (fredholmDet (volume.restrict (Ioi (0 : ℝ))) K_lim)) := by
  simp_rw [fredholmDet_def]
  have hpi_exp : ∀ n : ℕ,
      Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-2 * x i))
        (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))) ∧
      (∫ x : Fin n → ℝ, ∏ i : Fin n, Real.exp (-2 * x i)
        ∂Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))) = (2 : ℝ)⁻¹ ^ n := fun n ↦
    ⟨MeasureTheory.Integrable.fintype_prod fun _ ↦
        integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0, by
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ volume.restrict (Ioi 0))
        (fun _ t ↦ Real.exp (-2 * t)),
        show (∫ t in Ioi (0 : ℝ), Real.exp (-2 * t)) = (2 : ℝ)⁻¹ by
          rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; simp]
      simp⟩
  have hae_pos : ∀ n : ℕ, ∀ᵐ x : Fin n → ℝ ∂Measure.pi
      (fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin n, 0 < x i := fun n ↦ by
    rw [← Measure.restrict_pi_pi]
    exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)).mono
      fun _ hx i ↦ hx i (Set.mem_univ i)
  refine tendsto_tsum_of_dominated_convergence (summable_hadamard_series (C / 2) (by positivity))
    (fun n ↦ ?_) ?_
  · refine Tendsto.const_mul _ ?_; simp_rw [fredholmTerm_def]
    let μn := Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ)))
    have hF_meas : ∀ᶠ k in atTop, AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ (Matrix.of fun i j : Fin n ↦ K k (x i) (x j)).det) μn :=
      hK_cont.mono fun k hk ↦ (show Continuous (fun x : Fin n → ℝ ↦
        Matrix.of fun i j : Fin n ↦ K k (x i) (x j)) from continuous_pi fun i ↦
          continuous_pi fun j ↦
            hk.comp ((continuous_apply (A := fun _ : Fin n ↦ ℝ) i).prodMk
              (continuous_apply (A := fun _ : Fin n ↦ ℝ) j))).matrix_det.aestronglyMeasurable
    have hdom_bd : ∀ᶠ k in atTop, ∀ᵐ x : Fin n → ℝ ∂μn,
        ‖(Matrix.of fun i j : Fin n ↦ K k (x i) (x j)).det‖ ≤
          (Real.sqrt n * C) ^ n * ∏ i : Fin n, Real.exp (-2 * x i) :=
      hK_bd.mono fun k hk ↦ (hae_pos n).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact abs_det_le_exp_hadamard hC hk (fun i ↦ (hx i).le)
    have hpt : ∀ᵐ x : Fin n → ℝ ∂μn,
        Tendsto (fun k ↦ (Matrix.of fun i j : Fin n ↦ K k (x i) (x j)).det) atTop
          (nhds (Matrix.of fun i j : Fin n ↦ K_lim (x i) (x j)).det) :=
      (hae_pos n).mono fun x hx ↦ (continuous_id.matrix_det.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hK_lim _ (hx i) _ (hx j))
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hF_meas.and hdom_bd)
    rw [← tendsto_add_atTop_iff_nat k0]
    exact tendsto_integral_of_dominated_convergence
      (fun x : Fin n → ℝ ↦ (Real.sqrt n * C) ^ n * ∏ i : Fin n, Real.exp (-2 * x i))
      (fun m ↦ (hk0 (m + k0) (Nat.le_add_left k0 m)).1) ((hpi_exp n).1.const_mul _)
      (fun m ↦ (hk0 (m + k0) (Nat.le_add_left k0 m)).2)
      (hpt.mono fun _ hx ↦ hx.comp (tendsto_add_atTop_nat k0))
  · filter_upwards [hK_bd] with k hk n
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (Nat.cast_nonneg _), fredholmTerm_def]
    let μn := Measure.pi (fun _ : Fin n ↦ volume.restrict (Ioi (0 : ℝ)))
    have hnorm_le : ‖∫ x : Fin n → ℝ, (Matrix.of fun i j : Fin n ↦ K k (x i) (x j)).det ∂μn‖ ≤
        (Real.sqrt n * C) ^ n * (2 : ℝ)⁻¹ ^ n :=
      (norm_integral_le_of_norm_le ((hpi_exp n).1.const_mul _) ((hae_pos n).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact abs_det_le_exp_hadamard hC hk (fun i ↦ (hx i).le))).trans_eq
        (by rw [integral_const_mul, (hpi_exp n).2])
    exact (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq
      (by rw [← mul_pow]; ring)

end FredholmConvergence

/-! ### 2. Saddle-Point Algebra and Elementary Log/Trigonometric Bounds -/

section SaddleAlgebra

private lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin (div_nonneg (abs_nonneg θ) zero_le_two) (by linarith)) 2
  have hcos : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [show Real.cos θ = Real.cos |θ| by
      rcases le_total 0 θ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]]
    conv_lhs => rw [show |θ| = 2 * (|θ| / 2) by ring, Real.cos_two_mul]
    linear_combination -2 * Real.sin_sq_add_cos_sq (|θ| / 2)
  rw [hcos]; linarith [show 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 = 2 / Real.pi ^ 2 * θ ^ 2 by
    rw [mul_pow, div_pow, div_pow, sq_abs]; ring]

private lemma norm_clog_one_add_sub_cubic_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)‖ ≤ ‖z‖ ^ 4 / 2 := by
  have h := Complex.norm_log_sub_logTaylor_le 3 (by linarith : ‖z‖ < 1)
  rw [show Complex.logTaylor (3 + 1) z = z - z ^ 2 / 2 + z ^ 3 / 3 by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num; ring] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
  exact h.trans ((by norm_num : ‖z‖ ^ (3 + 1) * (1 - ‖z‖)⁻¹ / ((3 : ℕ) + 1 : ℝ) =
    ‖z‖ ^ 4 * (1 - ‖z‖)⁻¹ / 4).trans_le ((by gcongr : ‖z‖ ^ 4 * (1 - ‖z‖)⁻¹ / 4 ≤
    ‖z‖ ^ 4 * 2 / 4).trans_eq (by ring)))

private lemma norm_clog_one_add_le_two_mul_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hc := norm_clog_one_add_sub_cubic_le hz
  have htri := norm_sub_norm_le (Complex.log (1 + z)) (z - z ^ 2 / 2 + z ^ 3 / 3)
  have ha := norm_add_le (z - z ^ 2 / 2) (z ^ 3 / 3); have hb := norm_sub_le z (z ^ 2 / 2)
  rw [norm_div, norm_pow, Complex.norm_ofNat] at ha hb
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2 : ‖z‖ ^ 2 ≤ (1 / 2) * ‖z‖ := by nlinarith
  have hz3 : ‖z‖ ^ 3 ≤ (1 / 4) * ‖z‖ := by nlinarith
  have hz4 : ‖z‖ ^ 4 ≤ (1 / 8) * ‖z‖ := by nlinarith
  linarith

private lemma abs_log_one_add_sub_cubic_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)| ≤ t ^ 4 / 2 := by
  have h := norm_clog_one_add_sub_cubic_le (z := (t : ℂ)) (by simpa using ht)
  rw [show Complex.log (1 + (t : ℂ)) - ((t : ℂ) - (t : ℂ) ^ 2 / 2 + (t : ℂ) ^ 3 / 3) =
      ((Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3) : ℝ) : ℂ) by
    rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by linarith [neg_abs_le t])]; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [show |t| ^ 4 = t ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    using h

private lemma abs_log_one_add_le_two_mul_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h := norm_clog_one_add_le_two_mul_norm (z := (t : ℂ)) (by simpa using ht)
  rwa [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by linarith [neg_abs_le t]), Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h

private noncomputable def saddlePt (γ : ℝ) : ℝ := Real.sqrt γ / (1 + Real.sqrt γ)

private noncomputable def laguerreScale (γ : ℝ) (N : ℕ) : ℝ :=
  johanssonScale γ * (N : ℝ) ^ ((1 : ℝ) / 3)

private lemma saddlePt_pos {γ : ℝ} (hγ : 1 ≤ γ) : 0 < saddlePt γ := by
  dsimp only [saddlePt]; have : 0 < Real.sqrt γ := Real.sqrt_pos.mpr (by linarith); positivity

private lemma one_sub_saddlePt {γ : ℝ} (hγ : 1 ≤ γ) : 1 - saddlePt γ = 1 / (1 + Real.sqrt γ) := by
  dsimp only [saddlePt]; have h1q : 1 + Real.sqrt γ ≠ 0 := by positivity
  field_simp [h1q]; ring

private lemma one_sub_saddlePt_pos {γ : ℝ} (hγ : 1 ≤ γ) : 0 < 1 - saddlePt γ := by
  rw [one_sub_saddlePt hγ]; positivity

private lemma one_sub_saddlePt_le_saddlePt {γ : ℝ} (hγ : 1 ≤ γ) : 1 - saddlePt γ ≤ saddlePt γ := by
  rw [one_sub_saddlePt hγ, saddlePt]
  exact div_le_div_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ)
    (by positivity)

private lemma johanssonScale_cube {γ : ℝ} (hγ : 1 ≤ γ) :
    johanssonScale γ ^ 3 = (1 + Real.sqrt γ) ^ 4 / Real.sqrt γ := by
  have hγ_pos : 0 < γ := by linarith
  rw [johanssonScale_def, mul_pow]
  have h1 : (γ ^ (-(1 / 6 : ℝ))) ^ 3 = (Real.sqrt γ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le,
      show -(1 / 6 : ℝ) * (3 : ℕ) = -(1 / 2) by norm_num,
      Real.rpow_neg hγ_pos.le, ← Real.sqrt_eq_rpow]
  have h2 : ((1 + Real.sqrt γ) ^ ((4 : ℝ) / 3)) ^ 3 = (1 + Real.sqrt γ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℝ) / 3) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  rw [h1, h2, div_eq_mul_inv, mul_comm]

private lemma laguerreScale_cube {γ : ℝ} (N : ℕ) :
    laguerreScale γ N ^ 3 = johanssonScale γ ^ 3 * (N : ℝ) := by
  rw [laguerreScale, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)),
    ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num

private lemma tendsto_laguerreScale_atTop {γ : ℝ} (hγ : 1 ≤ γ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ laguerreScale γ (N k)) atTop atTop :=
  Tendsto.const_mul_atTop (johanssonScale_pos (by linarith))
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp hN))

private lemma saddle_identities {γ : ℝ} (hγ : 1 ≤ γ) :
    γ / saddlePt γ ^ 2 = johanssonMean γ ∧
    1 / (1 - saddlePt γ) ^ 2 = johanssonMean γ ∧
    -johanssonMean γ + γ / saddlePt γ + 1 / (1 - saddlePt γ) = 0 ∧
    -γ / (2 * saddlePt γ ^ 2) + 1 / (2 * (1 - saddlePt γ) ^ 2) = 0 ∧
    γ / (3 * saddlePt γ ^ 3) + 1 / (3 * (1 - saddlePt γ) ^ 3) = johanssonScale γ ^ 3 / 3 := by
  have hγ_pos : 0 < γ := by linarith
  have hq_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hq2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ_pos.le
  rw [johanssonMean_def, johanssonScale_cube hγ, one_sub_saddlePt hγ, saddlePt]
  generalize Real.sqrt γ = q at hq_pos hq2 ⊢
  have h1q : 1 + q ≠ 0 := by positivity
  rw [← hq2]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hq_pos.ne', h1q] <;> ring

private lemma saddle_cubic_algebra {γ : ℝ} (hγ : 1 ≤ γ) (δ : ℂ) :
    -(johanssonMean γ : ℂ) * δ +
      (γ : ℂ) * (δ / (saddlePt γ : ℂ) - (δ / (saddlePt γ : ℂ)) ^ 2 / 2 +
        (δ / (saddlePt γ : ℂ)) ^ 3 / 3) -
      ((-δ / ((1 - saddlePt γ : ℝ) : ℂ)) - (-δ / ((1 - saddlePt γ : ℝ) : ℂ)) ^ 2 / 2 +
        (-δ / ((1 - saddlePt γ : ℝ) : ℂ)) ^ 3 / 3) =
      ((johanssonScale γ : ℂ) ^ 3 / 3) * δ ^ 3 := by
  obtain ⟨_, _, h1, h2, h3⟩ := saddle_identities hγ
  have h1c : -(johanssonMean γ : ℂ) + (γ : ℂ) / (saddlePt γ : ℂ) +
      1 / ((1 - saddlePt γ : ℝ) : ℂ) = 0 := by exact_mod_cast h1
  have h2c : -(γ : ℂ) / (2 * (saddlePt γ : ℂ) ^ 2) +
      1 / (2 * ((1 - saddlePt γ : ℝ) : ℂ) ^ 2) = 0 := by exact_mod_cast h2
  have h3c : (γ : ℂ) / (3 * (saddlePt γ : ℂ) ^ 3) +
      1 / (3 * ((1 - saddlePt γ : ℝ) : ℂ) ^ 3) = (johanssonScale γ : ℂ) ^ 3 / 3 := by
    exact_mod_cast h3
  trans (-(johanssonMean γ : ℂ) + (γ : ℂ) / (saddlePt γ : ℂ) +
      1 / ((1 - saddlePt γ : ℝ) : ℂ)) * δ +
    (-(γ : ℂ) / (2 * (saddlePt γ : ℂ) ^ 2) +
      1 / (2 * ((1 - saddlePt γ : ℝ) : ℂ) ^ 2)) * δ ^ 2 +
    ((γ : ℂ) / (3 * (saddlePt γ : ℂ) ^ 3) +
      1 / (3 * ((1 - saddlePt γ : ℝ) : ℂ) ^ 3)) * δ ^ 3
  · simp only [div_eq_mul_inv, mul_inv, pow_two, pow_three, neg_mul]; ring
  · rw [h1c, h2c, h3c]; ring

private lemma tendsto_mul_cexp_I_div_sub_one {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (τ : ℝ) :
    Tendsto (fun k ↦ (L k : ℂ) * (Complex.exp (Complex.I * ((τ / L k : ℝ) : ℂ)) - 1))
      atTop (nhds (Complex.I * (τ : ℂ))) := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  · have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).cexp
    have hmul := ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop hL, (hL.eventually_gt_atTop 0).mono fun _ hk ↦
        div_ne_zero hτ hk.ne'⟩)).const_mul (τ : ℂ)
    rw [mul_comm (τ : ℂ) Complex.I] at hmul
    refine hmul.congr' ((hL.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply]; rw [slope_def_module]
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne', Complex.ofReal_ne_zero.mpr hτ]

private lemma tendsto_cexp_I_div_one {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (τ : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * ((τ / L k : ℝ) : ℂ))) atTop (nhds 1) := by
  have harg : Tendsto (fun k ↦ Complex.I * ((τ / L k : ℝ) : ℂ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop hL : Tendsto (fun k ↦ τ / L k) atTop (nhds 0))).const_mul
      Complex.I)
  simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp harg

private lemma eventually_mem_Ioc_pi_mul {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (τ : ℝ) :
    ∀ᶠ k in atTop, τ ∈ Ioc (-Real.pi * L k) (Real.pi * L k) :=
  (hL.eventually_gt_atTop (|τ| / Real.pi)).mono fun _ hk ↦
    have := (div_lt_iff₀ Real.pi_pos).mp hk
    ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩

private lemma tendsto_saddle_cubic_phase {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {B : ℝ} (hM_bd : ∀ k, |(M k : ℝ) - γ * (N k : ℝ)| ≤ B)
    {δ : ℕ → ℂ} {L : ℂ}
    (hδ : Tendsto (fun k ↦ (laguerreScale γ (N k) : ℂ) * δ k) atTop (nhds L)) :
    Tendsto (fun k ↦
      Complex.exp (-(johanssonMean γ * (N k : ℝ) : ℂ) * δ k) *
        ((1 + δ k / (saddlePt γ : ℂ)) ^ (M k) /
          (1 - δ k / ((1 - saddlePt γ : ℝ) : ℂ)) ^ (N k)))
      atTop (nhds (Complex.exp (L ^ 3 / 3))) := by
  have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
  have hσ_atTop := tendsto_laguerreScale_atTop hγ hN
  have hzc_pos := saddlePt_pos hγ; have h1zc_pos := one_sub_saddlePt_pos hγ
  have hδ_zero : Tendsto δ atTop (nhds 0) := by
    have hinv : Tendsto (fun k ↦ (laguerreScale γ (N k) : ℂ)⁻¹) atTop (nhds 0) :=
      (by simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hσ_atTop) :
        Tendsto (fun k ↦ (((laguerreScale γ (N k))⁻¹ : ℝ) : ℂ)) atTop (nhds 0)).congr
        fun _ ↦ by push_cast; rfl
    have h1 := hinv.mul hδ; rw [zero_mul] at h1
    refine h1.congr' ((hσ_atTop.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne'), one_mul]
  have hδ_small : ∀ᶠ k in atTop,
      ‖δ k / (saddlePt γ : ℂ)‖ ≤ 1 / 2 ∧ ‖-δ k / ((1 - saddlePt γ : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    have hnorm0 : Tendsto (fun k ↦ ‖δ k‖) atTop (nhds 0) := by
      simpa only [Function.comp_def, norm_zero] using tendsto_norm.comp hδ_zero
    filter_upwards [hnorm0.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < min (saddlePt γ / 2) ((1 - saddlePt γ) / 2)))]
      with k hk
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzc_pos.le,
      norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1zc_pos.le]
    exact ⟨(div_le_iff₀ hzc_pos).mpr (by linarith [(lt_min_iff.mp hk).1]),
      (div_le_iff₀ h1zc_pos).mpr (by linarith [(lt_min_iff.mp hk).2])⟩
  let E : ℕ → ℂ := fun k ↦ -(johanssonMean γ * (N k : ℝ) : ℂ) * δ k +
    (M k : ℂ) * Complex.log (1 + δ k / (saddlePt γ : ℂ)) -
    (N k : ℂ) * Complex.log (1 + (-δ k / ((1 - saddlePt γ : ℝ) : ℂ)))
  have hE_lim : Tendsto E atTop (nhds (L ^ 3 / 3)) := by
    suffices hrem : Tendsto (fun k ↦ E k - ((laguerreScale γ (N k) : ℂ) * δ k) ^ 3 / 3)
        atTop (nhds 0) by simpa [add_sub_cancel] using ((hδ.pow 3).div_const 3).add hrem
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let c4 : ℝ := (γ / (2 * saddlePt γ ^ 4) + 1 / (2 * (1 - saddlePt γ) ^ 4)) / johanssonScale γ ^ 3
    have h1 : Tendsto (fun k ↦ c4 * ‖(laguerreScale γ (N k) : ℂ) * δ k‖ ^ 4 /
        laguerreScale γ (N k)) atTop (nhds 0) :=
      (((tendsto_norm.comp hδ).pow 4).const_mul c4).div_atTop hσ_atTop
    have h2 : Tendsto (fun k ↦ B * (2 / saddlePt γ) * ‖δ k‖) atTop (nhds 0) := by
      simpa [Function.comp_def, norm_zero] using
        (tendsto_norm.comp hδ_zero).const_mul (B * (2 / saddlePt γ))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using h1.add h2)
    filter_upwards [hδ_small, hσ_atTop.eventually_gt_atTop 0] with k ⟨h1, h2⟩ hσk
    set z1 : ℂ := δ k / (saddlePt γ : ℂ); set z2 : ℂ := -δ k / ((1 - saddlePt γ : ℝ) : ℂ)
    have hcube : (laguerreScale γ (N k) : ℂ) ^ 3 = (johanssonScale γ : ℂ) ^ 3 * (N k : ℂ) := by
      exact_mod_cast laguerreScale_cube (γ := γ) (N k)
    rw [show E k - ((laguerreScale γ (N k) : ℂ) * δ k) ^ 3 / 3 =
        (N k : ℂ) * ((γ : ℂ) * (Complex.log (1 + z1) - (z1 - z1 ^ 2 / 2 + z1 ^ 3 / 3)) -
          (Complex.log (1 + z2) - (z2 - z2 ^ 2 / 2 + z2 ^ 3 / 3))) +
        (((M k : ℝ) - γ * (N k : ℝ) : ℝ) : ℂ) * Complex.log (1 + z1) by
      dsimp only [E, z1, z2]; rw [mul_pow, hcube,
        show (johanssonScale γ : ℂ) ^ 3 * (N k : ℂ) * δ k ^ 3 / 3 =
          (N k : ℂ) * (((johanssonScale γ : ℂ) ^ 3 / 3) * δ k ^ 3) by ring,
        ← saddle_cubic_algebra hγ (δ k)]; push_cast; ring]
    have hz1_n : ‖z1‖ = ‖δ k‖ / saddlePt γ := by
      dsimp only [z1]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzc_pos.le]
    have hz2_n : ‖z2‖ = ‖δ k‖ / (1 - saddlePt γ) := by
      dsimp only [z2]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg h1zc_pos.le]
    have hbd1 : ‖(N k : ℂ) * ((γ : ℂ) * (Complex.log (1 + z1) - (z1 - z1 ^ 2 / 2 + z1 ^ 3 / 3)) -
        (Complex.log (1 + z2) - (z2 - z2 ^ 2 / 2 + z2 ^ 3 / 3)))‖ ≤
        c4 * ‖(laguerreScale γ (N k) : ℂ) * δ k‖ ^ 4 / laguerreScale γ (N k) := by
      rw [norm_mul, Complex.norm_natCast]
      have hinner : ‖(γ : ℂ) * (Complex.log (1 + z1) - (z1 - z1 ^ 2 / 2 + z1 ^ 3 / 3)) -
          (Complex.log (1 + z2) - (z2 - z2 ^ 2 / 2 + z2 ^ 3 / 3))‖ ≤
          (γ / (2 * saddlePt γ ^ 4) + 1 / (2 * (1 - saddlePt γ) ^ 4)) * ‖δ k‖ ^ 4 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ γ)]
        have hb1 := mul_le_mul_of_nonneg_left (norm_clog_one_add_sub_cubic_le h1)
          (by linarith : 0 ≤ γ)
        have hb2 := norm_clog_one_add_sub_cubic_le h2
        rw [hz1_n] at hb1; rw [hz2_n] at hb2
        exact (add_le_add hb1 hb2).trans_eq (by
          simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring)
      exact (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)).trans_eq <| by
        rw [mul_left_comm, show (N k : ℝ) * ‖δ k‖ ^ 4 = ‖(laguerreScale γ (N k) : ℂ) * δ k‖ ^ 4 /
          (johanssonScale γ ^ 3 * laguerreScale γ (N k)) by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσk.le, mul_pow,
              show laguerreScale γ (N k) ^ 4 = laguerreScale γ (N k) ^ 3 * laguerreScale γ (N k) by
                ring, laguerreScale_cube (γ := γ) (N k)]
            field_simp [pow_ne_zero 3 hσ_pos.ne', hσk.ne']]
        dsimp only [c4]; ring
    exact (norm_add_le _ _).trans (add_le_add hbd1 <| by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hM_bd k) (norm_clog_one_add_le_two_mul_norm h1) (norm_nonneg _)
        ((abs_nonneg _).trans (hM_bd k))).trans_eq (by rw [hz1_n]; ring))
  refine (Complex.continuous_exp.tendsto _ |>.comp hE_lim).congr'
    (hδ_small.mono fun k ⟨h1, h2⟩ ↦ ?_)
  have hne : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → 1 + w ≠ 0 := fun w hw h0 ↦ by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at this; linarith
  dsimp only [Function.comp_apply, E]
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    Complex.exp_log (hne _ h1), Complex.exp_log (hne _ h2), mul_div_assoc, neg_div,
    ← sub_eq_add_neg]

end SaddleAlgebra

/-! ### 3. Rescaled Contour Factors: Uniform Gaussian Bounds & Airy Convergence -/

section ContourAsymptotics

private noncomputable def radiusA (γ : ℝ) (N : ℕ) : ℝ := (1 - saddlePt γ) - (laguerreScale γ N)⁻¹
private noncomputable def radiusB (γ : ℝ) (N : ℕ) : ℝ := saddlePt γ - (laguerreScale γ N)⁻¹
private noncomputable def gaugeConst (γ : ℝ) (M N : ℕ) : ℝ := (1 - saddlePt γ) ^ N / saddlePt γ ^ M

private noncomputable def rescaledA (γ : ℝ) (M N : ℕ) (u : ℝ) : ℝ :=
  laguerreScale γ N * gaugeConst γ M N *
    Real.exp (saddlePt γ * (johanssonMean γ * (N : ℝ) + laguerreScale γ N * u)) *
    laguerreCircleA M N (radiusA γ N) (johanssonMean γ * (N : ℝ) + laguerreScale γ N * u)

private noncomputable def rescaledB (γ : ℝ) (M N : ℕ) (v : ℝ) : ℝ :=
  laguerreScale γ N * (gaugeConst γ M N)⁻¹ *
    Real.exp (-saddlePt γ * (johanssonMean γ * (N : ℝ) + laguerreScale γ N * v)) *
    laguerreCircleB M N (radiusB γ N) (johanssonMean γ * (N : ℝ) + laguerreScale γ N * v)

private noncomputable def rescaledAIntegrand (γ : ℝ) (M N : ℕ) (u τ : ℝ) : ℂ :=
  Set.indicator (Ioc (-Real.pi * radiusA γ N * laguerreScale γ N)
      (Real.pi * radiusA γ N * laguerreScale γ N)) (fun t ↦
    let θ : ℝ := t / (radiusA γ N * laguerreScale γ N)
    let z : ℂ := (radiusA γ N : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-((johanssonMean γ * (N : ℝ) +
        laguerreScale γ N * u : ℝ) : ℂ) * ((1 - z) - (saddlePt γ : ℂ))) *
      (((1 - z) / (saddlePt γ : ℂ)) ^ M / (z / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N)) τ

private noncomputable def rescaledBIntegrand (γ : ℝ) (M N : ℕ) (v τ : ℝ) : ℂ :=
  Set.indicator (Ioc (-Real.pi * radiusB γ N * laguerreScale γ N)
      (Real.pi * radiusB γ N * laguerreScale γ N)) (fun t ↦
    let θ : ℝ := t / (radiusB γ N * laguerreScale γ N)
    let uc : ℂ := (radiusB γ N : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (((johanssonMean γ * (N : ℝ) +
        laguerreScale γ N * v : ℝ) : ℂ) * (uc - (saddlePt γ : ℂ))) *
      (((1 - uc) / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N / (uc / (saddlePt γ : ℂ)) ^ M)) τ

private lemma intervalIntegral_scale_indicator (L : ℝ) (hL : 0 < L) (g : ℝ → ℂ) :
    (L : ℂ) * ∫ θ in (-Real.pi)..Real.pi, g θ =
      ∫ τ : ℝ, Set.indicator (Ioc (-Real.pi * L) (Real.pi * L)) (fun t ↦ g (t / L)) τ := by
  have hcomp := intervalIntegral.integral_comp_mul_left g (c := L⁻¹)
    (a := -Real.pi * L) (b := Real.pi * L) (inv_ne_zero hL.ne')
  rw [inv_inv, Complex.real_smul,
    show L⁻¹ * (-Real.pi * L) = -Real.pi by field_simp [hL.ne'],
    show L⁻¹ * (Real.pi * L) = Real.pi by field_simp [hL.ne']] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
    ← integral_indicator measurableSet_Ioc]
  congr 1; ext τ; simp only [Set.indicator_apply]; split_ifs <;> [ (congr 1; ring); rfl ]

private lemma rescaledA_eq_re_integral {γ : ℝ} (hγ : 1 ≤ γ) {M N : ℕ}
    (hR : 0 < radiusA γ N) (hσ : 0 < laguerreScale γ N) (u : ℝ) :
    rescaledA γ M N u = ((2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, rescaledAIntegrand γ M N u τ).re := by
  let R := radiusA γ N; let σN := laguerreScale γ N; let ξ := johanssonMean γ * (N : ℝ) + σN * u
  have hzc : (saddlePt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (saddlePt_pos hγ).ne'
  have h1zc : (1 - (saddlePt γ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (one_sub_saddlePt_pos hγ).ne'
  let g : ℝ → ℂ := fun θ ↦ let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(ξ : ℂ) * ((1 - z) - (saddlePt γ : ℂ))) *
      (((1 - z) / (saddlePt γ : ℂ)) ^ M / (z / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N)
  dsimp only [rescaledA]
  rw [laguerreCircleA_def, show laguerreScale γ N * gaugeConst γ M N * Real.exp (saddlePt γ * ξ) *
      (laguerreCircleAComplex M N R ξ).re =
      (((σN * gaugeConst γ M N * Real.exp (saddlePt γ * ξ) : ℝ) : ℂ) *
        laguerreCircleAComplex M N R ξ).re by rw [Complex.re_ofReal_mul],
    laguerreCircleAComplex_def, mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2; have hpt : ∀ θ : ℝ,
      (((σN * gaugeConst γ M N * Real.exp (saddlePt γ * ξ) : ℝ) : ℂ)) *
        (Complex.exp (-(ξ : ℂ) * (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M /
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N *
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = ((R * σN : ℝ) : ℂ) * g θ := fun θ ↦ by
    dsimp only [g, gaugeConst]; set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hexp : Complex.exp ((saddlePt γ : ℂ) * (ξ : ℂ)) * Complex.exp (-((ξ : ℂ) * (1 - z))) =
        Complex.exp (-((ξ : ℂ) * ((1 - z) - (saddlePt γ : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast [Complex.ofReal_exp]; rw [div_pow, div_pow, neg_mul, neg_mul]
    field_simp [pow_ne_zero M hzc, pow_ne_zero N h1zc,
      pow_ne_zero N (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))]
    rw [← hexp]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_scale_indicator (R * σN) (mul_pos hR hσ) g]
  congr 1; ext τ; simp only [rescaledAIntegrand, g, R, σN, ξ, mul_assoc]

private lemma rescaledB_eq_re_integral {γ : ℝ} (hγ : 1 ≤ γ) {M N : ℕ}
    (hr : 0 < radiusB γ N) (hσ : 0 < laguerreScale γ N) (v : ℝ) :
    rescaledB γ M N v = ((2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, rescaledBIntegrand γ M N v τ).re := by
  let r := radiusB γ N; let σN := laguerreScale γ N; let η := johanssonMean γ * (N : ℝ) + σN * v
  have hzc : (saddlePt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (saddlePt_pos hγ).ne'
  have h1zc : (1 - (saddlePt γ : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (one_sub_saddlePt_pos hγ).ne'
  let g : ℝ → ℂ := fun θ ↦ let uc : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp ((η : ℂ) * (uc - (saddlePt γ : ℂ))) *
      (((1 - uc) / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N / (uc / (saddlePt γ : ℂ)) ^ M)
  dsimp only [rescaledB]
  rw [laguerreCircleB_def, show laguerreScale γ N * (gaugeConst γ M N)⁻¹ *
      Real.exp (-saddlePt γ * η) * (laguerreCircleBComplex M N r η).re =
      (((σN * (gaugeConst γ M N)⁻¹ * Real.exp (-saddlePt γ * η) : ℝ) : ℂ) *
        laguerreCircleBComplex M N r η).re by rw [Complex.re_ofReal_mul],
    laguerreCircleBComplex_def, mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2; have hpt : ∀ θ : ℝ,
      (((σN * (gaugeConst γ M N)⁻¹ * Real.exp (-saddlePt γ * η) : ℝ) : ℂ)) *
        (Complex.exp ((η : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N /
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = ((r * σN : ℝ) : ℂ) * g θ := fun θ ↦ by
    dsimp only [g, gaugeConst]; set uc : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hexp : Complex.exp (-((saddlePt γ : ℂ) * (η : ℂ))) * Complex.exp ((η : ℂ) * uc) =
        Complex.exp ((η : ℂ) * (uc - (saddlePt γ : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
    push_cast [Complex.ofReal_exp]; rw [div_pow, div_pow, neg_mul]
    field_simp [pow_ne_zero M hzc, pow_ne_zero N h1zc,
      pow_ne_zero M (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _))]
    rw [← hexp]; dsimp only [uc]; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_scale_indicator (r * σN) (mul_pos hr hσ) g]
  congr 1; ext τ; simp only [rescaledBIntegrand, g, r, σN, η, mul_assoc]

private lemma log_one_sub_radius_split {z0 ε R θ : ℝ} (hz0 : 0 < z0) (hε : 0 < ε) (hR : 0 < R)
    (h1R : 1 - R = z0 + ε) :
    0 < ‖1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
    Real.log (‖1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ / z0) =
      Real.log (1 + ε / z0) +
        (1 / 2) * Real.log (1 + 2 * R * (1 - Real.cos θ) / (z0 + ε) ^ 2) := by
  have hx0_nn : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hw0_pos : 0 < z0 + ε := by linarith
  have hsq : ‖1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (z0 + ε) ^ 2 + 2 * R * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (θ : ℂ)]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ + (1 - R + z0 + ε) * h1R
  have hpos : 0 < ‖1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    by_contra h0; push Not at h0
    nlinarith [norm_nonneg (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))),
      sq_pos_of_pos hw0_pos, mul_nonneg hR.le hx0_nn]
  refine ⟨hpos, ?_⟩
  rw [show ‖1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ / z0 =
        ((z0 + ε) / z0) * Real.sqrt (1 + 2 * R * (1 - Real.cos θ) / (z0 + ε) ^ 2) by
      rw [← Real.sqrt_sq hpos.le, hsq, show (z0 + ε) ^ 2 + 2 * R * (1 - Real.cos θ) =
          (z0 + ε) ^ 2 * (1 + 2 * R * (1 - Real.cos θ) / (z0 + ε) ^ 2) by field_simp [hw0_pos.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw0_pos.le]; ring,
    Real.log_mul (div_pos hw0_pos hz0).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_sqrt (by positivity), show (z0 + ε) / z0 = 1 + ε / z0 by field_simp [hz0.ne']]; ring

private lemma steepest_log_decay_core {μc cp z0 ε R x0 : ℝ} (hcp : 0 < cp) (hz0 : 0 < z0)
    (hε : 0 < ε) (hR : 0 < R) (hx0 : 0 ≤ x0) (hsum : z0 + ε ≤ 1) (hμ : cp / z0 ^ 2 = μc) :
    -μc * (R * x0) + cp * ((1 / 2) * Real.log (1 + 2 * R * x0 / (z0 + ε) ^ 2)) ≤
      -(2 * cp / z0) * ε * (R * x0) := by
  have hw0_pos : 0 < z0 + ε := by linarith
  have hlog_lin : Real.log (1 + 2 * R * x0 / (z0 + ε) ^ 2) ≤ 2 * R * x0 / (z0 + ε) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * R * x0 / (z0 + ε) ^ 2)]
  have h1 : cp * ((1 / 2) * Real.log (1 + 2 * R * x0 / (z0 + ε) ^ 2)) ≤
      cp * (R * x0 / (z0 + ε) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlog_lin hcp.le
    linarith [show cp * (1 / 2 * (2 * R * x0 / (z0 + ε) ^ 2)) =
      cp * (R * x0 / (z0 + ε) ^ 2) by ring]
  have h2 : cp / (z0 + ε) ^ 2 - μc ≤ -(2 * cp / z0) * ε := by
    rw [show cp / (z0 + ε) ^ 2 - μc = -cp * (ε * (2 * z0 + ε)) / (z0 ^ 2 * (z0 + ε) ^ 2) by
      rw [← hμ]; field_simp [hz0.ne', hw0_pos.ne']; ring]
    have hdiv : 2 * cp * ε * z0 / z0 ^ 2 ≤ cp * (ε * (2 * z0 + ε)) / (z0 ^ 2 * (z0 + ε) ^ 2) :=
      (div_le_div_of_nonneg_right (by nlinarith [mul_pos hcp (sq_pos_of_pos hε)])
        (sq_nonneg z0)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_right (sq_nonneg z0) (by nlinarith [hw0_pos, hsum])))
    linarith [show 2 * cp * ε * z0 / z0 ^ 2 = (2 * cp / z0) * ε by field_simp [hz0.ne'],
      show -(cp * (ε * (2 * z0 + ε)) / (z0 ^ 2 * (z0 + ε) ^ 2)) =
        -cp * (ε * (2 * z0 + ε)) / (z0 ^ 2 * (z0 + ε) ^ 2) by ring]
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hR.le hx0)
  linarith [show (cp / (z0 + ε) ^ 2 - μc) * (R * x0) =
    -μc * (R * x0) + cp * (R * x0 / (z0 + ε) ^ 2) by ring]

private lemma gauss_lower_of_cos {γ : ℝ} (hγ : 1 ≤ γ) {N : ℕ} (hN : 0 < N)
    {R τ : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hτ : |τ| ≤ Real.pi * R * laguerreScale γ N) :
    2 / (Real.pi ^ 2 * johanssonScale γ ^ 3) * τ ^ 2 ≤
      (N : ℝ) * (laguerreScale γ N)⁻¹ * (R * (1 - Real.cos (τ / (R * laguerreScale γ N)))) := by
  have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
  have hσN_pos : 0 < laguerreScale γ N :=
    mul_pos hσ_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hθ_le : |τ / (R * laguerreScale γ N)| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (mul_pos hR0 hσN_pos), div_le_iff₀ (mul_pos hR0 hσN_pos)]; linarith
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq hθ_le) hR0.le)
    (by positivity : 0 ≤ (N : ℝ) * (laguerreScale γ N)⁻¹)
  rw [show (N : ℝ) * (laguerreScale γ N)⁻¹ *
      (R * (2 / Real.pi ^ 2 * (τ / (R * laguerreScale γ N)) ^ 2)) =
      2 / (Real.pi ^ 2 * johanssonScale γ ^ 3 * R) * τ ^ 2 by
    rw [div_pow, mul_pow]; field_simp [hR0.ne', hσN_pos.ne', Real.pi_ne_zero, hσ_pos.ne']
    rw [laguerreScale_cube (γ := γ) N]; ring] at h1
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_of_le_one_right (by positivity) hR1.le)) (sq_nonneg τ)).trans h1

private lemma shift_linear_term_le {σN R x0 s u : ℝ} (hσN : 0 < σN) (hR : 0 < R) (hx0 : 0 ≤ x0)
    (hu : s - 1 ≤ u) : -(σN * u * (σN⁻¹ + R * x0)) ≤ -u + (|s| + 1) * σN * (R * x0) := by
  linear_combination mul_le_mul_of_nonneg_right (by linarith [neg_abs_le s] : -u ≤ |s| + 1)
    (by positivity : 0 ≤ σN * (R * x0)) - u * mul_inv_cancel₀ hσN.ne'

private lemma norm_exp_pow_ratio_eq {θ a b : ℝ} {z w : ℂ} {p q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) (ζ : ℂ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp ζ *
        ((z / (a : ℂ)) ^ p / (w / (b : ℂ)) ^ q)‖ =
      Real.exp (ζ.re + (p : ℝ) * Real.log (‖z‖ / a) - (q : ℝ) * Real.log (‖w‖ / b)) := by
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_exp,
    norm_div, norm_pow, norm_pow, norm_div, norm_div,
    Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_real, Real.norm_of_nonneg hb.le,
    Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (div_pos hz ha), Real.exp_log (div_pos hw hb), div_pow, div_pow, mul_div_assoc]

private lemma saddle_shift_const_bound {γ : ℝ} (hγ : 1 ≤ γ) {M N : ℕ} (hN : 0 < N)
    {B : ℝ} (hM_bd : |(M : ℝ) - γ * (N : ℝ)| ≤ B)
    (hε : (laguerreScale γ N)⁻¹ ≤ (1 - saddlePt γ) / 2) :
    let ε := (laguerreScale γ N)⁻¹
    let C0 := 1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
      johanssonScale γ ^ 3 + B
    (N : ℝ) * (-johanssonMean γ * ε + γ * Real.log (1 + ε / saddlePt γ) -
        Real.log (1 - ε / (1 - saddlePt γ))) +
      ((M : ℝ) - γ * (N : ℝ)) * Real.log (1 + ε / saddlePt γ) ≤ C0 ∧
    (N : ℝ) * (-johanssonMean γ * ε + Real.log (1 + ε / (1 - saddlePt γ)) -
        γ * Real.log (1 - ε / saddlePt γ)) -
      ((M : ℝ) - γ * (N : ℝ)) * Real.log (1 - ε / saddlePt γ) ≤ C0 := by
  intro ε C0
  have hzc_pos := saddlePt_pos hγ; have h1zc_pos := one_sub_saddlePt_pos hγ
  have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
  have h1zc_le := one_sub_saddlePt_le_saddlePt hγ
  have hε_pos : 0 < ε := inv_pos.mpr (mul_pos hσ_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _))
  have ht1 : ε / saddlePt γ ≤ 1 / 2 := (div_le_iff₀ hzc_pos).mpr (by linarith)
  have ht2 : ε / (1 - saddlePt γ) ≤ 1 / 2 := (div_le_iff₀ h1zc_pos).mpr (by linarith)
  have hNε3 : (N : ℝ) * ε ^ 3 = (johanssonScale γ ^ 3)⁻¹ := by
    dsimp only [ε]; rw [inv_pow, laguerreScale_cube (γ := γ) N]
    field_simp [hσ_pos.ne', Nat.cast_ne_zero.mpr hN.ne']
  obtain ⟨_, _, h_lin, h_quad, h_cub⟩ := saddle_identities hγ
  have h_core : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      (N : ℝ) * (-johanssonMean γ * ε +
        sgn * (γ * Real.log (1 + sgn * (ε / saddlePt γ)) -
          Real.log (1 - sgn * (ε / (1 - saddlePt γ))))) ≤
        1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
          johanssonScale γ ^ 3 := fun sgn hsgn ↦ by
    set a1 := sgn * (ε / saddlePt γ); set a2 := -sgn * (ε / (1 - saddlePt γ))
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have ha1_abs : |a1| = ε / saddlePt γ := by
      rw [abs_mul, habs_sgn, one_mul, abs_of_pos (div_pos hε_pos hzc_pos)]
    have ha2_abs : |a2| = ε / (1 - saddlePt γ) := by
      rw [abs_mul, abs_neg, habs_sgn, one_mul, abs_of_pos (div_pos hε_pos h1zc_pos)]
    have hq4 : ∀ t : ℝ, |t| ≤ 1 / 2 → t ^ 4 / 2 ≤ |t| ^ 3 / 4 := fun t ht ↦ by
      rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
        pow_succ]; nlinarith [pow_nonneg (abs_nonneg t) 3]
    have hpoly : -johanssonMean γ * ε +
        sgn * (γ * (a1 - a1 ^ 2 / 2 + a1 ^ 3 / 3) - (a2 - a2 ^ 2 / 2 + a2 ^ 3 / 3)) =
        johanssonScale γ ^ 3 / 3 * ε ^ 3 := by
      have halg : -johanssonMean γ * ε +
          sgn * (γ * (a1 - a1 ^ 2 / 2 + a1 ^ 3 / 3) - (a2 - a2 ^ 2 / 2 + a2 ^ 3 / 3)) =
          (-johanssonMean γ + γ / saddlePt γ + 1 / (1 - saddlePt γ)) * ε +
          sgn * (-γ / (2 * saddlePt γ ^ 2) + 1 / (2 * (1 - saddlePt γ) ^ 2)) * ε ^ 2 +
          (γ / (3 * saddlePt γ ^ 3) + 1 / (3 * (1 - saddlePt γ) ^ 3)) * ε ^ 3 := by
        dsimp only [a1, a2]
        rcases hsgn with rfl | rfl <;> field_simp [hzc_pos.ne', h1zc_pos.ne'] <;> ring
      rw [halg, h_lin, h_quad, h_cub]; ring
    have hrem : |sgn * (γ * (Real.log (1 + a1) - (a1 - a1 ^ 2 / 2 + a1 ^ 3 / 3)) -
        (Real.log (1 + a2) - (a2 - a2 ^ 2 / 2 + a2 ^ 3 / 3)))| ≤
        (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) * ε ^ 3 := by
      rw [abs_mul, habs_sgn, one_mul]; refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ γ)]
      have h1 := mul_le_mul_of_nonneg_left
        ((abs_log_one_add_sub_cubic_le (by rw [ha1_abs]; exact ht1)).trans
          (hq4 a1 (by rw [ha1_abs]; exact ht1))) (by linarith : 0 ≤ γ)
      have h2 := (abs_log_one_add_sub_cubic_le (by rw [ha2_abs]; exact ht2)).trans
        (hq4 a2 (by rw [ha2_abs]; exact ht2))
      rw [ha1_abs] at h1; rw [ha2_abs] at h2
      exact (add_le_add h1 h2).trans_eq (by
        simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]; ring)
    have hsub : -johanssonMean γ * ε + sgn * (γ * Real.log (1 + sgn * (ε / saddlePt γ)) -
          Real.log (1 - sgn * (ε / (1 - saddlePt γ)))) ≤
        (johanssonScale γ ^ 3 / 3 +
          (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3))) * ε ^ 3 := by
      rw [show 1 - sgn * (ε / (1 - saddlePt γ)) = 1 + a2 by dsimp only [a2]; ring]
      linarith [(le_abs_self _).trans hrem, hpoly]
    exact (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N)).trans_eq (by
      rw [mul_left_comm, hNε3]; field_simp [pow_ne_zero 3 hσ_pos.ne'])
  have hB_abs : ∀ t : ℝ, |t| ≤ 1 / 2 → |((M : ℝ) - γ * (N : ℝ)) * Real.log (1 + t)| ≤ B := by
    intro t ht; rw [abs_mul]
    exact (mul_le_mul hM_bd ((abs_log_one_add_le_two_mul_abs ht).trans (by linarith))
      (abs_nonneg _) ((abs_nonneg _).trans hM_bd)).trans_eq (mul_one B)
  have ht1_abs : |ε / saddlePt γ| ≤ 1 / 2 := by rw [abs_of_pos (div_pos hε_pos hzc_pos)]; exact ht1
  refine ⟨?_, ?_⟩
  · have hA := h_core 1 (Or.inl rfl); simp only [one_mul, ← add_sub_assoc] at hA
    dsimp only [C0]; linarith [(le_abs_self _).trans (hB_abs _ ht1_abs)]
  · have hB := h_core (-1) (Or.inr rfl)
    rw [show 1 + -1 * (ε / saddlePt γ) = 1 - ε / saddlePt γ by ring,
      show 1 - -1 * (ε / (1 - saddlePt γ)) = 1 + ε / (1 - saddlePt γ) by ring,
      show (N : ℝ) * (-johanssonMean γ * ε + -1 * (γ * Real.log (1 - ε / saddlePt γ) -
          Real.log (1 + ε / (1 - saddlePt γ)))) =
        (N : ℝ) * (-johanssonMean γ * ε + Real.log (1 + ε / (1 - saddlePt γ)) -
          γ * Real.log (1 - ε / saddlePt γ)) by ring] at hB
    have hb := (neg_le_abs _).trans (hB_abs (-(ε / saddlePt γ)) (by rwa [abs_neg]))
    rw [← sub_eq_add_neg] at hb; dsimp only [C0]; linarith

private lemma norm_rescaledAIntegrand_le {γ : ℝ} (hγ : 1 ≤ γ) {M N : ℕ} (hN : 0 < N)
    {B s : ℝ} (hM_bd : |(M : ℝ) - γ * (N : ℝ)| ≤ B)
    (hε : (laguerreScale γ N)⁻¹ ≤ (1 - saddlePt γ) / 2)
    (habs : B / saddlePt γ ^ 2 + (|s| + 1) * laguerreScale γ N ≤
      (N : ℝ) * (laguerreScale γ N)⁻¹ * (γ / saddlePt γ))
    {u : ℝ} (hu : s - 1 ≤ u) (τ : ℝ) :
    ‖rescaledAIntegrand γ M N u τ‖ ≤
      Real.exp (1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
        johanssonScale γ ^ 3 + B) * Real.exp (-u) *
      Real.exp (-(2 * γ / (Real.pi ^ 2 * saddlePt γ * johanssonScale γ ^ 3)) * τ ^ 2) := by
  dsimp only [rescaledAIntegrand]; rw [Set.indicator_apply]; split_ifs with hτ
  · set R := radiusA γ N; set σN := laguerreScale γ N; set ε := σN⁻¹; set θ := τ / (R * σN)
    set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)); set x0 := 1 - Real.cos θ
    have hzc_pos := saddlePt_pos hγ; have h1zc_pos := one_sub_saddlePt_pos hγ
    have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
    have hσN_pos : 0 < σN := mul_pos hσ_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
    have hε_pos : 0 < ε := inv_pos.mpr hσN_pos
    have hR_pos : 0 < R := by dsimp only [R, radiusA]; linarith
    have hR_lt1 : R < 1 := by dsimp only [R, radiusA]; linarith [hzc_pos, hε_pos]
    have hx0_nn : 0 ≤ x0 := by linarith [Real.cos_le_one θ]
    obtain ⟨hwnorm_pos, hlogw⟩ := log_one_sub_radius_split hzc_pos hε_pos hR_pos
      (by dsimp only [R, radiusA, ε]; ring)
    change Real.log (‖1 - z‖ / saddlePt γ) = _ at hlogw
    have hznorm : ‖z‖ = R := by simp [z, abs_of_pos hR_pos]
    have hre_p : (-((johanssonMean γ * (N : ℝ) + σN * u : ℝ) : ℂ) *
        ((1 - z) - (saddlePt γ : ℂ))).re =
        -(johanssonMean γ * (N : ℝ) + σN * u) * (ε + R * x0) := by
      have hzre : z.re = R * Real.cos θ := by
        dsimp only [z]; rw [mul_comm Complex.I (θ : ℂ)]; simp [Complex.exp_ofReal_mul_I_re]
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero, Complex.sub_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, hzre]; dsimp only [R, radiusA, ε, x0]; ring
    rw [norm_exp_pow_ratio_eq hzc_pos h1zc_pos hwnorm_pos (by rwa [hznorm]), hre_p, hznorm,
      ← Real.exp_add, ← Real.exp_add, hlogw,
      show Real.log (R / (1 - saddlePt γ)) = Real.log (1 - ε / (1 - saddlePt γ)) by
        congr 1; change ((1 - saddlePt γ) - ε) / (1 - saddlePt γ) = 1 - ε / (1 - saddlePt γ)
        field_simp [h1zc_pos.ne']]
    refine Real.exp_le_exp.mpr ?_
    have hconst := (saddle_shift_const_bound hγ hN hM_bd hε).1
    have hdecay := mul_le_mul_of_nonneg_left
      (steepest_log_decay_core (by linarith : 0 < γ) hzc_pos hε_pos hR_pos hx0_nn
        (by linarith [h1zc_pos]) (saddle_identities hγ).1) (Nat.cast_nonneg N)
    have herr_B : ((M : ℝ) - γ * (N : ℝ)) *
        ((1 / 2) * Real.log (1 + 2 * R * x0 / (saddlePt γ + ε) ^ 2)) ≤
        (B / saddlePt γ ^ 2) * (R * x0) := by
      have hlog_nn : 0 ≤ Real.log (1 + 2 * R * x0 / (saddlePt γ + ε) ^ 2) :=
        Real.log_nonneg (by linarith [show 0 ≤ 2 * R * x0 / (saddlePt γ + ε) ^ 2 by positivity])
      have hlin := Real.log_le_sub_one_of_pos (by positivity :
        0 < 1 + 2 * R * x0 / (saddlePt γ + ε) ^ 2)
      have hdiv := div_le_div_of_nonneg_left (mul_nonneg hR_pos.le hx0_nn)
        (sq_pos_of_pos hzc_pos) (by nlinarith : saddlePt γ ^ 2 ≤ (saddlePt γ + ε) ^ 2)
      have hhalf : (1 / 2) * Real.log (1 + 2 * R * x0 / (saddlePt γ + ε) ^ 2) ≤
          R * x0 / saddlePt γ ^ 2 := by
        linarith [show (1 / 2 : ℝ) * (2 * R * x0 / (saddlePt γ + ε) ^ 2) =
          R * x0 / (saddlePt γ + ε) ^ 2 by ring]
      exact ((mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (mul_le_mul hM_bd hhalf (by linarith) ((abs_nonneg _).trans hM_bd))).trans_eq (by ring)
    have herr_u := shift_linear_term_le hσN_pos hR_pos hx0_nn hu
    have hgauss := mul_le_mul_of_nonneg_right (gauss_lower_of_cos (τ := τ) hγ hN hR_pos hR_lt1
      (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
      (div_nonneg (by linarith : 0 ≤ γ) hzc_pos.le)
    have habs_mul := mul_le_mul_of_nonneg_right habs (mul_nonneg hR_pos.le hx0_nn)
    dsimp only [x0] at hdecay herr_B herr_u habs_mul ⊢
    linarith [show 2 / (Real.pi ^ 2 * johanssonScale γ ^ 3) * τ ^ 2 * (γ / saddlePt γ) =
        2 * γ / (Real.pi ^ 2 * saddlePt γ * johanssonScale γ ^ 3) * τ ^ 2 by
          field_simp [Real.pi_ne_zero, hzc_pos.ne', hσ_pos.ne'],
      show (N : ℝ) * ε * (R * (1 - Real.cos θ)) * (γ / saddlePt γ) =
        (N : ℝ) * ε * (γ / saddlePt γ) * (R * (1 - Real.cos θ)) by ring,
      show (N : ℝ) * (-(2 * γ / saddlePt γ) * ε * (R * (1 - Real.cos θ))) =
        -2 * ((N : ℝ) * ε * (γ / saddlePt γ) * (R * (1 - Real.cos θ))) by ring,
      show -(johanssonMean γ * (N : ℝ) + σN * u) * (ε + R * (1 - Real.cos θ)) +
          (M : ℝ) * (Real.log (1 + ε / saddlePt γ) +
            (1 / 2) * Real.log (1 + 2 * R * (1 - Real.cos θ) / (saddlePt γ + ε) ^ 2)) -
          (N : ℝ) * Real.log (1 - ε / (1 - saddlePt γ)) =
        ((N : ℝ) * (-johanssonMean γ * ε + γ * Real.log (1 + ε / saddlePt γ) -
            Real.log (1 - ε / (1 - saddlePt γ))) +
          ((M : ℝ) - γ * (N : ℝ)) * Real.log (1 + ε / saddlePt γ)) +
        (N : ℝ) * (-johanssonMean γ * (R * (1 - Real.cos θ)) +
          γ * ((1 / 2) * Real.log (1 + 2 * R * (1 - Real.cos θ) / (saddlePt γ + ε) ^ 2))) +
        ((M : ℝ) - γ * (N : ℝ)) *
          ((1 / 2) * Real.log (1 + 2 * R * (1 - Real.cos θ) / (saddlePt γ + ε) ^ 2)) -
        σN * u * (ε + R * (1 - Real.cos θ)) by ring]
  · rw [norm_zero]; positivity

private lemma norm_rescaledBIntegrand_le {γ : ℝ} (hγ : 1 ≤ γ) {M N : ℕ} (hN : 0 < N)
    {B s : ℝ} (hM_bd : |(M : ℝ) - γ * (N : ℝ)| ≤ B)
    (hε : (laguerreScale γ N)⁻¹ ≤ (1 - saddlePt γ) / 2)
    (habs : (|s| + 1) * laguerreScale γ N ≤ (N : ℝ) * (laguerreScale γ N)⁻¹ / (1 - saddlePt γ))
    {v : ℝ} (hv : s - 1 ≤ v) (τ : ℝ) :
    ‖rescaledBIntegrand γ M N v τ‖ ≤
      Real.exp (1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
        johanssonScale γ ^ 3 + B) * Real.exp (-v) *
      Real.exp (-(2 / (Real.pi ^ 2 * (1 - saddlePt γ) * johanssonScale γ ^ 3)) * τ ^ 2) := by
  dsimp only [rescaledBIntegrand]; rw [Set.indicator_apply]; split_ifs with hτ
  · set r := radiusB γ N; set σN := laguerreScale γ N; set ε := σN⁻¹; set θ := τ / (r * σN)
    set uc : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)); set x0 := 1 - Real.cos θ
    have hzc_pos := saddlePt_pos hγ; have h1zc_pos := one_sub_saddlePt_pos hγ
    have h1zc_le := one_sub_saddlePt_le_saddlePt hγ
    have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
    have hσN_pos : 0 < σN := mul_pos hσ_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
    have hε_pos : 0 < ε := inv_pos.mpr hσN_pos
    have hr_pos : 0 < r := by dsimp only [r, radiusB]; linarith
    have hr_lt1 : r < 1 := by dsimp only [r, radiusB]; linarith [h1zc_pos, hε_pos]
    have hx0_nn : 0 ≤ x0 := by linarith [Real.cos_le_one θ]
    obtain ⟨h1unorm_pos, hlog1u⟩ := log_one_sub_radius_split h1zc_pos hε_pos hr_pos
      (by dsimp only [r, radiusB, ε]; ring)
    change Real.log (‖1 - uc‖ / (1 - saddlePt γ)) = _ at hlog1u
    have hunorm : ‖uc‖ = r := by simp [uc, abs_of_pos hr_pos]
    have hre_p : (((johanssonMean γ * (N : ℝ) + σN * v : ℝ) : ℂ) * (uc - (saddlePt γ : ℂ))).re =
        -(johanssonMean γ * (N : ℝ) + σN * v) * (ε + r * x0) := by
      have hure : uc.re = r * Real.cos θ := by
        dsimp only [uc]; rw [mul_comm Complex.I (θ : ℂ)]; simp [Complex.exp_ofReal_mul_I_re]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.ofReal_re, hure]; dsimp only [r, radiusB, ε, x0]; ring
    rw [norm_exp_pow_ratio_eq h1zc_pos hzc_pos h1unorm_pos (by rwa [hunorm]), hre_p, hunorm,
      ← Real.exp_add, ← Real.exp_add, hlog1u,
      show Real.log (r / saddlePt γ) = Real.log (1 - ε / saddlePt γ) by
        congr 1; change (saddlePt γ - ε) / saddlePt γ = 1 - ε / saddlePt γ
        field_simp [hzc_pos.ne']]
    refine Real.exp_le_exp.mpr ?_
    have hconst := (saddle_shift_const_bound hγ hN hM_bd hε).2
    have hdecay := mul_le_mul_of_nonneg_left
      (steepest_log_decay_core zero_lt_one h1zc_pos hε_pos hr_pos hx0_nn
        (by linarith [hzc_pos]) (saddle_identities hγ).2.1) (Nat.cast_nonneg N)
    simp only [one_mul] at hdecay
    have herr_v := shift_linear_term_le hσN_pos hr_pos hx0_nn hv
    have hgauss := mul_le_mul_of_nonneg_right (gauss_lower_of_cos (τ := τ) hγ hN hr_pos hr_lt1
      (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) (inv_nonneg.mpr h1zc_pos.le)
    have habs_mul := mul_le_mul_of_nonneg_right habs (mul_nonneg hr_pos.le hx0_nn)
    dsimp only [x0] at hdecay herr_v habs_mul ⊢
    linarith [show 2 / (Real.pi ^ 2 * johanssonScale γ ^ 3) * τ ^ 2 * (1 - saddlePt γ)⁻¹ =
        2 / (Real.pi ^ 2 * (1 - saddlePt γ) * johanssonScale γ ^ 3) * τ ^ 2 by
          field_simp [Real.pi_ne_zero, h1zc_pos.ne', hσ_pos.ne'],
      show (N : ℝ) * ε * (r * (1 - Real.cos θ)) * (1 - saddlePt γ)⁻¹ =
        (N : ℝ) * ε / (1 - saddlePt γ) * (r * (1 - Real.cos θ)) by ring,
      show (N : ℝ) * (-(2 * 1 / (1 - saddlePt γ)) * ε * (r * (1 - Real.cos θ))) =
        -2 * ((N : ℝ) * ε / (1 - saddlePt γ) * (r * (1 - Real.cos θ))) by ring,
      show -(johanssonMean γ * (N : ℝ) + σN * v) * (ε + r * (1 - Real.cos θ)) +
          (N : ℝ) * (Real.log (1 + ε / (1 - saddlePt γ)) +
            (1 / 2) * Real.log (1 + 2 * r * (1 - Real.cos θ) / (1 - saddlePt γ + ε) ^ 2)) -
          (M : ℝ) * Real.log (1 - ε / saddlePt γ) =
        ((N : ℝ) * (-johanssonMean γ * ε + Real.log (1 + ε / (1 - saddlePt γ)) -
            γ * Real.log (1 - ε / saddlePt γ)) -
          ((M : ℝ) - γ * (N : ℝ)) * Real.log (1 - ε / saddlePt γ)) +
        (N : ℝ) * (-johanssonMean γ * (r * (1 - Real.cos θ)) +
          (1 / 2) * Real.log (1 + 2 * r * (1 - Real.cos θ) / (1 - saddlePt γ + ε) ^ 2)) -
        σN * v * (ε + r * (1 - Real.cos θ)) by ring]
  · rw [norm_zero]; positivity

private lemma eventually_steepest_hypotheses {γ : ℝ} (hγ : 1 ≤ γ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (B s : ℝ) :
    ∀ᶠ k in atTop,
      0 < N k ∧ 0 < laguerreScale γ (N k) ∧
      (laguerreScale γ (N k))⁻¹ ≤ (1 - saddlePt γ) / 2 ∧
      0 < radiusA γ (N k) ∧ 0 < radiusB γ (N k) ∧ radiusA γ (N k) + radiusB γ (N k) < 1 ∧
      B / saddlePt γ ^ 2 + (|s| + 1) * laguerreScale γ (N k) ≤
        (N k : ℝ) * (laguerreScale γ (N k))⁻¹ * (γ / saddlePt γ) ∧
      (|s| + 1) * laguerreScale γ (N k) ≤
        (N k : ℝ) * (laguerreScale γ (N k))⁻¹ / (1 - saddlePt γ) := by
  have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
  have hσ_atTop := tendsto_laguerreScale_atTop hγ hN
  have hNσ_eq : ∀ k, 0 < laguerreScale γ (N k) →
      (N k : ℝ) * (laguerreScale γ (N k))⁻¹ =
        laguerreScale γ (N k) ^ 2 / johanssonScale γ ^ 3 := fun k hσk ↦ by
    have hcube := laguerreScale_cube (γ := γ) (N k)
    field_simp [hσk.ne', hσ_pos.ne']; linear_combination hcube.symm
  have hratioA : Tendsto (fun k ↦ (B / saddlePt γ ^ 2 + (|s| + 1) * laguerreScale γ (N k)) /
      ((N k : ℝ) * (laguerreScale γ (N k))⁻¹)) atTop (nhds 0) := by
    have h12 := (tendsto_const_nhds (x := B / saddlePt γ ^ 2) |>.div_atTop
      (Tendsto.atTop_div_const (pow_pos hσ_pos 3)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hσ_atTop))).add
      (tendsto_const_nhds (x := (|s| + 1) * johanssonScale γ ^ 3) |>.div_atTop hσ_atTop)
    rw [add_zero] at h12
    refine h12.congr' ((hσ_atTop.eventually_gt_atTop 0).mono fun k hσk ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hNσ_eq k hσk, add_div]; congr 1
    field_simp [hσk.ne', hσ_pos.ne']
  have hratioB : Tendsto (fun k ↦ ((|s| + 1) * laguerreScale γ (N k)) /
      ((N k : ℝ) * (laguerreScale γ (N k))⁻¹)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (|s| + 1) * johanssonScale γ ^ 3) |>.div_atTop hσ_atTop).congr'
      ((hσ_atTop.eventually_gt_atTop 0).mono fun k hσk ↦ by
        dsimp only; rw [hNσ_eq k hσk]; field_simp [hσk.ne', hσ_pos.ne'])
  filter_upwards [hN.eventually_gt_atTop 0, hσ_atTop.eventually_ge_atTop (2 / (1 - saddlePt γ)),
    hratioA.eventually (Iio_mem_nhds (div_pos (by linarith : 0 < γ) (saddlePt_pos hγ))),
    hratioB.eventually (Iio_mem_nhds (inv_pos.mpr (one_sub_saddlePt_pos hγ)))] with k
    hNk hσ_ge hA hB
  have h1zc_pos := one_sub_saddlePt_pos hγ; have h1zc_le := one_sub_saddlePt_le_saddlePt hγ
  have hσk : 0 < laguerreScale γ (N k) := lt_of_lt_of_le (by positivity) hσ_ge
  have hε : (laguerreScale γ (N k))⁻¹ ≤ (1 - saddlePt γ) / 2 := by
    rw [inv_le_comm₀ hσk (by positivity), inv_div]; exact hσ_ge
  have hNε_pos : 0 < (N k : ℝ) * (laguerreScale γ (N k))⁻¹ :=
    mul_pos (Nat.cast_pos.mpr hNk) (inv_pos.mpr hσk)
  exact ⟨hNk, hσk, hε, by dsimp only [radiusA]; linarith, by dsimp only [radiusB]; linarith,
    by dsimp only [radiusA, radiusB]; linarith [inv_pos.mpr hσk],
    by have := (div_lt_iff₀ hNε_pos).mp hA; linarith,
    by have := (div_lt_iff₀ hNε_pos).mp hB; rw [div_eq_mul_inv]; linarith⟩

private lemma rescaledAB_uniform_bounds {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {B : ℝ} (hM_bd : ∀ k, |(M k : ℝ) - γ * (N k : ℝ)| ≤ B) (s : ℝ) :
    ∃ C > 0, ∀ᶠ k in atTop,
      (∀ u ≥ s - 1, |rescaledA γ (M k) (N k) u| ≤ C * Real.exp (-u)) ∧
      (∀ v ≥ s - 1, |rescaledB γ (M k) (N k) v| ≤ C * Real.exp (-v)) := by
  let C0 : ℝ := Real.exp (1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
    johanssonScale γ ^ 3 + B)
  let cA : ℝ := 2 * γ / (Real.pi ^ 2 * saddlePt γ * johanssonScale γ ^ 3)
  let cB : ℝ := 2 / (Real.pi ^ 2 * (1 - saddlePt γ) * johanssonScale γ ^ 3)
  have hzc_pos := saddlePt_pos hγ; have h1zc_pos := one_sub_saddlePt_pos hγ
  have hσ_pos := johanssonScale_pos (by linarith : 0 < γ)
  have hcA : 0 < cA := by dsimp only [cA]; positivity
  have hcB : 0 < cB := by dsimp only [cB]; positivity
  let CA : ℝ := (2 * Real.pi)⁻¹ * C0 * ∫ τ : ℝ, Real.exp (-cA * τ ^ 2)
  let CB : ℝ := (2 * Real.pi)⁻¹ * C0 * ∫ τ : ℝ, Real.exp (-cB * τ ^ 2)
  have hstep_int : ∀ (f : ℝ → ℂ) (x c : ℝ), 0 < c →
      (∀ τ, ‖f τ‖ ≤ C0 * Real.exp (-x) * Real.exp (-c * τ ^ 2)) →
      |((2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, f τ).re| ≤
        ((2 * Real.pi)⁻¹ * C0 * ∫ τ : ℝ, Real.exp (-c * τ ^ 2)) * Real.exp (-x) :=
    fun f x c hc hbd ↦ (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
        ((integrable_exp_neg_mul_sq hc).const_mul _) (Eventually.of_forall hbd))
        (by positivity)).trans_eq (by rw [integral_const_mul]; ring)
  refine ⟨max CA CB, lt_of_lt_of_le
    (by dsimp only [CA, C0]; rw [integral_gaussian cA]; positivity) (le_max_left _ _), ?_⟩
  filter_upwards [eventually_steepest_hypotheses hγ hN B s] with k
    ⟨hNk, hσk, hε, hR, hr, _, habsA, habsB⟩
  exact ⟨fun u hu ↦ by
      rw [rescaledA_eq_re_integral hγ hR hσk u]
      exact (hstep_int _ u cA hcA (norm_rescaledAIntegrand_le hγ hNk (hM_bd k) hε habsA hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    fun v hv ↦ by
      rw [rescaledB_eq_re_integral hγ hr hσk v]
      exact (hstep_int _ v cB hcB (norm_rescaledBIntegrand_le hγ hNk (hM_bd k) hε habsB hv)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

private lemma continuous_circle_ratio {R L a b : ℝ} (hR : R ≠ 0) (hb : b ≠ 0) (c1 c2 : ℂ)
    (p q : ℕ) :
    Continuous (fun t : ℝ ↦
      let θ : ℝ := t / L
      let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (c1 * (c2 + z)) *
        (((1 - z) / (a : ℂ)) ^ p / (z / (b : ℂ)) ^ q)) := by
  have hθ : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * ((t / L : ℝ) : ℂ)) := by fun_prop
  have hz : Continuous fun t : ℝ ↦ (R : ℂ) * Complex.exp (Complex.I * ((t / L : ℝ) : ℂ)) :=
    continuous_const.mul hθ
  exact (hθ.mul ((continuous_const.mul (continuous_const.add hz)).cexp)).mul
    ((((continuous_const.sub hz).div_const _).pow p).div ((hz.div_const _).pow q) fun _ ↦
      pow_ne_zero q (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR)
        (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hb)))

private lemma tendsto_re_circle_to_airyAi {f : ℕ → ℝ → ℂ} {x C0 c : ℝ} (hc : 0 < c)
    (hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (f k) volume)
    (hdom : ∀ᶠ k in atTop, ∀ᵐ τ : ℝ, ‖f k τ‖ ≤ C0 * Real.exp (-c * τ ^ 2))
    (hpt : ∀ τ : ℝ, Tendsto (fun k ↦ f k τ) atTop
      (nhds (Complex.exp (Complex.I * (((τ : ℂ) + Complex.I * (1 : ℝ)) ^ 3 / 3 +
        (x : ℂ) * ((τ : ℂ) + Complex.I * (1 : ℝ))))))) :
    Tendsto (fun k ↦ ((2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, f k τ).re) atTop (nhds (Real.airyAi x)) := by
  rw [show Real.airyAi x = (airyContour 1 (x : ℂ)).re by
    rw [airyContour_ofReal_eq_airyAi zero_lt_one, Complex.ofReal_re], airyContour_def]
  refine Complex.continuous_re.tendsto _ |>.comp (Tendsto.const_mul _ ?_)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (hmeas.and hdom)
  rw [← tendsto_add_atTop_iff_nat k0]
  exact tendsto_integral_of_dominated_convergence (fun τ : ℝ ↦ C0 * Real.exp (-c * τ ^ 2))
    (fun m ↦ (hk0 (m + k0) (Nat.le_add_left k0 m)).1) ((integrable_exp_neg_mul_sq hc).const_mul _)
    (fun m ↦ (hk0 (m + k0) (Nat.le_add_left k0 m)).2)
    (Eventually.of_forall fun τ ↦ (hpt τ).comp (tendsto_add_atTop_nat k0))

private lemma airy_phase_exp_eq (x τ : ℝ) :
    (1 : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((τ : ℂ) + Complex.I)) *
        Complex.exp ((-Complex.I * ((τ : ℂ) + Complex.I)) ^ 3 / 3) =
      Complex.exp (Complex.I * (((τ : ℂ) + Complex.I * (1 : ℝ)) ^ 3 / 3 +
        (x : ℂ) * ((τ : ℂ) + Complex.I * (1 : ℝ)))) ∧
    (1 : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((τ : ℂ) + Complex.I)) *
        (Complex.exp ((Complex.I * ((τ : ℂ) + Complex.I)) ^ 3 / 3))⁻¹ =
      Complex.exp (Complex.I * (((τ : ℂ) + Complex.I * (1 : ℝ)) ^ 3 / 3 +
        (x : ℂ) * ((τ : ℂ) + Complex.I * (1 : ℝ)))) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  exact ⟨by rw [one_mul, ← Complex.exp_add]; congr 1
            rw [mul_pow, neg_pow Complex.I 3, show (-1 : ℂ) ^ 3 = -1 by norm_num, hI3]
            push_cast; ring,
         by rw [one_mul, ← Complex.exp_neg, ← Complex.exp_add]; congr 1
            rw [mul_pow, hI3]; push_cast; ring⟩

private lemma tendsto_airy_lin_exp {σ_seq s_seq : ℕ → ℝ} {δ : ℕ → ℂ} {s u τ : ℝ} {sgn c : ℂ}
    (hs : Tendsto s_seq atTop (nhds s))
    (hσδ : Tendsto (fun k ↦ (σ_seq k : ℂ) * δ k) atTop (nhds (c * ((τ : ℂ) + Complex.I))))
    (hcs : sgn * c = Complex.I) :
    Tendsto (fun k ↦ Complex.exp (sgn * ((σ_seq k * (s_seq k + u) : ℝ) : ℂ) * δ k)) atTop
      (nhds (Complex.exp (Complex.I * ((s + u : ℝ) : ℂ) * ((τ : ℂ) + Complex.I)))) := by
  have harg := (((Complex.continuous_ofReal.tendsto _).comp
    (hs.add_const u)).const_mul sgn).mul hσδ
  rw [show sgn * ((s + u : ℝ) : ℂ) * (c * ((τ : ℂ) + Complex.I)) =
      Complex.I * ((s + u : ℝ) : ℂ) * ((τ : ℂ) + Complex.I) by
    linear_combination ((s + u : ℝ) : ℂ) * ((τ : ℂ) + Complex.I) * hcs] at harg
  exact (Complex.continuous_exp.tendsto _ |>.comp harg).congr fun _ ↦ by
    dsimp only [Function.comp_apply]; congr 1; push_cast; ring

private lemma tendsto_rescaledA_airyAi {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {B : ℝ} (hM_bd : ∀ k, |(M k : ℝ) - γ * (N k : ℝ)| ≤ B)
    {s_seq : ℕ → ℝ} {s : ℝ} (hs : Tendsto s_seq atTop (nhds s)) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun k ↦ rescaledA γ (M k) (N k) (s_seq k + u)) atTop (nhds (Real.airyAi (s + u))) := by
  have hσ_atTop := tendsto_laguerreScale_atTop hγ hN
  have hRσ_atTop : Tendsto (fun k ↦ radiusA γ (N k) * laguerreScale γ (N k)) atTop atTop :=
    Tendsto.pos_mul_atTop (one_sub_saddlePt_pos hγ)
      (by simpa [radiusA] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hσ_atTop))
      hσ_atTop
  have hs_ge : ∀ᶠ k in atTop, s - 1 ≤ s_seq k + u :=
    (hs.eventually (Ioi_mem_nhds (by linarith : s - 1 < s))).mono fun _ hk ↦ by linarith
  have hcA : 0 < 2 * γ / (Real.pi ^ 2 * saddlePt γ * johanssonScale γ ^ 3) := by
    have := saddlePt_pos hγ; have := johanssonScale_pos (by linarith : 0 < γ); positivity
  refine (tendsto_re_circle_to_airyAi
    (C0 := Real.exp (1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
      johanssonScale γ ^ 3 + B) * Real.exp (-(s - 1))) hcA ?_ ?_ ?_).congr'
    ((eventually_steepest_hypotheses hγ hN B s).mono fun _ ⟨_, hσk, _, hR, _⟩ ↦
      (rescaledA_eq_re_integral hγ hR hσk _).symm)
  · filter_upwards [eventually_steepest_hypotheses hγ hN B s] with k ⟨_, _, _, hR, _⟩
    refine ((continuous_circle_ratio (L := radiusA γ (N k) * laguerreScale γ (N k))
      (a := saddlePt γ) (b := 1 - saddlePt γ) hR.ne' (one_sub_saddlePt_pos hγ).ne'
      ((johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + u) : ℝ) : ℂ)
      ((saddlePt γ : ℂ) - 1) (M k) (N k)).congr fun _ ↦ by
      dsimp only; congr 2; congr 1; ring).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [eventually_steepest_hypotheses hγ hN B s, hs_ge] with k
      ⟨hNk, _, hε, _, _, _, habsA, _⟩ hsu
    exact Eventually.of_forall fun τ ↦
      (norm_rescaledAIntegrand_le hγ hNk (hM_bd k) hε habsA hsu τ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le)
  · intro τ
    let θ : ℕ → ℝ := fun k ↦ τ / (radiusA γ (N k) * laguerreScale γ (N k))
    let z : ℕ → ℂ := fun k ↦ (radiusA γ (N k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))
    let δ : ℕ → ℂ := fun k ↦ (1 - z k) - (saddlePt γ : ℂ)
    have hσδ : Tendsto (fun k ↦ (laguerreScale γ (N k) : ℂ) * δ k) atTop
        (nhds (-Complex.I * ((τ : ℂ) + Complex.I))) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub
        (tendsto_mul_cexp_I_div_sub_one hRσ_atTop τ)
      rw [show (1 : ℂ) - Complex.I * (τ : ℂ) = -Complex.I * ((τ : ℂ) + Complex.I) by
        ring_nf; simp [Complex.I_sq]; ring] at h2
      refine h2.congr' ((hσ_atTop.eventually_gt_atTop 0).mono fun k hσk ↦ ?_)
      change (1 : ℂ) - ((radiusA γ (N k) * laguerreScale γ (N k) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ k : ℂ)) - 1) = (laguerreScale γ (N k) : ℂ) * δ k
      dsimp only [δ, z, radiusA]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσk.ne']; ring
    have hprod := ((tendsto_cexp_I_div_one hRσ_atTop τ).mul
      (tendsto_airy_lin_exp (u := u) (sgn := -1) hs hσδ (by ring))).mul
      (tendsto_saddle_cubic_phase hγ hN hM_bd hσδ)
    rw [(airy_phase_exp_eq (s + u) τ).1] at hprod
    refine hprod.congr' ((eventually_mem_Ioc_pi_mul hRσ_atTop τ).mono fun k hk ↦ ?_)
    dsimp only [rescaledAIntegrand]; rw [Set.indicator_of_mem (by simpa [mul_assoc] using hk)]
    have hzc : (saddlePt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (saddlePt_pos hγ).ne'
    have h1zc : ((1 - saddlePt γ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_sub_saddlePt_pos hγ).ne'
    change _ = Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (-((johanssonMean γ * (N k : ℝ) +
      laguerreScale γ (N k) * (s_seq k + u) : ℝ) : ℂ) * δ k) *
      (((1 - z k) / (saddlePt γ : ℂ)) ^ M k / (z k / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N k)
    rw [show (1 - z k) / (saddlePt γ : ℂ) = 1 + δ k / (saddlePt γ : ℂ) by
          dsimp only [δ]; field_simp [hzc]; ring,
        show z k / ((1 - saddlePt γ : ℝ) : ℂ) = 1 - δ k / ((1 - saddlePt γ : ℝ) : ℂ) by
          dsimp only [δ]; push_cast at h1zc ⊢; field_simp [h1zc]; ring,
        show Complex.exp (-((johanssonMean γ * (N k : ℝ) +
            laguerreScale γ (N k) * (s_seq k + u) : ℝ) : ℂ) * δ k) =
          Complex.exp ((-1 : ℂ) * ((laguerreScale γ (N k) * (s_seq k + u) : ℝ) : ℂ) * δ k) *
          Complex.exp (-(johanssonMean γ * (N k : ℝ) : ℂ) * δ k) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private lemma tendsto_rescaledB_airyAi {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {B : ℝ} (hM_bd : ∀ k, |(M k : ℝ) - γ * (N k : ℝ)| ≤ B)
    {s_seq : ℕ → ℝ} {s : ℝ} (hs : Tendsto s_seq atTop (nhds s)) (v : ℝ) (hv : 0 ≤ v) :
    Tendsto (fun k ↦ rescaledB γ (M k) (N k) (s_seq k + v)) atTop (nhds (Real.airyAi (s + v))) := by
  have hσ_atTop := tendsto_laguerreScale_atTop hγ hN
  have hrσ_atTop : Tendsto (fun k ↦ radiusB γ (N k) * laguerreScale γ (N k)) atTop atTop :=
    Tendsto.pos_mul_atTop (saddlePt_pos hγ)
      (by simpa [radiusB] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hσ_atTop))
      hσ_atTop
  have hs_ge : ∀ᶠ k in atTop, s - 1 ≤ s_seq k + v :=
    (hs.eventually (Ioi_mem_nhds (by linarith : s - 1 < s))).mono fun _ hk ↦ by linarith
  have hcB : 0 < 2 / (Real.pi ^ 2 * (1 - saddlePt γ) * johanssonScale γ ^ 3) := by
    have := one_sub_saddlePt_pos hγ; have := johanssonScale_pos (by linarith : 0 < γ); positivity
  refine (tendsto_re_circle_to_airyAi
    (C0 := Real.exp (1 / 3 + (γ / (4 * saddlePt γ ^ 3) + 1 / (4 * (1 - saddlePt γ) ^ 3)) /
      johanssonScale γ ^ 3 + B) * Real.exp (-(s - 1))) hcB ?_ ?_ ?_).congr'
    ((eventually_steepest_hypotheses hγ hN B s).mono fun _ ⟨_, hσk, _, _, hr, _⟩ ↦
      (rescaledB_eq_re_integral hγ hr hσk _).symm)
  · filter_upwards [eventually_steepest_hypotheses hγ hN B s] with k ⟨_, _, _, _, hr, _⟩
    refine ((continuous_circle_ratio (L := radiusB γ (N k) * laguerreScale γ (N k))
      (a := 1 - saddlePt γ) (b := saddlePt γ) hr.ne' (saddlePt_pos hγ).ne'
      ((johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + v) : ℝ) : ℂ)
      (-(saddlePt γ : ℂ)) (N k) (M k)).congr fun _ ↦ by
      dsimp only; congr 2; congr 1; ring).aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [eventually_steepest_hypotheses hγ hN B s, hs_ge] with k
      ⟨hNk, _, hε, _, _, _, _, habsB⟩ hsv
    exact Eventually.of_forall fun τ ↦
      (norm_rescaledBIntegrand_le hγ hNk (hM_bd k) hε habsB hsv τ).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le) (Real.exp_pos _).le)
  · intro τ
    let θ : ℕ → ℝ := fun k ↦ τ / (radiusB γ (N k) * laguerreScale γ (N k))
    let uc : ℕ → ℂ := fun k ↦ (radiusB γ (N k) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))
    let δ : ℕ → ℂ := fun k ↦ uc k - (saddlePt γ : ℂ)
    have hσδ : Tendsto (fun k ↦ (laguerreScale γ (N k) : ℂ) * δ k) atTop
        (nhds (Complex.I * ((τ : ℂ) + Complex.I))) := by
      have h2 := (tendsto_const_nhds (x := (-1 : ℂ))).add
        (tendsto_mul_cexp_I_div_sub_one hrσ_atTop τ)
      rw [show (-1 : ℂ) + Complex.I * (τ : ℂ) = Complex.I * ((τ : ℂ) + Complex.I) by
        ring_nf; simp [Complex.I_sq]; ring] at h2
      refine h2.congr' ((hσ_atTop.eventually_gt_atTop 0).mono fun k hσk ↦ ?_)
      change (-1 : ℂ) + ((radiusB γ (N k) * laguerreScale γ (N k) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (θ k : ℂ)) - 1) = (laguerreScale γ (N k) : ℂ) * δ k
      dsimp only [δ, uc, radiusB]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσk.ne']; ring
    have hprod := ((tendsto_cexp_I_div_one hrσ_atTop τ).mul
      (tendsto_airy_lin_exp (u := v) (sgn := 1) hs hσδ (by ring))).mul
      ((tendsto_saddle_cubic_phase hγ hN hM_bd hσδ).inv₀ (Complex.exp_ne_zero _))
    rw [(airy_phase_exp_eq (s + v) τ).2] at hprod
    refine hprod.congr' ((eventually_mem_Ioc_pi_mul hrσ_atTop τ).mono fun k hk ↦ ?_)
    dsimp only [rescaledBIntegrand]; rw [Set.indicator_of_mem (by simpa [mul_assoc] using hk)]
    have hzc : (saddlePt γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (saddlePt_pos hγ).ne'
    have h1zc : ((1 - saddlePt γ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_sub_saddlePt_pos hγ).ne'
    change _ = Complex.exp (Complex.I * (θ k : ℂ)) * Complex.exp (((johanssonMean γ * (N k : ℝ) +
      laguerreScale γ (N k) * (s_seq k + v) : ℝ) : ℂ) * δ k) *
      (((1 - uc k) / ((1 - saddlePt γ : ℝ) : ℂ)) ^ N k / (uc k / (saddlePt γ : ℂ)) ^ M k)
    rw [show uc k / (saddlePt γ : ℂ) = 1 + δ k / (saddlePt γ : ℂ) by
          dsimp only [δ]; field_simp [hzc]; ring,
        show (1 - uc k) / ((1 - saddlePt γ : ℝ) : ℂ) = 1 - δ k / ((1 - saddlePt γ : ℝ) : ℂ) by
          dsimp only [δ]; push_cast at h1zc ⊢; field_simp [h1zc]; ring,
        mul_inv, inv_div, ← Complex.exp_neg,
        show Complex.exp (((johanssonMean γ * (N k : ℝ) +
            laguerreScale γ (N k) * (s_seq k + v) : ℝ) : ℂ) * δ k) =
          Complex.exp ((1 : ℂ) * ((laguerreScale γ (N k) * (s_seq k + v) : ℝ) : ℂ) * δ k) *
          Complex.exp (-(-(johanssonMean γ * (N k : ℝ) : ℂ) * δ k)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

end ContourAsymptotics

/-! ### 4. Rescaled Kernel Convergence and Tracy–Widom GUE Scaling Limit -/

section MainScalingLimit

private noncomputable def rescaledKernel (γ : ℝ) (M N : ℕ) (u v : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), rescaledA γ M N (u + τ) * rescaledB γ M N (v + τ)

private lemma rescaledKernel_eq_gauge_mul_laguerreConjKernel {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ} (hNM : N ≤ M) (hσ : 0 < laguerreScale γ N)
    (hR : 0 < radiusA γ N) (hr : 0 < radiusB γ N) (hRr : radiusA γ N + radiusB γ N < 1)
    (u v : ℝ) :
    rescaledKernel γ M N u v =
      laguerreScale γ N * Real.exp (saddlePt γ * laguerreScale γ N * (u - v)) *
        laguerreConjKernel N (M - N)
          (johanssonMean γ * (N : ℝ) + laguerreScale γ N * u)
          (johanssonMean γ * (N : ℝ) + laguerreScale γ N * v) := by
  let σN := laguerreScale γ N
  let x := johanssonMean γ * (N : ℝ) + σN * u; let y := johanssonMean γ * (N : ℝ) + σN * v
  have hC_ne : gaugeConst γ M N ≠ 0 :=
    div_ne_zero (pow_ne_zero N (one_sub_saddlePt_pos hγ).ne') (pow_ne_zero M (saddlePt_pos hγ).ne')
  have hpt : ∀ τ : ℝ, rescaledA γ M N (u + τ) * rescaledB γ M N (v + τ) =
      (σN ^ 2 * Real.exp (saddlePt γ * σN * (u - v))) *
        (laguerreCircleA M N (radiusA γ N) (x + σN * τ) *
          laguerreCircleB M N (radiusB γ N) (y + σN * τ)) := fun τ ↦ by
    dsimp only [rescaledA, rescaledB, σN, x, y]
    set X := johanssonMean γ * (N : ℝ) + laguerreScale γ N * u + laguerreScale γ N * τ
    set Y := johanssonMean γ * (N : ℝ) + laguerreScale γ N * v + laguerreScale γ N * τ
    rw [show johanssonMean γ * (N : ℝ) + laguerreScale γ N * (u + τ) = X by dsimp only [X]; ring,
        show johanssonMean γ * (N : ℝ) + laguerreScale γ N * (v + τ) = Y by dsimp only [Y]; ring]
    calc
      _ = laguerreScale γ N ^ 2 * (gaugeConst γ M N * (gaugeConst γ M N)⁻¹) *
          (Real.exp (saddlePt γ * X) * Real.exp (-saddlePt γ * Y)) *
          (laguerreCircleA M N (radiusA γ N) X * laguerreCircleB M N (radiusB γ N) Y) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ hC_ne, ← Real.exp_add, show saddlePt γ * X + -saddlePt γ * Y =
          saddlePt γ * laguerreScale γ N * (u - v) by dsimp only [X, Y]; ring, mul_one]
  dsimp only [rescaledKernel]; simp_rw [hpt, integral_const_mul]
  have hcomp := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ laguerreCircleA M N (radiusA γ N) (x + t) *
      laguerreCircleB M N (radiusB γ N) (y + t)) 0 hσ
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [hcomp, ← mul_assoc, show σN ^ 2 * Real.exp (saddlePt γ * σN * (u - v)) * σN⁻¹ =
    σN * Real.exp (saddlePt γ * σN * (u - v)) by field_simp [hσ.ne']]
  congr 1; have hfac := laguerreConjKernel_eq_integral_circle N (M - N) hR hr hRr x y
  rw [Nat.add_sub_of_le hNM] at hfac; exact hfac.symm

private lemma continuous_laguerreConjKernel (N α : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ laguerreConjKernel N α p.1 p.2) := by
  have hpoly : ∀ n, Continuous (laguerrePoly α n) := fun n ↦ by
    rw [show laguerrePoly α n = fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((Nat.choose (n + α) (n - k) : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) from
      funext fun x ↦ laguerrePoly_def α n x]; fun_prop
  rw [show (fun p : ℝ × ℝ ↦ laguerreConjKernel N α p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range N,
        ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) * p.2 ^ α * Real.exp (-p.1) *
          laguerrePoly α n p.1 * laguerrePoly α n p.2 from
    funext fun p ↦ laguerreConjKernel_def N α p.1 p.2]
  fun_prop

private lemma continuous_rescaledAB (γ : ℝ) (M N : ℕ) :
    Continuous (rescaledA γ M N) ∧ Continuous (rescaledB γ M N) := by
  have hcircle : ∀ (R : ℝ) (a b : ℂ) (p q : ℕ), Continuous (fun x : ℝ ↦
      ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        Complex.exp ((x : ℂ) * (a + b * z)) * (1 - z) ^ p / z ^ q * z).re) := by
    intro R a b p q; refine Complex.continuous_re.comp (continuous_const.mul ?_)
    by_cases hR0 : R = 0
    · simpa [hR0] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
    · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      have hz : Continuous (fun w : ℝ × ℝ ↦
          (R : ℂ) * Complex.exp (Complex.I * (w.2 : ℂ))) := by fun_prop
      exact (((((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_const.add (continuous_const.mul hz))).cexp).mul
        ((continuous_const.sub hz).pow p)).div (hz.pow q)
        (fun _ ↦ pow_ne_zero q (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR0)
          (Complex.exp_ne_zero _)))).mul hz
  have hA : Continuous (laguerreCircleA M N (radiusA γ N)) := by
    refine (hcircle (radiusA γ N) (-1) 1 M N).congr fun ξ ↦ ?_
    rw [laguerreCircleA_def, laguerreCircleAComplex_def]
    simp only [show ∀ z : ℂ, (ξ : ℂ) * (-1 + 1 * z) = -(ξ : ℂ) * (1 - z) by intro z; ring]
  have hB : Continuous (laguerreCircleB M N (radiusB γ N)) := by
    refine (hcircle (radiusB γ N) 0 1 N M).congr fun η ↦ ?_
    rw [laguerreCircleB_def, laguerreCircleBComplex_def]
    simp only [show ∀ z : ℂ, (η : ℂ) * (0 + 1 * z) = (η : ℂ) * z by intro z; ring]
  exact ⟨by
      change Continuous fun u : ℝ ↦ laguerreScale γ N * gaugeConst γ M N *
        Real.exp (saddlePt γ * (johanssonMean γ * (N : ℝ) + laguerreScale γ N * u)) *
        laguerreCircleA M N (radiusA γ N) (johanssonMean γ * (N : ℝ) + laguerreScale γ N * u)
      fun_prop,
    by
      change Continuous fun v : ℝ ↦ laguerreScale γ N * (gaugeConst γ M N)⁻¹ *
        Real.exp (-saddlePt γ * (johanssonMean γ * (N : ℝ) + laguerreScale γ N * v)) *
        laguerreCircleB M N (radiusB γ N) (johanssonMean γ * (N : ℝ) + laguerreScale γ N * v)
      fun_prop⟩

/-- **Airy-Edge Scaling Limit for the Conjugated Laguerre Kernel Fredholm Determinant**:
for every aspect ratio `γ ≥ 1`, sequences `N k ≤ M k` with `N k → ∞` and `|M k - γ N k| ≤ B`,
and threshold sequence `s_seq k → s`, the Fredholm determinant of `laguerreConjKernel (N k)
(M k - N k)` above the Johansson edge `μ(γ) N_k + σ(γ) N_k^{1/3} s_k` converges to the
Tracy–Widom GUE distribution function `tracyWidomGUECdf s`. -/
theorem tendsto_fredholmDet_laguerreConjKernel_tracyWidomGUE
    {γ : ℝ} (hγ : 1 ≤ γ)
    {M N : ℕ → ℕ} (hNM : ∀ k, N k ≤ M k) (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    {B : ℝ} (hM_bd : ∀ k, |(M k : ℝ) - γ * (N k : ℝ)| ≤ B)
    {s_seq : ℕ → ℝ} {s : ℝ} (hs : Filter.Tendsto s_seq Filter.atTop (nhds s)) :
    Filter.Tendsto (fun k : ℕ ↦
      fredholmDet (volume.restrict (Set.Ioi (johanssonMean γ * (N k : ℝ) +
        johanssonScale γ * (N k : ℝ) ^ ((1 : ℝ) / 3) * s_seq k)))
        (laguerreConjKernel (N k) (M k - N k)))
      Filter.atTop (nhds (tracyWidomGUECdf s)) := by
  let K_seq : ℕ → ℝ → ℝ → ℝ := fun k u v ↦
    rescaledKernel γ (M k) (N k) (s_seq k + u) (s_seq k + v)
  let K_Ai : ℝ → ℝ → ℝ := fun u v ↦ (airyKernel ((s + u : ℝ) : ℂ) ((s + v : ℝ) : ℂ)).re
  have htarget : fredholmDet (volume.restrict (Ioi (0 : ℝ))) K_Ai = tracyWidomGUECdf s := by
    rw [← fredholmDet_airyKernel_eq_tracyWidomGUECdf s, fredholmDet_def, fredholmDet_def]
    congr 1; ext n; congr 1; rw [fredholmTerm_affine_Ioi s 1 zero_lt_one]; simp [K_Ai]
  have heq_det : ∀ᶠ k in atTop,
      fredholmDet (volume.restrict (Set.Ioi (johanssonMean γ * (N k : ℝ) +
        johanssonScale γ * (N k : ℝ) ^ ((1 : ℝ) / 3) * s_seq k)))
        (laguerreConjKernel (N k) (M k - N k)) =
      fredholmDet (volume.restrict (Ioi (0 : ℝ))) (K_seq k) := by
    filter_upwards [eventually_steepest_hypotheses hγ hN B s] with k ⟨_, hσk, _, hR, hr, hRr, _, _⟩
    rw [fredholmDet_def, fredholmDet_def]; congr 1; ext n; congr 1
    change fredholmTerm (volume.restrict
        (Ioi (johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * s_seq k)))
        (laguerreConjKernel (N k) (M k - N k)) n = _
    rw [fredholmTerm_affine_Ioi (johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * s_seq k)
      (laguerreScale γ (N k)) hσk,
      ← fredholmTerm_gauge (volume.restrict (Ioi (0 : ℝ))) _
        (fun u ↦ Real.exp (saddlePt γ * laguerreScale γ (N k) * u))
        (fun u ↦ (Real.exp_pos _).ne')]
    congr 1; ext u v; dsimp only [K_seq]
    rw [rescaledKernel_eq_gauge_mul_laguerreConjKernel hγ (hNM k) hσk hR hr hRr, ← Real.exp_sub,
      show saddlePt γ * laguerreScale γ (N k) * u - saddlePt γ * laguerreScale γ (N k) * v =
        saddlePt γ * laguerreScale γ (N k) * ((s_seq k + u) - (s_seq k + v)) by ring,
      show johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * s_seq k +
          laguerreScale γ (N k) * u =
        johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + u) by ring,
      show johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * s_seq k +
          laguerreScale γ (N k) * v =
        johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + v) by ring]; ring
  rw [← htarget]; refine Tendsto.congr' (heq_det.mono fun _ h ↦ h.symm) ?_
  obtain ⟨C, hC_pos, hAB_bd⟩ := rescaledAB_uniform_bounds hγ hN hM_bd s
  have hs_ge : ∀ᶠ k in atTop, s - 1 ≤ s_seq k :=
    (hs.eventually (Ioi_mem_nhds (by linarith : s - 1 < s))).mono fun _ h ↦ h.le
  let C_ker : ℝ := C ^ 2 * Real.exp (-2 * (s - 1)) / 2
  have hprod_bd : ∀ᶠ k in atTop, ∀ u ≥ 0, ∀ v ≥ 0, ∀ τ > 0,
      |rescaledA γ (M k) (N k) (s_seq k + u + τ) * rescaledB γ (M k) (N k) (s_seq k + v + τ)| ≤
        C ^ 2 * Real.exp (-2 * (s - 1)) * Real.exp (-u - v) * Real.exp (-2 * τ) := by
    filter_upwards [hAB_bd, hs_ge] with k ⟨hA_bd, hB_bd⟩ hsk u hu v hv τ hτ
    rw [abs_mul]
    calc
      _ ≤ (C * Real.exp (-(s_seq k + u + τ))) * (C * Real.exp (-(s_seq k + v + τ))) :=
        mul_le_mul (hA_bd _ (by linarith)) (hB_bd _ (by linarith)) (abs_nonneg _) (by positivity)
      _ = C ^ 2 * Real.exp (-2 * s_seq k) * Real.exp (-u - v) * Real.exp (-2 * τ) := by
        rw [mul_mul_mul_comm, ← sq, ← Real.exp_add,
          show -(s_seq k + u + τ) + -(s_seq k + v + τ) = (-2 * s_seq k) + (-u - v) + (-2 * τ) by
            ring, Real.exp_add, Real.exp_add]; ring
      _ ≤ C ^ 2 * Real.exp (-2 * (s - 1)) * Real.exp (-u - v) * Real.exp (-2 * τ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg C)) (Real.exp_pos _).le)
          (Real.exp_pos _).le
  have hK_cont : ∀ᶠ k in atTop, Continuous (Function.uncurry (K_seq k)) := by
    filter_upwards [eventually_steepest_hypotheses hγ hN B s] with k ⟨_, hσk, _, hR, hr, hRr, _, _⟩
    rw [show Function.uncurry (K_seq k) = fun p : ℝ × ℝ ↦
        laguerreScale γ (N k) *
          Real.exp (saddlePt γ * laguerreScale γ (N k) * ((s_seq k + p.1) - (s_seq k + p.2))) *
          laguerreConjKernel (N k) (M k - N k)
            (johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + p.1))
            (johanssonMean γ * (N k : ℝ) + laguerreScale γ (N k) * (s_seq k + p.2)) from
      funext fun p ↦ rescaledKernel_eq_gauge_mul_laguerreConjKernel hγ (hNM k) hσk hR hr hRr _ _]
    exact (continuous_const.mul (by fun_prop)).mul
      ((continuous_laguerreConjKernel (N k) (M k - N k)).comp
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).prodMk (by fun_prop)))
  have hK_bd : ∀ᶠ k in atTop, ∀ u ≥ 0, ∀ v ≥ 0, |K_seq k u v| ≤ C_ker * Real.exp (-u - v) := by
    filter_upwards [hprod_bd] with k hbd u hu v hv
    dsimp only [K_seq, rescaledKernel]; rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)
      0).const_mul (C ^ 2 * Real.exp (-2 * (s - 1)) * Real.exp (-u - v)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
        rw [Real.norm_eq_abs]; exact hbd u hu v hv τ hτ)).trans_eq (by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
      dsimp only [C_ker]; simp; ring)
  have hK_lim : ∀ u > 0, ∀ v > 0, Tendsto (fun k ↦ K_seq k u v) atTop (nhds (K_Ai u v)) := by
    intro u hu v hv
    dsimp only [K_seq, rescaledKernel, K_Ai]; rw [re_airyKernel_ofReal_eq_integral]
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp hprod_bd
    rw [← tendsto_add_atTop_iff_nat k0]
    exact tendsto_integral_of_dominated_convergence
      (fun τ : ℝ ↦ (C ^ 2 * Real.exp (-2 * (s - 1)) * Real.exp (-u - v)) * Real.exp (-2 * τ))
      (fun m ↦ (((continuous_rescaledAB γ (M (m + k0)) (N (m + k0))).1.comp
          (continuous_const.add continuous_id)).mul
        ((continuous_rescaledAB γ (M (m + k0)) (N (m + k0))).2.comp
          (continuous_const.add continuous_id))).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul _)
      (fun m ↦ (ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ by
        rw [Real.norm_eq_abs]; exact hk0 (m + k0) (Nat.le_add_left k0 m) u hu.le v hv.le τ hτ)
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦
        (show Tendsto (fun k ↦ rescaledA γ (M k) (N k) (s_seq k + u + τ) *
            rescaledB γ (M k) (N k) (s_seq k + v + τ)) atTop
            (nhds (Real.airyAi (s + u + τ) * Real.airyAi (s + v + τ))) by
          simpa only [add_assoc] using
            (tendsto_rescaledA_airyAi hγ hN hM_bd hs (u + τ) (by linarith)).mul
              (tendsto_rescaledB_airyAi hγ hN hM_bd hs (v + τ) (by linarith))).comp
          (tendsto_add_atTop_nat k0))
  exact tendsto_fredholmDet_of_exp_bound (by positivity : 0 ≤ C_ker) hK_cont hK_bd hK_lim

end MainScalingLimit

end ProbabilityTheory
