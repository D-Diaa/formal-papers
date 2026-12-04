module

public import PaperLib.Analysis.Sobolev.PeriodicStrip.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Operators, Lattice Summability, and Evaluation on Periodic Strip Sobolev Spaces

This module develops bounded spectral differential and multiplier operators on the periodic strip
Sobolev spaces $X^s(\Omega_k)$ and $Y^s(\Omega_k)$ introduced in
`PaperLib.Analysis.Sobolev.PeriodicStrip.Basic`, together with subcritical lattice summability
for $s > (k + 1) / 2$, Sobolev-to-$\ell^1$ modal coefficient summability, and pointwise series
evaluation with modal coefficient recovery.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Spectral differential and projection operators:
  `PeriodicStrip.horizDerivD`, `PeriodicStrip.horizDerivN`, `PeriodicStrip.vertDerivD`,
  `PeriodicStrip.vertDerivN`, `PeriodicStrip.horizAvgD`, `PeriodicStrip.horizFluctD`,
  `PeriodicStrip.horizAvgN`, `PeriodicStrip.horizFluctN`, `PeriodicStrip.fracLaplacianD`,
  `PeriodicStrip.fracLaplacianN`, `PeriodicStrip.horizRieszD`, `PeriodicStrip.horizRieszN`.
* Operator norm bounds and horizontal decompositions:
  `PeriodicStrip.norm_horizDerivD_le`, `PeriodicStrip.norm_horizDerivN_le`,
  `PeriodicStrip.norm_vertDerivD_le`, `PeriodicStrip.norm_vertDerivN_le`,
  `PeriodicStrip.norm_horizAvgD_le`, `PeriodicStrip.norm_horizFluctD_le`,
  `PeriodicStrip.horizAvgD_add_horizFluctD`, `PeriodicStrip.norm_horizAvgN_le`,
  `PeriodicStrip.norm_horizFluctN_le`, `PeriodicStrip.horizAvgN_add_horizFluctN`,
  `PeriodicStrip.norm_fracLaplacianD_le`, `PeriodicStrip.norm_fracLaplacianN_le`,
  `PeriodicStrip.norm_horizRieszD_le`, `PeriodicStrip.norm_horizRieszN_le`.
* Subcritical lattice summability and pointwise evaluation:
  `PeriodicStrip.summable_inv_one_add_modeFreqSq_rpow`,
  `PeriodicStrip.DirichletStripSobolev.summable_norm_coeff`,
  `PeriodicStrip.NeumannStripSobolev.summable_norm_coeff`,
  `PeriodicStrip.DirichletStripSobolev.eval`,
  `PeriodicStrip.DirichletStripSobolev.dirichletCoeff_eval`,
  `PeriodicStrip.DirichletStripSobolev.norm_eval_le_tsum_norm_coeff`,
  `PeriodicStrip.NeumannStripSobolev.eval`,
  `PeriodicStrip.NeumannStripSobolev.neumannCoeff_eval`,
  `PeriodicStrip.NeumannStripSobolev.norm_eval_le_tsum_norm_coeff`.
-/

open scoped BigOperators ENNReal InnerProductSpace

public section

namespace PeriodicStrip

/-! ### Section 1: Spectral Differential and Multiplier Operators -/

section SpectralOperators

variable {k : ℕ} {s : ℝ}

private theorem one_le_one_add_modeFreqSq (n : Fin k → ℤ) (q : ℕ) :
    1 ≤ 1 + StripFourier.modeFreqSq n q :=
  le_add_of_nonneg_right (StripFourier.modeFreqSq_nonneg n q)

private theorem norm_dirichletNormWeight (s : ℝ) (η : StripFourier.DirichletMode k) :
    ‖(dirichletNormWeight s η : ℂ)‖ = dirichletNormWeight s η := by
  rw [Complex.norm_real, Real.norm_of_nonneg (dirichletNormWeight_nonneg s η)]

private theorem norm_neumannNormWeight (s : ℝ) (η : StripFourier.NeumannMode k) :
    ‖(neumannNormWeight s η : ℂ)‖ = neumannNormWeight s η := by
  rw [Complex.norm_real, Real.norm_of_nonneg (neumannNormWeight_nonneg s η)]

private theorem abs_horizFreq_le_modeFreqNorm (n : Fin k → ℤ) (q : ℕ) (j : Fin k) :
    |StripFourier.horizFreq n j| ≤ StripFourier.modeFreqNorm n q := by
  have h1 : StripFourier.horizFreq n j ^ 2 ≤ StripFourier.horizFreqSq n := by
    rw [StripFourier.horizFreqSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : StripFourier.horizFreq n j ^ 2 ≤ StripFourier.modeFreqSq n q := by
    rw [StripFourier.modeFreqSq_def]; linarith [sq_nonneg (StripFourier.vertFreq q)]
  calc |StripFourier.horizFreq n j|
    _ = Real.sqrt (StripFourier.horizFreq n j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (StripFourier.modeFreqSq n q) := Real.sqrt_le_sqrt h2
    _ = StripFourier.modeFreqNorm n q := (StripFourier.modeFreqNorm_def n q).symm

private theorem abs_horizFreq_le_sobolevWeight_one (n : Fin k → ℤ) (q : ℕ) (j : Fin k) :
    |StripFourier.horizFreq n j| ≤ sobolevWeight 1 n q := by
  refine (abs_horizFreq_le_modeFreqNorm n q j).trans ?_
  rw [StripFourier.modeFreqNorm_def, sobolevWeight_def, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

private theorem vertFreq_le_sobolevWeight_one (n : Fin k → ℤ) (q : ℕ) :
    StripFourier.vertFreq q ≤ sobolevWeight 1 n q := by
  have hsq : StripFourier.vertFreq q ^ 2 ≤ 1 + StripFourier.modeFreqSq n q := by
    rw [StripFourier.modeFreqSq_def]; linarith [StripFourier.horizFreqSq_nonneg n]
  rw [sobolevWeight_def, ← Real.sqrt_eq_rpow]
  calc StripFourier.vertFreq q
    _ = Real.sqrt (StripFourier.vertFreq q ^ 2) :=
      (Real.sqrt_sq (StripFourier.vertFreq_nonneg q)).symm
    _ ≤ Real.sqrt (1 + StripFourier.modeFreqSq n q) := Real.sqrt_le_sqrt hsq

private noncomputable def diagMulD {s t : ℝ} (m : StripFourier.DirichletMode k → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ η, dirichletNormWeight t η * ‖m η‖ ≤ C * dirichletNormWeight s η) :
    DirichletStripSobolev k s →L[ℂ] DirichletStripSobolev k t :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun η ↦ m η * f.coeff η,
          DirichletStripSobolev.mem_l2_of_forall_le hC fun η ↦ by
            rw [norm_mul, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hm η) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ by ext η; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext η; simp [mul_left_comm] }
    C fun f ↦ DirichletStripSobolev.norm_le_of_forall_le hC fun η ↦ by
      change dirichletNormWeight t η * ‖m η * f.coeff η‖ ≤
        C * (dirichletNormWeight s η * ‖f.coeff η‖)
      rw [norm_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm η) (norm_nonneg _)

private theorem norm_diagMulD_le {s t : ℝ} (m : StripFourier.DirichletMode k → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ η, dirichletNormWeight t η * ‖m η‖ ≤ C * dirichletNormWeight s η)
    (f : DirichletStripSobolev k s) : ‖diagMulD m hC hm f‖ ≤ C * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg f))

private noncomputable def diagMulN {s t : ℝ} (m : StripFourier.NeumannMode k → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ η, neumannNormWeight t η * ‖m η‖ ≤ C * neumannNormWeight s η) :
    NeumannStripSobolev k s →L[ℂ] NeumannStripSobolev k t :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun η ↦ m η * g.coeff η,
          NeumannStripSobolev.mem_l2_of_forall_le hC fun η ↦ by
            rw [norm_mul, ← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hm η) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ by ext η; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext η; simp [mul_left_comm] }
    C fun g ↦ NeumannStripSobolev.norm_le_of_forall_le hC fun η ↦ by
      change neumannNormWeight t η * ‖m η * g.coeff η‖ ≤
        C * (neumannNormWeight s η * ‖g.coeff η‖)
      rw [norm_mul, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm η) (norm_nonneg _)

private theorem norm_diagMulN_le {s t : ℝ} (m : StripFourier.NeumannMode k → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ η, neumannNormWeight t η * ‖m η‖ ≤ C * neumannNormWeight s η)
    (g : NeumannStripSobolev k s) : ‖diagMulN m hC hm g‖ ≤ C * ‖g‖ :=
  (ContinuousLinearMap.le_opNorm _ g).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg g))

private theorem horizDerivD_bound (j : Fin k) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖Complex.I * (StripFourier.horizFreq η.1 j : ℂ)‖ ≤
      1 * dirichletNormWeight (s + 1) η := by
  rw [one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    dirichletNormWeight_add]
  exact mul_le_mul_of_nonneg_left (abs_horizFreq_le_sobolevWeight_one η.1 η.2.1 j)
    (dirichletNormWeight_nonneg s η)

/-- Spectral horizontal derivative $\partial_{x_j} : X^{s + 1}(\Omega_k) \to X^s(\Omega_k)$ with
Fourier multiplier $i \xi_j(n)$. -/
noncomputable def horizDerivD (j : Fin k) :
    DirichletStripSobolev k (s + 1) →L[ℂ] DirichletStripSobolev k s :=
  diagMulD (fun η ↦ Complex.I * (StripFourier.horizFreq η.1 j : ℂ)) zero_le_one
    (horizDerivD_bound j)

theorem horizDerivD_def (j : Fin k) (f : DirichletStripSobolev k (s + 1)) :
    (horizDerivD j f).coeff =
      fun η ↦ Complex.I * (StripFourier.horizFreq η.1 j : ℂ) * f.coeff η := by rfl

@[simp] theorem horizDerivD_coeff (j : Fin k) (f : DirichletStripSobolev k (s + 1))
    (η : StripFourier.DirichletMode k) :
    (horizDerivD j f).coeff η = Complex.I * (StripFourier.horizFreq η.1 j : ℂ) * f.coeff η := by
  rfl

theorem norm_horizDerivD_le (j : Fin k) (f : DirichletStripSobolev k (s + 1)) :
    ‖horizDerivD j f‖ ≤ ‖f‖ :=
  (norm_diagMulD_le _ zero_le_one (horizDerivD_bound j) f).trans_eq (one_mul _)

private theorem horizDerivN_bound (j : Fin k) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖Complex.I * (StripFourier.horizFreq η.1 j : ℂ)‖ ≤
      1 * neumannNormWeight (s + 1) η := by
  rw [one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    neumannNormWeight_add]
  exact mul_le_mul_of_nonneg_left (abs_horizFreq_le_sobolevWeight_one η.1 η.2 j)
    (neumannNormWeight_nonneg s η)

/-- Spectral horizontal derivative $\partial_{x_j} : Y^{s + 1}(\Omega_k) \to Y^s(\Omega_k)$ with
Fourier multiplier $i \xi_j(n)$. -/
noncomputable def horizDerivN (j : Fin k) :
    NeumannStripSobolev k (s + 1) →L[ℂ] NeumannStripSobolev k s :=
  diagMulN (fun η ↦ Complex.I * (StripFourier.horizFreq η.1 j : ℂ)) zero_le_one
    (horizDerivN_bound j)

theorem horizDerivN_def (j : Fin k) (g : NeumannStripSobolev k (s + 1)) :
    (horizDerivN j g).coeff =
      fun η ↦ Complex.I * (StripFourier.horizFreq η.1 j : ℂ) * g.coeff η := by rfl

@[simp] theorem horizDerivN_coeff (j : Fin k) (g : NeumannStripSobolev k (s + 1))
    (η : StripFourier.NeumannMode k) :
    (horizDerivN j g).coeff η = Complex.I * (StripFourier.horizFreq η.1 j : ℂ) * g.coeff η := by
  rfl

theorem norm_horizDerivN_le (j : Fin k) (g : NeumannStripSobolev k (s + 1)) :
    ‖horizDerivN j g‖ ≤ ‖g‖ :=
  (norm_diagMulN_le _ zero_le_one (horizDerivN_bound j) g).trans_eq (one_mul _)

private def dirichletToNeumann (η : StripFourier.DirichletMode k) :
    StripFourier.NeumannMode k := (η.1, η.2.1)

private theorem dirichletToNeumann_injective :
    Function.Injective (dirichletToNeumann (k := k)) := by
  rintro ⟨n₁, ⟨q₁, hq₁⟩⟩ ⟨n₂, ⟨q₂, hq₂⟩⟩ h
  simp only [dirichletToNeumann, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private theorem neumannNormWeight_dirichletToNeumann (s : ℝ)
    (η : StripFourier.DirichletMode k) :
    neumannNormWeight s (dirichletToNeumann η) = dirichletNormWeight s η := by
  rw [neumannNormWeight_def, dirichletToNeumann, StripFourier.neumannWeight_of_pos η.2.2,
    Real.sqrt_one, one_mul, dirichletNormWeight_def]

private noncomputable def vertDerivDCoeff (f : DirichletStripSobolev k (s + 1))
    (η : StripFourier.NeumannMode k) : ℂ :=
  if hq : 0 < η.2 then (StripFourier.vertFreq η.2 : ℂ) * f.coeff (η.1, ⟨η.2, hq⟩) else 0

private theorem vertDerivD_term_le (f : DirichletStripSobolev k (s + 1))
    (η : StripFourier.DirichletMode k) :
    (neumannNormWeight s (dirichletToNeumann η) *
        ‖vertDerivDCoeff f (dirichletToNeumann η)‖) ^ 2 ≤
      (dirichletNormWeight (s + 1) η * ‖f.coeff η‖) ^ 2 := by
  rcases η with ⟨n, ⟨q, hq⟩⟩
  rw [neumannNormWeight_dirichletToNeumann]
  have hval : vertDerivDCoeff f (dirichletToNeumann (n, ⟨q, hq⟩)) =
      (StripFourier.vertFreq q : ℂ) * f.coeff (n, ⟨q, hq⟩) := by
    simp only [vertDerivDCoeff, dirichletToNeumann, hq, ↓reduceDIte]
  rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (StripFourier.vertFreq_nonneg _),
    dirichletNormWeight_add]
  refine pow_le_pow_left₀
    (mul_nonneg (dirichletNormWeight_nonneg s _)
      (mul_nonneg (StripFourier.vertFreq_nonneg _) (norm_nonneg _))) ?_ 2
  have hv := vertFreq_le_sobolevWeight_one n q
  have hw := dirichletNormWeight_nonneg s (n, ⟨q, hq⟩)
  have hc := norm_nonneg (f.coeff (n, ⟨q, hq⟩))
  calc dirichletNormWeight s (n, ⟨q, hq⟩) * (StripFourier.vertFreq q * ‖f.coeff (n, ⟨q, hq⟩)‖)
    _ = (dirichletNormWeight s (n, ⟨q, hq⟩) * StripFourier.vertFreq q) * ‖f.coeff (n, ⟨q, hq⟩)‖ :=
        by ring
    _ ≤ (dirichletNormWeight s (n, ⟨q, hq⟩) * sobolevWeight 1 n q) * ‖f.coeff (n, ⟨q, hq⟩)‖ := by
        gcongr

private theorem vertDerivD_mem_l2 (f : DirichletStripSobolev k (s + 1)) :
    Memℓp (fun η : StripFourier.NeumannMode k ↦
      (neumannNormWeight s η : ℂ) * vertDerivDCoeff f η) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hsub : Summable (fun η : StripFourier.DirichletMode k ↦
      ‖(neumannNormWeight s (dirichletToNeumann η) : ℂ) *
        vertDerivDCoeff f (dirichletToNeumann η)‖ ^ (2 : ENNReal).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_)
      (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).summable
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_neumannNormWeight] using
      vertDerivD_term_le f η
  refine (dirichletToNeumann_injective.summable_iff ?_).1 hsub
  intro μ hμ
  have hq0 : μ.2 = 0 := by
    by_contra hne
    exact hμ ⟨(μ.1, ⟨μ.2, Nat.pos_of_ne_zero hne⟩), rfl⟩
  simp [vertDerivDCoeff, hq0]

private theorem vertDerivD_norm_le_aux (f : DirichletStripSobolev k (s + 1)) :
    ‖(⟨vertDerivDCoeff f, vertDerivD_mem_l2 f⟩ : NeumannStripSobolev k s)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  let g : NeumannStripSobolev k s := ⟨vertDerivDCoeff f, vertDerivD_mem_l2 f⟩
  have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← (NeumannStripSobolev.hasSum_sq_weight_mul_norm g).tsum_eq,
      ← (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).tsum_eq]
    have htsum : (∑' μ : StripFourier.NeumannMode k, (neumannNormWeight s μ * ‖g.coeff μ‖) ^ 2) =
        ∑' η : StripFourier.DirichletMode k,
          (neumannNormWeight s (dirichletToNeumann η) *
            ‖g.coeff (dirichletToNeumann η)‖) ^ 2 := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨η, _⟩ ↦ dirichletToNeumann η) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (dirichletToNeumann_injective hab)
      · intro μ hμ
        have hqpos : 0 < μ.2 := by
          by_contra hle
          have hq0 : μ.2 = 0 := Nat.eq_zero_of_not_pos hle
          exact hμ (by simp [g, vertDerivDCoeff, hq0])
        exact ⟨⟨(μ.1, ⟨μ.2, hqpos⟩), hμ⟩, rfl⟩
      · intro ⟨η, _⟩; rfl
    rw [htsum]
    have hsum_lhs : Summable (fun η : StripFourier.DirichletMode k ↦
        (neumannNormWeight s (dirichletToNeumann η) *
          ‖g.coeff (dirichletToNeumann η)‖) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (vertDerivD_term_le f)
        (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).summable
    exact hsum_lhs.tsum_le_tsum (vertDerivD_term_le f)
      (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).summable
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Spectral vertical derivative $\partial_z : X^{s + 1}(\Omega_k) \to Y^s(\Omega_k)$ mapping
Dirichlet modes to Neumann modes with multiplier $\omega_q$ for $q > 0$ and $0$ at $q = 0$. -/
noncomputable def vertDerivD :
    DirichletStripSobolev k (s + 1) →L[ℂ] NeumannStripSobolev k s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨vertDerivDCoeff f, vertDerivD_mem_l2 f⟩
      map_add' := fun f g ↦ by
        ext ⟨n, q⟩; by_cases hq : 0 < q <;> simp [vertDerivDCoeff, hq, mul_add]
      map_smul' := fun c f ↦ by
        ext ⟨n, q⟩; by_cases hq : 0 < q <;> simp [vertDerivDCoeff, hq, mul_left_comm] }
    1 vertDerivD_norm_le_aux

theorem vertDerivD_def (f : DirichletStripSobolev k (s + 1)) :
    (vertDerivD f).coeff = fun η ↦
      if hq : 0 < η.2 then (StripFourier.vertFreq η.2 : ℂ) * f.coeff (η.1, ⟨η.2, hq⟩) else 0 := by
  rfl

@[simp] theorem vertDerivD_coeff (f : DirichletStripSobolev k (s + 1))
    (η : StripFourier.NeumannMode k) :
    (vertDerivD f).coeff η =
      if hq : 0 < η.2 then (StripFourier.vertFreq η.2 : ℂ) * f.coeff (η.1, ⟨η.2, hq⟩) else 0 := by
  rfl

theorem vertDerivD_coeff_zero (f : DirichletStripSobolev k (s + 1)) (n : Fin k → ℤ) :
    (vertDerivD f).coeff (n, 0) = 0 := by simp [vertDerivD_coeff]

theorem vertDerivD_coeff_pos (f : DirichletStripSobolev k (s + 1)) (n : Fin k → ℤ)
    {q : ℕ} (hq : 0 < q) :
    (vertDerivD f).coeff (n, q) = (StripFourier.vertFreq q : ℂ) * f.coeff (n, ⟨q, hq⟩) := by
  simp [vertDerivD_coeff, hq]

theorem norm_vertDerivD_le (f : DirichletStripSobolev k (s + 1)) :
    ‖vertDerivD f‖ ≤ ‖f‖ := by
  have h := (ContinuousLinearMap.le_opNorm (vertDerivD (k := k) (s := s)) f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f))
  simpa only [one_mul] using h

private theorem vertDerivN_term_le (g : NeumannStripSobolev k (s + 1))
    (η : StripFourier.DirichletMode k) :
    (dirichletNormWeight s η *
        ‖-(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (dirichletToNeumann η)‖) ^ 2 ≤
      (neumannNormWeight (s + 1) (dirichletToNeumann η) *
        ‖g.coeff (dirichletToNeumann η)‖) ^ 2 := by
  rw [neumannNormWeight_dirichletToNeumann, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (StripFourier.vertFreq_nonneg _), dirichletNormWeight_add]
  refine pow_le_pow_left₀
    (mul_nonneg (dirichletNormWeight_nonneg s η)
      (mul_nonneg (StripFourier.vertFreq_nonneg _) (norm_nonneg _))) ?_ 2
  have hv := vertFreq_le_sobolevWeight_one η.1 η.2.1
  have hw := dirichletNormWeight_nonneg s η
  have hc := norm_nonneg (g.coeff (dirichletToNeumann η))
  calc dirichletNormWeight s η * (StripFourier.vertFreq η.2.1 * ‖g.coeff (dirichletToNeumann η)‖)
    _ = (dirichletNormWeight s η * StripFourier.vertFreq η.2.1) *
          ‖g.coeff (dirichletToNeumann η)‖ := by ring
    _ ≤ (dirichletNormWeight s η * sobolevWeight 1 η.1 η.2.1) *
          ‖g.coeff (dirichletToNeumann η)‖ := by gcongr

private theorem vertDerivN_mem_l2 (g : NeumannStripSobolev k (s + 1)) :
    Memℓp (fun η : StripFourier.DirichletMode k ↦
      (dirichletNormWeight s η : ℂ) *
        (-(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1))) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hcomp : Summable (fun η : StripFourier.DirichletMode k ↦
      (neumannNormWeight (s + 1) (dirichletToNeumann η) *
        ‖g.coeff (dirichletToNeumann η)‖) ^ 2) :=
    (NeumannStripSobolev.hasSum_sq_weight_mul_norm g).summable.comp_injective
      dirichletToNeumann_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun η ↦ ?_) hcomp
  change ‖(dirichletNormWeight s η : ℂ) *
      (-(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (dirichletToNeumann η))‖ ^
      (2 : ENNReal).toReal ≤ _
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_dirichletNormWeight] using
    vertDerivN_term_le g η

private theorem vertDerivN_norm_le_aux (g : NeumannStripSobolev k (s + 1)) :
    ‖(⟨fun η ↦ -(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1),
      vertDerivN_mem_l2 g⟩ : DirichletStripSobolev k s)‖ ≤ 1 * ‖g‖ := by
  rw [one_mul]
  let f : DirichletStripSobolev k s :=
    ⟨fun η ↦ -(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1), vertDerivN_mem_l2 g⟩
  let u : StripFourier.NeumannMode k → ℝ := fun μ ↦ (neumannNormWeight (s + 1) μ * ‖g.coeff μ‖) ^ 2
  let uPos : StripFourier.NeumannMode k → ℝ := fun μ ↦ if 0 < μ.2 then u μ else 0
  have hu_sum : Summable u := (NeumannStripSobolev.hasSum_sq_weight_mul_norm g).summable
  have huPos_le : ∀ μ, uPos μ ≤ u μ := fun μ ↦ by
    dsimp only [uPos, u]; split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have huPos_sum : Summable uPos :=
    Summable.of_nonneg_of_le (fun μ ↦ by dsimp only [uPos, u]; split_ifs <;> positivity)
      huPos_le hu_sum
  have hsq : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).tsum_eq,
      ← (NeumannStripSobolev.hasSum_sq_weight_mul_norm g).tsum_eq]
    have hcomp : Summable (fun η : StripFourier.DirichletMode k ↦ u (dirichletToNeumann η)) :=
      hu_sum.comp_injective dirichletToNeumann_injective
    have hle1 : (∑' η : StripFourier.DirichletMode k, (dirichletNormWeight s η * ‖f.coeff η‖) ^ 2) ≤
        ∑' η : StripFourier.DirichletMode k, u (dirichletToNeumann η) :=
      (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).summable.tsum_le_tsum
        (vertDerivN_term_le g) hcomp
    have hbij : (∑' μ : StripFourier.NeumannMode k, uPos μ) =
        ∑' η : StripFourier.DirichletMode k, u (dirichletToNeumann η) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨η, _⟩ ↦ dirichletToNeumann η) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (dirichletToNeumann_injective hab)
      · intro μ hμ
        have hqpos : 0 < μ.2 := by
          by_contra hle
          exact hμ (by simp [uPos, hle])
        refine ⟨⟨(μ.1, ⟨μ.2, hqpos⟩), ?_⟩, rfl⟩
        simpa [uPos, dirichletToNeumann, hqpos] using hμ
      · intro ⟨η, _⟩; simp [uPos, dirichletToNeumann, η.2.2]
    exact hle1.trans (hbij ▸ huPos_sum.tsum_le_tsum huPos_le hu_sum)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Spectral vertical derivative $\partial_z : Y^{s + 1}(\Omega_k) \to X^s(\Omega_k)$ mapping
Neumann modes to Dirichlet modes with multiplier $-\omega_q$. -/
noncomputable def vertDerivN :
    NeumannStripSobolev k (s + 1) →L[ℂ] DirichletStripSobolev k s :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun η ↦ -(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1), vertDerivN_mem_l2 g⟩
      map_add' := fun _ _ ↦ by ext η; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext η; simp [mul_left_comm] }
    1 vertDerivN_norm_le_aux

theorem vertDerivN_def (g : NeumannStripSobolev k (s + 1)) :
    (vertDerivN g).coeff = fun η ↦ -(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1) := by
  rfl

@[simp] theorem vertDerivN_coeff (g : NeumannStripSobolev k (s + 1))
    (η : StripFourier.DirichletMode k) :
    (vertDerivN g).coeff η = -(StripFourier.vertFreq η.2.1 : ℂ) * g.coeff (η.1, η.2.1) := by rfl

theorem norm_vertDerivN_le (g : NeumannStripSobolev k (s + 1)) :
    ‖vertDerivN g‖ ≤ ‖g‖ := by
  have h := (ContinuousLinearMap.le_opNorm (vertDerivN (k := k) (s := s)) g).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg g))
  simpa only [one_mul] using h

private theorem horizAvgD_bound (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖if η.1 = 0 then (1 : ℂ) else 0‖ ≤ 1 * dirichletNormWeight s η := by
  rw [one_mul]; split_ifs
  · simp
  · rw [norm_zero, mul_zero]; exact dirichletNormWeight_nonneg s η

/-- Horizontal averaging projection on $X^s(\Omega_k)$, retaining only $n = 0$ modes. -/
noncomputable def horizAvgD :
    DirichletStripSobolev k s →L[ℂ] DirichletStripSobolev k s :=
  diagMulD (fun η ↦ if η.1 = 0 then (1 : ℂ) else 0) zero_le_one horizAvgD_bound

theorem horizAvgD_def (f : DirichletStripSobolev k s) :
    (horizAvgD f).coeff = fun η ↦ if η.1 = 0 then f.coeff η else 0 := by
  ext η; change (if η.1 = 0 then (1 : ℂ) else 0) * f.coeff η = _; split_ifs <;> simp

@[simp] theorem horizAvgD_coeff (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) :
    (horizAvgD f).coeff η = if η.1 = 0 then f.coeff η else 0 :=
  congrFun (horizAvgD_def f) η

theorem norm_horizAvgD_le (f : DirichletStripSobolev k s) : ‖horizAvgD f‖ ≤ ‖f‖ :=
  (norm_diagMulD_le _ zero_le_one horizAvgD_bound f).trans_eq (one_mul _)

private theorem horizFluctD_bound (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖if η.1 = 0 then (0 : ℂ) else 1‖ ≤ 1 * dirichletNormWeight s η := by
  rw [one_mul]; split_ifs
  · rw [norm_zero, mul_zero]; exact dirichletNormWeight_nonneg s η
  · simp

/-- Horizontal fluctuation projection on $X^s(\Omega_k)$, retaining only $n \neq 0$ modes. -/
noncomputable def horizFluctD :
    DirichletStripSobolev k s →L[ℂ] DirichletStripSobolev k s :=
  diagMulD (fun η ↦ if η.1 = 0 then (0 : ℂ) else 1) zero_le_one horizFluctD_bound

theorem horizFluctD_def (f : DirichletStripSobolev k s) :
    (horizFluctD f).coeff = fun η ↦ if η.1 = 0 then 0 else f.coeff η := by
  ext η; change (if η.1 = 0 then (0 : ℂ) else 1) * f.coeff η = _; split_ifs <;> simp

@[simp] theorem horizFluctD_coeff (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) :
    (horizFluctD f).coeff η = if η.1 = 0 then 0 else f.coeff η :=
  congrFun (horizFluctD_def f) η

theorem norm_horizFluctD_le (f : DirichletStripSobolev k s) : ‖horizFluctD f‖ ≤ ‖f‖ :=
  (norm_diagMulD_le _ zero_le_one horizFluctD_bound f).trans_eq (one_mul _)

/-- Orthogonal decomposition into horizontal mean and horizontal fluctuation on $X^s(\Omega_k)$. -/
theorem horizAvgD_add_horizFluctD (f : DirichletStripSobolev k s) :
    horizAvgD f + horizFluctD f = f := by
  ext η; by_cases h : η.1 = 0 <;> simp [h]

private theorem horizAvgN_bound (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖if η.1 = 0 then (1 : ℂ) else 0‖ ≤ 1 * neumannNormWeight s η := by
  rw [one_mul]; split_ifs
  · simp
  · rw [norm_zero, mul_zero]; exact neumannNormWeight_nonneg s η

/-- Horizontal averaging projection on $Y^s(\Omega_k)$, retaining only $n = 0$ modes. -/
noncomputable def horizAvgN :
    NeumannStripSobolev k s →L[ℂ] NeumannStripSobolev k s :=
  diagMulN (fun η ↦ if η.1 = 0 then (1 : ℂ) else 0) zero_le_one horizAvgN_bound

theorem horizAvgN_def (g : NeumannStripSobolev k s) :
    (horizAvgN g).coeff = fun η ↦ if η.1 = 0 then g.coeff η else 0 := by
  ext η; change (if η.1 = 0 then (1 : ℂ) else 0) * g.coeff η = _; split_ifs <;> simp

@[simp] theorem horizAvgN_coeff (g : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) :
    (horizAvgN g).coeff η = if η.1 = 0 then g.coeff η else 0 :=
  congrFun (horizAvgN_def g) η

theorem norm_horizAvgN_le (g : NeumannStripSobolev k s) : ‖horizAvgN g‖ ≤ ‖g‖ :=
  (norm_diagMulN_le _ zero_le_one horizAvgN_bound g).trans_eq (one_mul _)

private theorem horizFluctN_bound (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖if η.1 = 0 then (0 : ℂ) else 1‖ ≤ 1 * neumannNormWeight s η := by
  rw [one_mul]; split_ifs
  · rw [norm_zero, mul_zero]; exact neumannNormWeight_nonneg s η
  · simp

/-- Horizontal fluctuation projection on $Y^s(\Omega_k)$, retaining only $n \neq 0$ modes. -/
noncomputable def horizFluctN :
    NeumannStripSobolev k s →L[ℂ] NeumannStripSobolev k s :=
  diagMulN (fun η ↦ if η.1 = 0 then (0 : ℂ) else 1) zero_le_one horizFluctN_bound

theorem horizFluctN_def (g : NeumannStripSobolev k s) :
    (horizFluctN g).coeff = fun η ↦ if η.1 = 0 then 0 else g.coeff η := by
  ext η; change (if η.1 = 0 then (0 : ℂ) else 1) * g.coeff η = _; split_ifs <;> simp

@[simp] theorem horizFluctN_coeff (g : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) :
    (horizFluctN g).coeff η = if η.1 = 0 then 0 else g.coeff η :=
  congrFun (horizFluctN_def g) η

theorem norm_horizFluctN_le (g : NeumannStripSobolev k s) : ‖horizFluctN g‖ ≤ ‖g‖ :=
  (norm_diagMulN_le _ zero_le_one horizFluctN_bound g).trans_eq (one_mul _)

/-- Orthogonal decomposition into horizontal mean and horizontal fluctuation on $Y^s(\Omega_k)$. -/
theorem horizAvgN_add_horizFluctN (g : NeumannStripSobolev k s) :
    horizAvgN g + horizFluctN g = g := by
  ext η; by_cases h : η.1 = 0 <;> simp [h]

private noncomputable def fracLaplacianConst (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else (1 + 4 / Real.pi ^ 2) ^ (-r / 2)

private theorem fracLaplacianConst_nonneg (r : ℝ) : 0 ≤ fracLaplacianConst r := by
  dsimp only [fracLaplacianConst]; split_ifs
  · exact zero_le_one
  · positivity

private theorem modeFreqNorm_rpow_le_sobolevWeight (r : ℝ) (η : StripFourier.DirichletMode k) :
    StripFourier.modeFreqNorm η.1 η.2.1 ^ r ≤
      fracLaplacianConst r * sobolevWeight r η.1 η.2.1 := by
  have hfreq_pos : 0 < StripFourier.modeFreqSq η.1 η.2.1 :=
    StripFourier.modeFreqSq_pos_of_vert_pos η.1 η.2.2
  have hrew : StripFourier.modeFreqNorm η.1 η.2.1 ^ r =
      StripFourier.modeFreqSq η.1 η.2.1 ^ (r / 2) := by
    rw [StripFourier.modeFreqNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hfreq_pos.le]; ring_nf
  rw [hrew, sobolevWeight_def]
  dsimp only [fracLaplacianConst]
  split_ifs with hr
  · rw [one_mul]
    exact Real.rpow_le_rpow hfreq_pos.le (le_add_of_nonneg_left zero_le_one) (by linarith)
  · push Not at hr
    have hgap := StripFourier.pi_sq_div_four_le_modeFreqSq η.1 η.2.2
    have hpi : 0 < Real.pi ^ 2 := by positivity
    have h1 : (1 : ℝ) ≤ (4 / Real.pi ^ 2) * StripFourier.modeFreqSq η.1 η.2.1 := by
      calc (1 : ℝ) = (4 / Real.pi ^ 2) * (Real.pi ^ 2 / 4) := by field_simp
        _ ≤ (4 / Real.pi ^ 2) * StripFourier.modeFreqSq η.1 η.2.1 := by gcongr
    have hc_pos : 0 < 1 + 4 / Real.pi ^ 2 := by positivity
    have hrpow : ((1 + 4 / Real.pi ^ 2) * StripFourier.modeFreqSq η.1 η.2.1) ^ (r / 2) ≤
        (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (r / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.mul_rpow hc_pos.le hfreq_pos.le] at hrpow
    have hinv : (1 + 4 / Real.pi ^ 2) ^ (-r / 2) * (1 + 4 / Real.pi ^ 2) ^ (r / 2) = 1 := by
      rw [← Real.rpow_add hc_pos]
      have hz : -r / 2 + r / 2 = 0 := by ring
      rw [hz, Real.rpow_zero]
    calc StripFourier.modeFreqSq η.1 η.2.1 ^ (r / 2)
      _ = (1 + 4 / Real.pi ^ 2) ^ (-r / 2) *
            ((1 + 4 / Real.pi ^ 2) ^ (r / 2) * StripFourier.modeFreqSq η.1 η.2.1 ^ (r / 2)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (1 + 4 / Real.pi ^ 2) ^ (-r / 2) * (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (r / 2) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hc_pos _).le

private theorem fracLaplacianD_bound (r : ℝ) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖((StripFourier.modeFreqNorm η.1 η.2.1 ^ r : ℝ) : ℂ)‖ ≤
      fracLaplacianConst r * dirichletNormWeight (s + r) η := by
  have hpos : 0 ≤ StripFourier.modeFreqNorm η.1 η.2.1 ^ r :=
    Real.rpow_nonneg (StripFourier.modeFreqNorm_nonneg _ _) r
  rw [Complex.norm_real, Real.norm_of_nonneg hpos, dirichletNormWeight_add]
  have h := modeFreqNorm_rpow_le_sobolevWeight r η
  have hw := dirichletNormWeight_nonneg s η
  calc dirichletNormWeight s η * StripFourier.modeFreqNorm η.1 η.2.1 ^ r
    _ ≤ dirichletNormWeight s η * (fracLaplacianConst r * sobolevWeight r η.1 η.2.1) := by gcongr
    _ = fracLaplacianConst r * (dirichletNormWeight s η * sobolevWeight r η.1 η.2.1) := by ring

/-- Fractional Laplacian $(-\Delta)^{r / 2} : X^{s + r}(\Omega_k) \to X^s(\Omega_k)$ with
spectral multiplier $\lambda_{n, q}^r$. -/
noncomputable def fracLaplacianD (r : ℝ) :
    DirichletStripSobolev k (s + r) →L[ℂ] DirichletStripSobolev k s :=
  diagMulD (fun η ↦ ((StripFourier.modeFreqNorm η.1 η.2.1 ^ r : ℝ) : ℂ))
    (fracLaplacianConst_nonneg r) (fracLaplacianD_bound r)

theorem fracLaplacianD_def (r : ℝ) (f : DirichletStripSobolev k (s + r)) :
    (fracLaplacianD r f).coeff =
      fun η ↦ ((StripFourier.modeFreqNorm η.1 η.2.1 ^ r : ℝ) : ℂ) * f.coeff η := by rfl

@[simp] theorem fracLaplacianD_coeff (r : ℝ) (f : DirichletStripSobolev k (s + r))
    (η : StripFourier.DirichletMode k) :
    (fracLaplacianD r f).coeff η =
      ((StripFourier.modeFreqNorm η.1 η.2.1 ^ r : ℝ) : ℂ) * f.coeff η := by rfl

theorem norm_fracLaplacianD_le {r : ℝ} (hr : 0 ≤ r) (f : DirichletStripSobolev k (s + r)) :
    ‖fracLaplacianD r f‖ ≤ ‖f‖ := by
  have h : ‖fracLaplacianD r f‖ ≤ fracLaplacianConst r * ‖f‖ :=
    norm_diagMulD_le _ (fracLaplacianConst_nonneg r) (fracLaplacianD_bound r) f
  simpa [fracLaplacianConst, hr] using h

private theorem fracLaplacianN_bound {r : ℝ} (hr : 0 ≤ r) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖((StripFourier.modeFreqNorm η.1 η.2 ^ r : ℝ) : ℂ)‖ ≤
      1 * neumannNormWeight (s + r) η := by
  have hfreq_nn : 0 ≤ StripFourier.modeFreqSq η.1 η.2 := StripFourier.modeFreqSq_nonneg _ _
  have hpos : 0 ≤ StripFourier.modeFreqNorm η.1 η.2 ^ r :=
    Real.rpow_nonneg (StripFourier.modeFreqNorm_nonneg _ _) r
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg hpos, neumannNormWeight_add]
  refine mul_le_mul_of_nonneg_left ?_ (neumannNormWeight_nonneg s η)
  have hrew : StripFourier.modeFreqNorm η.1 η.2 ^ r =
      StripFourier.modeFreqSq η.1 η.2 ^ (r / 2) := by
    rw [StripFourier.modeFreqNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hfreq_nn]; ring_nf
  rw [hrew, sobolevWeight_def]
  exact Real.rpow_le_rpow hfreq_nn (le_add_of_nonneg_left zero_le_one) (by linarith)

/-- Nonnegative fractional Laplacian $(-\Delta)^{r / 2} : Y^{s + r}(\Omega_k) \to Y^s(\Omega_k)$
for $r \ge 0$ with spectral multiplier $\lambda_{n, q}^r$. -/
noncomputable def fracLaplacianN (r : ℝ) (hr : 0 ≤ r) :
    NeumannStripSobolev k (s + r) →L[ℂ] NeumannStripSobolev k s :=
  diagMulN (fun η ↦ ((StripFourier.modeFreqNorm η.1 η.2 ^ r : ℝ) : ℂ))
    zero_le_one (fracLaplacianN_bound hr)

theorem fracLaplacianN_def (r : ℝ) (hr : 0 ≤ r) (g : NeumannStripSobolev k (s + r)) :
    (fracLaplacianN r hr g).coeff =
      fun η ↦ ((StripFourier.modeFreqNorm η.1 η.2 ^ r : ℝ) : ℂ) * g.coeff η := by rfl

@[simp] theorem fracLaplacianN_coeff (r : ℝ) (hr : 0 ≤ r) (g : NeumannStripSobolev k (s + r))
    (η : StripFourier.NeumannMode k) :
    (fracLaplacianN r hr g).coeff η =
      ((StripFourier.modeFreqNorm η.1 η.2 ^ r : ℝ) : ℂ) * g.coeff η := by rfl

theorem norm_fracLaplacianN_le {r : ℝ} (hr : 0 ≤ r) (g : NeumannStripSobolev k (s + r)) :
    ‖fracLaplacianN r hr g‖ ≤ ‖g‖ :=
  (norm_diagMulN_le _ zero_le_one (fracLaplacianN_bound hr) g).trans_eq (one_mul _)

private noncomputable def rieszMult (j : Fin k) (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  if n = 0 then 0
  else -(Complex.I * (StripFourier.horizFreq n j : ℂ) / (StripFourier.modeFreqNorm n q : ℂ))

private theorem norm_rieszMult_le_one (j : Fin k) (n : Fin k → ℤ) (q : ℕ) :
    ‖rieszMult j n q‖ ≤ 1 := by
  dsimp only [rieszMult]; split_ifs with hn
  · simp
  · rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (StripFourier.modeFreqNorm_nonneg n q)]
    have hpos : 0 < StripFourier.modeFreqNorm n q := by
      rw [StripFourier.modeFreqNorm_def]
      exact Real.sqrt_pos.2 (StripFourier.modeFreqSq_pos_of_ne_zero (Or.inl hn))
    exact (div_le_one hpos).2 (abs_horizFreq_le_modeFreqNorm n q j)

private theorem horizRieszD_bound (j : Fin k) (η : StripFourier.DirichletMode k) :
    dirichletNormWeight s η * ‖rieszMult j η.1 η.2.1‖ ≤ 1 * dirichletNormWeight s η := by
  rw [one_mul]
  exact mul_le_of_le_one_right (dirichletNormWeight_nonneg s η) (norm_rieszMult_le_one j η.1 η.2.1)

/-- Horizontal Riesz transform $R_j = -\partial_{x_j} (-\Delta)^{-1/2}$ on $X^s(\Omega_k)$. -/
noncomputable def horizRieszD (j : Fin k) :
    DirichletStripSobolev k s →L[ℂ] DirichletStripSobolev k s :=
  diagMulD (fun η ↦ rieszMult j η.1 η.2.1) zero_le_one (horizRieszD_bound j)

theorem horizRieszD_def (j : Fin k) (f : DirichletStripSobolev k s) :
    (horizRieszD j f).coeff = fun η ↦
      (if η.1 = 0 then 0
        else -(Complex.I * (StripFourier.horizFreq η.1 j : ℂ) /
          (StripFourier.modeFreqNorm η.1 η.2.1 : ℂ))) * f.coeff η := by rfl

@[simp] theorem horizRieszD_coeff (j : Fin k) (f : DirichletStripSobolev k s)
    (η : StripFourier.DirichletMode k) :
    (horizRieszD j f).coeff η =
      (if η.1 = 0 then 0
        else -(Complex.I * (StripFourier.horizFreq η.1 j : ℂ) /
          (StripFourier.modeFreqNorm η.1 η.2.1 : ℂ))) * f.coeff η := by rfl

theorem norm_horizRieszD_le (j : Fin k) (f : DirichletStripSobolev k s) :
    ‖horizRieszD j f‖ ≤ ‖f‖ :=
  (norm_diagMulD_le _ zero_le_one (horizRieszD_bound j) f).trans_eq (one_mul _)

private theorem horizRieszN_bound (j : Fin k) (η : StripFourier.NeumannMode k) :
    neumannNormWeight s η * ‖rieszMult j η.1 η.2‖ ≤ 1 * neumannNormWeight s η := by
  rw [one_mul]
  exact mul_le_of_le_one_right (neumannNormWeight_nonneg s η) (norm_rieszMult_le_one j η.1 η.2)

/-- Horizontal Riesz transform $R_j = -\partial_{x_j} (-\Delta)^{-1/2}$ on $Y^s(\Omega_k)$. -/
noncomputable def horizRieszN (j : Fin k) :
    NeumannStripSobolev k s →L[ℂ] NeumannStripSobolev k s :=
  diagMulN (fun η ↦ rieszMult j η.1 η.2) zero_le_one (horizRieszN_bound j)

theorem horizRieszN_def (j : Fin k) (g : NeumannStripSobolev k s) :
    (horizRieszN j g).coeff = fun η ↦
      (if η.1 = 0 then 0
        else -(Complex.I * (StripFourier.horizFreq η.1 j : ℂ) /
          (StripFourier.modeFreqNorm η.1 η.2 : ℂ))) * g.coeff η := by rfl

@[simp] theorem horizRieszN_coeff (j : Fin k) (g : NeumannStripSobolev k s)
    (η : StripFourier.NeumannMode k) :
    (horizRieszN j g).coeff η =
      (if η.1 = 0 then 0
        else -(Complex.I * (StripFourier.horizFreq η.1 j : ℂ) /
          (StripFourier.modeFreqNorm η.1 η.2 : ℂ))) * g.coeff η := by rfl

theorem norm_horizRieszN_le (j : Fin k) (g : NeumannStripSobolev k s) :
    ‖horizRieszN j g‖ ≤ ‖g‖ :=
  (norm_diagMulN_le _ zero_le_one (horizRieszN_bound j) g).trans_eq (one_mul _)

end SpectralOperators

/-! ### Section 2: Subcritical Lattice Summability and Pointwise Evaluation -/

section SummabilityAndEval

private theorem summable_one_add_nat_sq_rpow {p : ℝ} (hp : (1 : ℝ) / 2 < p) :
    Summable (fun q : ℕ ↦ (1 + (q : ℝ) ^ 2) ^ (-p)) := by
  rw [← summable_nat_add_iff 1]
  have hp2 : (1 : ℝ) < 2 * p := by linarith
  have hbase : Summable (fun q : ℕ ↦ 1 / ((q + 1 : ℕ) : ℝ) ^ (2 * p)) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hp2)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun q ↦ ?_) hbase
  have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hrpow : (1 + ((q + 1 : ℕ) : ℝ) ^ 2) ^ (-p) ≤ (((q + 1 : ℕ) : ℝ) ^ 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hsq_pos (le_add_of_nonneg_left zero_le_one) (by linarith)
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_natCast ((q + 1 : ℕ) : ℝ) 2, ← Real.rpow_mul hq_pos.le, one_div,
    ← Real.rpow_neg hq_pos.le]
  congr 1; push_cast; ring

private theorem summable_one_add_int_sq_rpow {p : ℝ} (hp : (1 : ℝ) / 2 < p) :
    Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2) ^ (-p)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using summable_one_add_nat_sq_rpow hp,
    by simpa using summable_one_add_nat_sq_rpow hp⟩

private theorem summable_fin_prod_int {k : ℕ} {f : ℤ → ℝ} (hf_nn : ∀ m, 0 ≤ f m)
    (hf : Summable f) : Summable (fun n : Fin k → ℤ ↦ ∏ j : Fin k, f (n j)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e : (ℤ × (Fin k → ℤ)) ≃ (Fin (k + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun n ↦ (n 0, fun j ↦ n j.succ)
        left_inv := fun ⟨m, n⟩ ↦ by ext <;> simp
        right_inv := fun n ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.summable_iff]
    change Summable (fun p : ℤ × (Fin k → ℤ) ↦ ∏ j : Fin (k + 1), f (e p j))
    have hfun : (fun p : ℤ × (Fin k → ℤ) ↦ ∏ j : Fin (k + 1), f (e p j)) =
        fun p : ℤ × (Fin k → ℤ) ↦ f p.1 * ∏ j : Fin k, f (p.2 j) := by
      ext ⟨m, n⟩; simp [e, Fin.prod_univ_succ]
    rw [hfun]
    exact Summable.mul_of_nonneg hf ih hf_nn (fun n ↦ Finset.prod_nonneg fun j _ ↦ hf_nn (n j))

private theorem finset_prod_rpow_eq {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (r : ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∏ i ∈ S, f i) ^ r = ∏ i ∈ S, f i ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a S))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem one_add_modeFreqSq_rpow_neg_le {k : ℕ} {s : ℝ} (hs : 0 < s)
    (n : Fin k → ℤ) (q : ℕ) :
    (1 + StripFourier.modeFreqSq n q) ^ (-s) ≤
      (∏ j : Fin k, (1 + (n j : ℝ) ^ 2) ^ (-(s / ((k + 1 : ℕ) : ℝ)))) *
        (1 + (q : ℝ) ^ 2) ^ (-(s / ((k + 1 : ℕ) : ℝ))) := by
  let a : Fin (k + 1) → ℝ := Fin.cases (1 + (q : ℝ) ^ 2) (fun j ↦ 1 + (n j : ℝ) ^ 2)
  have ha_pos : ∀ i : Fin (k + 1), 0 < a i := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change 0 < 1 + (q : ℝ) ^ 2; positivity
    · change 0 < 1 + (n j : ℝ) ^ 2; positivity
  let w : Fin (k + 1) → ℝ := fun _ ↦ (((k + 1 : ℕ) : ℝ))⁻¹
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), 0 ≤ w i := fun _ _ ↦ by
    dsimp only [w]; positivity
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin (k + 1))), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hamgm : ∏ i : Fin (k + 1), a i ^ w i ≤ ∑ i : Fin (k + 1), w i * a i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ w a hw_nn hw_sum
      (fun i _ ↦ (ha_pos i).le)
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hhoriz_ge : ∑ j : Fin k, (n j : ℝ) ^ 2 ≤ StripFourier.horizFreqSq n := by
    rw [StripFourier.horizFreqSq_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [StripFourier.horizFreq_def, mul_pow]
    have hsq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (n j : ℝ)]
  have hvert_ge : (q : ℝ) ^ 2 ≤ StripFourier.vertFreq q ^ 2 := by
    rw [StripFourier.vertFreq_def, mul_pow]
    have hsq : (1 : ℝ) ≤ (Real.pi / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (q : ℝ)]
  have harith_le : ∑ i : Fin (k + 1), w i * a i ≤ 1 + StripFourier.modeFreqSq n q := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hsum_a : ∑ i : Fin (k + 1), a i =
        ((k + 1 : ℕ) : ℝ) + ((q : ℝ) ^ 2 + ∑ j : Fin k, (n j : ℝ) ^ 2) := by
      rw [Fin.sum_univ_succ]
      simp only [a, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [← Finset.mul_sum, hsum_a, StripFourier.modeFreqSq_def]
    have hS_nn : 0 ≤ (q : ℝ) ^ 2 + ∑ j : Fin k, (n j : ℝ) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hS_le : (q : ℝ) ^ 2 + ∑ j : Fin k, (n j : ℝ) ^ 2 ≤
        StripFourier.horizFreqSq n + StripFourier.vertFreq q ^ 2 := by linarith
    have hnum : ((k + 1 : ℕ) : ℝ) + ((q : ℝ) ^ 2 + ∑ j : Fin k, (n j : ℝ) ^ 2) ≤
        ((k + 1 : ℕ) : ℝ) * (1 + (StripFourier.horizFreqSq n + StripFourier.vertFreq q ^ 2)) := by
      nlinarith
    calc (((k + 1 : ℕ) : ℝ))⁻¹ *
          (((k + 1 : ℕ) : ℝ) + ((q : ℝ) ^ 2 + ∑ j : Fin k, (n j : ℝ) ^ 2))
      _ ≤ (((k + 1 : ℕ) : ℝ))⁻¹ * (((k + 1 : ℕ) : ℝ) *
            (1 + (StripFourier.horizFreqSq n + StripFourier.vertFreq q ^ 2))) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 hk_pos.le)
      _ = 1 + (StripFourier.horizFreqSq n + StripFourier.vertFreq q ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
  have hgm_pos : 0 < ∏ i : Fin (k + 1), a i ^ w i :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha_pos i) _
  have hrpow : (1 + StripFourier.modeFreqSq n q) ^ (-s) ≤
      (∏ i : Fin (k + 1), a i ^ w i) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hgm_pos (hamgm.trans harith_le) (by linarith)
  refine hrpow.trans_eq ?_
  rw [finset_prod_rpow_eq Finset.univ (fun i ↦ a i ^ w i) (-s)
    (fun i _ ↦ (Real.rpow_pos_of_pos (ha_pos i) _).le)]
  have hterm : ∀ i : Fin (k + 1),
      (a i ^ w i) ^ (-s) = a i ^ (-(s / ((k + 1 : ℕ) : ℝ))) := fun i ↦ by
    rw [← Real.rpow_mul (ha_pos i).le]; congr 1; dsimp only [w]; ring
  simp_rw [hterm]
  rw [Fin.prod_univ_succ]
  simp only [a, Fin.cases_zero, Fin.cases_succ, mul_comm]

private theorem summable_prod_one_add_sq_rpow {k : ℕ} {p : ℝ} (hp : (1 : ℝ) / 2 < p) :
    Summable (fun η : StripFourier.NeumannMode k ↦
      (∏ j : Fin k, (1 + (η.1 j : ℝ) ^ 2) ^ (-p)) * (1 + (η.2 : ℝ) ^ 2) ^ (-p)) :=
  Summable.mul_of_nonneg
    (summable_fin_prod_int
      (fun _ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
      (summable_one_add_int_sq_rpow hp))
    (summable_one_add_nat_sq_rpow hp)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
    (fun _ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)

/-- Subcritical lattice summability: for $s > (k + 1) / 2$, the inverse Sobolev weight
$(1 + \lambda_{n, q}^2)^{-s}$ is summable over $\mathcal{I}_k^N$. -/
theorem summable_inv_one_add_modeFreqSq_rpow {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) :
    Summable (fun η : StripFourier.NeumannMode k ↦
      (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
  have hs_pos : 0 < s := lt_trans (div_pos hk_pos two_pos) hs
  have hp : (1 : ℝ) / 2 < s / ((k + 1 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ two_pos hk_pos]; linarith
  exact Summable.of_nonneg_of_le
    (fun η ↦ Real.rpow_nonneg (add_nonneg zero_le_one (StripFourier.modeFreqSq_nonneg _ _)) _)
    (fun η ↦ one_add_modeFreqSq_rpow_neg_le hs_pos η.1 η.2)
    (summable_prod_one_add_sq_rpow hp)

/-- Sobolev-to-$\ell^1$ embedding for $X^s(\Omega_k)$ when $s > (k + 1) / 2$. -/
theorem DirichletStripSobolev.summable_norm_coeff {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (f : DirichletStripSobolev k s) :
    Summable (fun η : StripFourier.DirichletMode k ↦ ‖f.coeff η‖) := by
  have hinv_raw := (summable_inv_one_add_modeFreqSq_rpow (k := k) hs).comp_injective
    dirichletToNeumann_injective
  have hinv : Summable (fun η : StripFourier.DirichletMode k ↦
      (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s)) := hinv_raw
  have hdom : Summable (fun η : StripFourier.DirichletMode k ↦
      ((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s) +
        (dirichletNormWeight s η * ‖f.coeff η‖) ^ 2) / 2) :=
    (hinv.add (DirichletStripSobolev.hasSum_sq_weight_mul_norm f).summable).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) hdom
  have hbase : 0 < 1 + StripFourier.modeFreqSq η.1 η.2.1 :=
    zero_lt_one.trans_le (one_le_one_add_modeFreqSq η.1 η.2.1)
  have hmul : (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s / 2) * dirichletNormWeight s η = 1 := by
    rw [dirichletNormWeight_def, sobolevWeight_def, ← Real.rpow_add hbase]
    have hz : -s / 2 + s / 2 = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hsq : ((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s / 2)) ^ 2 =
      (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
  calc ‖f.coeff η‖
    _ = (1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s / 2) *
          (dirichletNormWeight s η * ‖f.coeff η‖) := by rw [← mul_assoc, hmul, one_mul]
    _ ≤ (((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s / 2)) ^ 2 +
          (dirichletNormWeight s η * ‖f.coeff η‖) ^ 2) / 2 := by
        nlinarith [sq_nonneg ((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s / 2) -
          dirichletNormWeight s η * ‖f.coeff η‖)]
    _ = ((1 + StripFourier.modeFreqSq η.1 η.2.1) ^ (-s) +
          (dirichletNormWeight s η * ‖f.coeff η‖) ^ 2) / 2 := by rw [hsq]

/-- Sobolev-to-$\ell^1$ embedding for $Y^s(\Omega_k)$ when $s > (k + 1) / 2$. -/
theorem NeumannStripSobolev.summable_norm_coeff {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (g : NeumannStripSobolev k s) :
    Summable (fun η : StripFourier.NeumannMode k ↦ ‖g.coeff η‖) := by
  have hinv := summable_inv_one_add_modeFreqSq_rpow (k := k) hs
  have hdom : Summable (fun η : StripFourier.NeumannMode k ↦
      ((1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s) +
        (neumannNormWeight s η * ‖g.coeff η‖) ^ 2) / 2) :=
    (hinv.add (NeumannStripSobolev.hasSum_sq_weight_mul_norm g).summable).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) hdom
  have hbase : 0 < 1 + StripFourier.modeFreqSq η.1 η.2 :=
    zero_lt_one.trans_le (one_le_one_add_modeFreqSq η.1 η.2)
  have hmul : (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) * sobolevWeight s η.1 η.2 = 1 := by
    rw [sobolevWeight_def, ← Real.rpow_add hbase]
    have hz : -s / 2 + s / 2 = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hsq : ((1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2)) ^ 2 =
      (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
  have hw_ge : sobolevWeight s η.1 η.2 ≤ neumannNormWeight s η := by
    rw [neumannNormWeight_def]
    have h1 : (1 : ℝ) ≤ Real.sqrt (StripFourier.neumannWeight η.2) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (StripFourier.one_le_neumannWeight η.2)
    have hs_nn := sobolevWeight_nonneg s η.1 η.2
    nlinarith
  have hprod : ‖g.coeff η‖ ≤
      (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) *
        (neumannNormWeight s η * ‖g.coeff η‖) := by
    calc ‖g.coeff η‖
      _ = (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) *
            (sobolevWeight s η.1 η.2 * ‖g.coeff η‖) := by rw [← mul_assoc, hmul, one_mul]
      _ ≤ (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) *
            (neumannNormWeight s η * ‖g.coeff η‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw_ge (norm_nonneg (g.coeff η)))
            (Real.rpow_nonneg hbase.le _)
  have hamgm : (1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) *
      (neumannNormWeight s η * ‖g.coeff η‖) ≤
      (((1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2)) ^ 2 +
        (neumannNormWeight s η * ‖g.coeff η‖) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((1 + StripFourier.modeFreqSq η.1 η.2) ^ (-s / 2) -
      neumannNormWeight s η * ‖g.coeff η‖)]
  rw [← hsq]
  exact hprod.trans hamgm

/-- Pointwise evaluation of $f \in X^s(\Omega_k)$ via its Dirichlet modal series. -/
noncomputable def DirichletStripSobolev.eval {k : ℕ} {s : ℝ} (f : DirichletStripSobolev k s)
    (x : StripFourier.StripDomain k) : ℂ :=
  ∑' η : StripFourier.DirichletMode k,
    f.coeff η * StripFourier.stripDirichletMode η.1 η.2.1 x

theorem DirichletStripSobolev.eval_def {k : ℕ} {s : ℝ} (f : DirichletStripSobolev k s)
    (x : StripFourier.StripDomain k) :
    f.eval x = ∑' η : StripFourier.DirichletMode k,
      f.coeff η * StripFourier.stripDirichletMode η.1 η.2.1 x := by rfl

/-- Recovery of Dirichlet modal coefficients from `DirichletStripSobolev.eval` for
$s > (k + 1) / 2$. -/
theorem DirichletStripSobolev.dirichletCoeff_eval {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (f : DirichletStripSobolev k s)
    (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    StripFourier.dirichletCoeff f.eval n q = f.coeff (n, ⟨q, hq⟩) :=
  StripFourier.dirichletCoeff_tsum_dirichlet (f.summable_norm_coeff hs) n hq

/-- Uniform pointwise bound for `DirichletStripSobolev.eval` by the $\ell^1$ modal norm. -/
theorem DirichletStripSobolev.norm_eval_le_tsum_norm_coeff {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (f : DirichletStripSobolev k s)
    (x : StripFourier.StripDomain k) :
    ‖f.eval x‖ ≤ ∑' η : StripFourier.DirichletMode k, ‖f.coeff η‖ := by
  rw [DirichletStripSobolev.eval_def]
  have hsum := f.summable_norm_coeff hs
  have hterm : ∀ η : StripFourier.DirichletMode k,
      ‖f.coeff η * StripFourier.stripDirichletMode η.1 η.2.1 x‖ ≤ ‖f.coeff η‖ := fun η ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (StripFourier.norm_stripDirichletMode_le_one _ _ _)
  have hsum' : Summable (fun η : StripFourier.DirichletMode k ↦
      ‖f.coeff η * StripFourier.stripDirichletMode η.1 η.2.1 x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hterm hsum)

/-- Pointwise evaluation of $g \in Y^s(\Omega_k)$ via its Neumann modal series. -/
noncomputable def NeumannStripSobolev.eval {k : ℕ} {s : ℝ} (g : NeumannStripSobolev k s)
    (x : StripFourier.StripDomain k) : ℂ :=
  ∑' η : StripFourier.NeumannMode k,
    g.coeff η * StripFourier.stripNeumannMode η.1 η.2 x

theorem NeumannStripSobolev.eval_def {k : ℕ} {s : ℝ} (g : NeumannStripSobolev k s)
    (x : StripFourier.StripDomain k) :
    g.eval x = ∑' η : StripFourier.NeumannMode k,
      g.coeff η * StripFourier.stripNeumannMode η.1 η.2 x := by rfl

/-- Recovery of normalized Neumann modal coefficients from `NeumannStripSobolev.eval` for
$s > (k + 1) / 2$. -/
theorem NeumannStripSobolev.neumannCoeff_eval {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (g : NeumannStripSobolev k s)
    (n : Fin k → ℤ) (q : ℕ) :
    StripFourier.neumannCoeff g.eval n q = g.coeff (n, q) :=
  StripFourier.neumannCoeff_tsum_neumann (g.summable_norm_coeff hs) n q

/-- Uniform pointwise bound for `NeumannStripSobolev.eval` by the $\ell^1$ modal norm. -/
theorem NeumannStripSobolev.norm_eval_le_tsum_norm_coeff {k : ℕ} {s : ℝ}
    (hs : ((k + 1 : ℕ) : ℝ) / 2 < s) (g : NeumannStripSobolev k s)
    (x : StripFourier.StripDomain k) :
    ‖g.eval x‖ ≤ ∑' η : StripFourier.NeumannMode k, ‖g.coeff η‖ := by
  rw [NeumannStripSobolev.eval_def]
  have hsum := g.summable_norm_coeff hs
  have hterm : ∀ η : StripFourier.NeumannMode k,
      ‖g.coeff η * StripFourier.stripNeumannMode η.1 η.2 x‖ ≤ ‖g.coeff η‖ := fun η ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (StripFourier.norm_stripNeumannMode_le_one _ _ _)
  have hsum' : Summable (fun η : StripFourier.NeumannMode k ↦
      ‖g.coeff η * StripFourier.stripNeumannMode η.1 η.2 x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hterm hsum)

end SummabilityAndEval

end PeriodicStrip
