module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Teichmüller Quasiconformal Extremality, Hodge–Symplectic Geometry, and Singular-Value Reciprocity

Planar quasiconformal dilatation, Hodge–symplectic linear algebra, and deformed Hodge contraction
for Teichmüller extremality and Kontsevich–Zorich singular-value reciprocity.

## Main declarations

- `Dynamics.planarMatrixCLM`, `Dynamics.planarQuasiconformalDilatation`,
  `Dynamics.one_le_planarQuasiconformalDilatation`, `Dynamics.teichDiagMatrix`,
  `Dynamics.teichmuller_quasiconformal_extremality`: planar dilatation and extremality.
- `Dynamics.IsCompatibleHodge`, `Dynamics.hodgeInner`, `Dynamics.hodgeNorm`,
  `Dynamics.IsCompatibleHodge.innerProductSpaceCore`, `Dynamics.IsHodgeInnerProduct`,
  `Dynamics.IsUnitTautologicalPair`, `Dynamics.tautologicalPlane`, `Dynamics.symplecticComplement`,
  `Dynamics.teichDeformedHodge`, `Dynamics.isCompl_tautologicalPlane_symplecticComplement`:
  Hodge–symplectic geometry, tautological splitting, and deformed Hodge flow.
- `Dynamics.adjoint_symplectic_linearEquiv`, `Dynamics.symplecticGramLinearEquiv`,
  `Dynamics.singularValues_symplectic_reciprocity`, `Dynamics.flatFormDeformedNorm`,
  `Dynamics.flatFormDeformedNorm_bounds`, `Dynamics.flatFormDeformedNorm_lt_exp_abs_mul_of_pos`,
  `Dynamics.flatFormDeformedNorm_lt_exp_abs_mul_of_neg`: singular-value reciprocity and contraction.
-/

public section
open MeasureTheory Module
namespace Dynamics

section PlanarDilatation
private noncomputable def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

@[simp] private lemma planarVec_zero (x y : ℝ) : (planarVec x y).ofLp 0 = x := by rfl

@[simp] private lemma planarVec_one (x y : ℝ) : (planarVec x y).ofLp 1 = y := by rfl

private lemma norm_sq_planarVec (x y : ℝ) : ‖planarVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [planarVec]

/-- Continuous `ℝ`-linear operator on `EuclideanSpace ℝ (Fin 2)` induced by `D`. -/
noncomputable def planarMatrixCLM (D : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D)

/-- Definitional unfolding of `Dynamics.planarMatrixCLM`. -/
theorem planarMatrixCLM_def (D : Matrix (Fin 2) (Fin 2) ℝ) :
    planarMatrixCLM D = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D) := by rfl

/-- Underlying linear map of `Dynamics.planarMatrixCLM D`. -/
@[simp, grind =] theorem planarMatrixCLM_toLinearMap (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarMatrixCLM D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanLin D := by rfl

/-- Coordinate action of `Dynamics.planarMatrixCLM` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem planarMatrixCLM_apply (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (planarMatrixCLM D v).ofLp i = D i 0 * v.ofLp 0 + D i 1 * v.ofLp 1 := by
  change (D.mulVec v.ofLp) i = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The identity matrix induces the identity operator under `Dynamics.planarMatrixCLM`. -/
@[simp, grind =] theorem planarMatrixCLM_one :
    planarMatrixCLM 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext v i; fin_cases i <;> simp

/-- Multiplicativity of `Dynamics.planarMatrixCLM` under matrix multiplication. -/
@[simp, grind =] theorem planarMatrixCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    planarMatrixCLM (A * B) = (planarMatrixCLM A).comp (planarMatrixCLM B) := by
  ext v i; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma norm_sq_planarMatrixCLM_apply (D : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ‖planarMatrixCLM D v‖ ^ 2 =
      (D 0 0 * v.ofLp 0 + D 0 1 * v.ofLp 1) ^ 2 + (D 1 0 * v.ofLp 0 + D 1 1 * v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

private lemma add_sq_le_mul_norm_planarMatrixCLM_sq (D : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (D 0 0 * x + D 0 1 * y) ^ 2 + (D 1 0 * x + D 1 1 * y) ^ 2 ≤
      ‖planarMatrixCLM D‖ ^ 2 * (x ^ 2 + y ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((planarMatrixCLM D).le_opNorm (planarVec x y)) 2
  rwa [norm_sq_planarMatrixCLM_apply, planarVec_zero, planarVec_one, mul_pow,
    norm_sq_planarVec] at h

private lemma abs_entry_zero_zero_le_norm_planarMatrixCLM (D : Matrix (Fin 2) (Fin 2) ℝ) :
    |D 0 0| ≤ ‖planarMatrixCLM D‖ :=
  (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by rw [sq_abs]; nlinarith [add_sq_le_mul_norm_planarMatrixCLM_sq D 1 0, sq_nonneg (D 1 0)])

/-- Pointwise planar quasiconformal dilatation `K(D) = ‖planarMatrixCLM D‖ ^ 2 / D.det`. -/
noncomputable def planarQuasiconformalDilatation (D : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖planarMatrixCLM D‖ ^ 2 / D.det

/-- Definitional unfolding of `Dynamics.planarQuasiconformalDilatation`. -/
theorem planarQuasiconformalDilatation_def (D : Matrix (Fin 2) (Fin 2) ℝ) :
    planarQuasiconformalDilatation D = ‖planarMatrixCLM D‖ ^ 2 / D.det := by rfl

/-- The identity matrix has quasiconformal dilatation `1`. -/
@[simp, grind =] theorem planarQuasiconformalDilatation_one :
    planarQuasiconformalDilatation 1 = 1 := by simp [planarQuasiconformalDilatation]

/-- Orientation-preserving `2 × 2` real matrices satisfy `1 ≤ planarQuasiconformalDilatation D`. -/
theorem one_le_planarQuasiconformalDilatation {D : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 < D.det) :
    1 ≤ planarQuasiconformalDilatation D := by
  rw [planarQuasiconformalDilatation_def, one_le_div hdet, Matrix.det_fin_two]
  nlinarith [add_sq_le_mul_norm_planarMatrixCLM_sq D 1 0,
    add_sq_le_mul_norm_planarMatrixCLM_sq D 0 1, sq_nonneg (D 0 0 - D 1 1),
    sq_nonneg (D 1 0 + D 0 1)]

/-- The Teichmüller diagonal matrix `diag(e^t, e^{-t})` on `Fin 2`. -/
noncomputable def teichDiagMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
  if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0

/-- Definitional unfolding of `Dynamics.teichDiagMatrix`. -/
theorem teichDiagMatrix_def (t : ℝ) : teichDiagMatrix t = Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 := by rfl

/-- The `(0, 0)` entry of `teichDiagMatrix t` is `e^t`. -/
@[simp, grind =] theorem teichDiagMatrix_zero_zero (t : ℝ) :
    teichDiagMatrix t 0 0 = Real.exp t := by simp [teichDiagMatrix]

/-- The `(0, 1)` entry of `teichDiagMatrix t` is `0`. -/
@[simp, grind =] theorem teichDiagMatrix_zero_one (t : ℝ) :
    teichDiagMatrix t 0 1 = 0 := by simp [teichDiagMatrix]

/-- The `(1, 0)` entry of `teichDiagMatrix t` is `0`. -/
@[simp, grind =] theorem teichDiagMatrix_one_zero (t : ℝ) :
    teichDiagMatrix t 1 0 = 0 := by simp [teichDiagMatrix]

/-- The `(1, 1)` entry of `teichDiagMatrix t` is `e^{-t}`. -/
@[simp, grind =] theorem teichDiagMatrix_one_one (t : ℝ) :
    teichDiagMatrix t 1 1 = Real.exp (-t) := by simp [teichDiagMatrix]

/-- At `t = 0`, `teichDiagMatrix 0` is the identity matrix. -/
@[simp, grind =] theorem teichDiagMatrix_zero : teichDiagMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `teichDiagMatrix t` has determinant `1`. -/
@[simp, grind =] theorem det_teichDiagMatrix (t : ℝ) : (teichDiagMatrix t).det = 1 := by
  rw [Matrix.det_fin_two]; simp [← Real.exp_add]

/-- For `0 ≤ t`, the Euclidean operator norm of `teichDiagMatrix t` is `e^t`. -/
@[simp] theorem norm_planarMatrixCLM_teichDiagMatrix {t : ℝ} (ht : 0 ≤ t) :
    ‖planarMatrixCLM (teichDiagMatrix t)‖ = Real.exp t := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg t) fun v ↦ ?_)
    (by simpa [abs_of_pos (Real.exp_pos t)] using
      abs_entry_zero_zero_le_norm_planarMatrixCLM (teichDiagMatrix t))
  have hle := pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (show -t ≤ t by linarith)) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg t) (norm_nonneg v))
    two_ne_zero).mp ?_
  rw [norm_sq_planarMatrixCLM_apply, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [teichDiagMatrix_zero_zero, teichDiagMatrix_zero_one, teichDiagMatrix_one_zero,
    teichDiagMatrix_one_one, zero_mul, add_zero, zero_add, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v.ofLp 1)]

/-- For `0 ≤ t`, `teichDiagMatrix t` has quasiconformal dilatation `e^{2t}`. -/
@[simp] theorem planarQuasiconformalDilatation_teichDiagMatrix {t : ℝ} (ht : 0 ≤ t) :
    planarQuasiconformalDilatation (teichDiagMatrix t) = Real.exp (2 * t) := by
  rw [planarQuasiconformalDilatation_def, norm_planarMatrixCLM_teichDiagMatrix ht,
    det_teichDiagMatrix, div_one, ← Real.exp_nat_mul]; ring_nf

private lemma eq_teichDiag_of_det_eq_one {D : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hdet : D.det = 1)
    (h00 : D 0 0 = Real.exp t) (hn : ‖planarMatrixCLM D‖ ^ 2 ≤ Real.exp (2 * t)) :
    D = teichDiagMatrix t := by
  have hexp_sq : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
  have h10 : D 1 0 = 0 := by
    have h0 := add_sq_le_mul_norm_planarMatrixCLM_sq D 1 0
    rw [h00] at h0; nlinarith [sq_nonneg (D 1 0)]
  have h11 : D 1 1 = Real.exp (-t) := by
    rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hdet
    have he : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination Real.exp (-t) * hdet - D 1 1 * he
  have h01 : D 0 1 = 0 := by
    have hv := (add_sq_le_mul_norm_planarMatrixCLM_sq D (Real.exp t) (D 0 1)).trans
      (hexp_sq.symm ▸ mul_le_mul_of_nonneg_right hn (by positivity))
    rw [h00, h10, h11, zero_mul, zero_add, ← sq, ← sq] at hv
    have hdiff : Real.exp t ^ 2 * D 0 1 ^ 2 + (D 0 1 ^ 2) ^ 2 + (Real.exp (-t) * D 0 1) ^ 2 =
        (Real.exp t ^ 2 + D 0 1 ^ 2) ^ 2 + (Real.exp (-t) * D 0 1) ^ 2 -
          Real.exp t ^ 2 * (Real.exp t ^ 2 + D 0 1 ^ 2) := by ring
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith [hv, hdiff, sq_nonneg (D 0 1 ^ 2), sq_nonneg (Real.exp (-t) * D 0 1)])
      (sq_pos_of_pos (Real.exp_pos t))) (sq_nonneg (D 0 1)))
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma integrable_sqrt_det {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsFiniteMeasure μ] {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint_det : Integrable (fun p ↦ (D p).det) μ) : Integrable (fun p ↦ Real.sqrt (D p).det) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint_det.abs)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hint_det.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_or_gt (D p).det 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos hle]; linarith [abs_nonneg (D p).det]
  · nlinarith [sq_nonneg (1 - Real.sqrt (D p).det), Real.sq_sqrt hgt.le, abs_of_pos hgt]

private lemma integral_sqrt_det_le_one {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint_det : Integrable (fun p ↦ (D p).det) μ) (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det)
    (harea : ∫ p, (D p).det ∂μ ≤ 1) : ∫ p, Real.sqrt (D p).det ∂μ ≤ 1 := by
  let havg : U → ℝ := fun p ↦ (1 + (D p).det) / 2
  have hle : ∫ p, Real.sqrt (D p).det ∂μ ≤ ∫ p, havg p ∂μ :=
    integral_mono_ae (integrable_sqrt_det hint_det)
      (((integrable_const (1 : ℝ)).add hint_det).div_const 2) (hdet_pos.mono fun p hp ↦ by
        change Real.sqrt (D p).det ≤ (1 + (D p).det) / 2
        nlinarith [sq_nonneg (1 - Real.sqrt (D p).det), Real.sq_sqrt hp.le])
  have havg_eq : ∫ p, havg p ∂μ = (1 + ∫ p, (D p).det ∂μ) / 2 := by
    dsimp only [havg]
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_det, integral_const]; simp
  linarith

private lemma ae_entry_le_sqrt_mul_sqrt_det {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {K₀ : ℝ} {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det)
    (hK : ∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ K₀) :
    0 ≤ K₀ ∧ ∀ᵐ p ∂μ, D p 0 0 ≤ Real.sqrt K₀ * Real.sqrt (D p).det := by
  have hne : Filter.NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨_, hp₀_det, hp₀_K⟩ := (hdet_pos.and hK).exists
  have hK₀_nonneg : 0 ≤ K₀ := by linarith [one_le_planarQuasiconformalDilatation hp₀_det]
  refine ⟨hK₀_nonneg, hdet_pos.mp (hK.mono fun p hp_K hp_det ↦ ?_)⟩
  have h1 := Real.sqrt_le_sqrt ((div_le_iff₀ hp_det).mp hp_K)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK₀_nonneg] at h1
  exact (le_abs_self _).trans ((abs_entry_zero_zero_le_norm_planarMatrixCLM (D p)).trans h1)

/-- **Teichmüller quasiconformal extremality bound** (`Real.exp (2 * t) ≤ K₀`). -/
theorem exp_two_mul_le_of_planarQuasiconformalDilatation_ae_le
    {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {t K₀ : ℝ}
    {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint00 : Integrable (fun p ↦ D p 0 0) μ) (hint_det : Integrable (fun p ↦ (D p).det) μ)
    (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det) (hstretch : Real.exp t ≤ ∫ p, D p 0 0 ∂μ)
    (harea : ∫ p, (D p).det ∂μ ≤ 1) (hK : ∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ K₀) :
    Real.exp (2 * t) ≤ K₀ := by
  obtain ⟨hK₀_nonneg, hae_bound⟩ := ae_entry_le_sqrt_mul_sqrt_det hdet_pos hK
  have hint_le : Real.exp t ≤ Real.sqrt K₀ :=
    (hstretch.trans (integral_mono_ae hint00 ((integrable_sqrt_det hint_det).const_mul _)
      hae_bound)).trans ((integral_const_mul _ _).le.trans (mul_le_of_le_one_right
        (Real.sqrt_nonneg _) (integral_sqrt_det_le_one hint_det hdet_pos harea)))
  calc Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.sqrt K₀ ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg t) hint_le 2
    _ = K₀ := Real.sq_sqrt hK₀_nonneg

/-- **Teichmüller quasiconformal uniqueness** (`D = diag(e^t, e^{-t})` a.e. at `K₀ = e^{2t}`). -/
theorem ae_eq_teichDiag_of_planarQuasiconformalDilatation_ae_le
    {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {t K₀ : ℝ}
    {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint00 : Integrable (fun p ↦ D p 0 0) μ) (hint_det : Integrable (fun p ↦ (D p).det) μ)
    (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det) (hstretch : Real.exp t ≤ ∫ p, D p 0 0 ∂μ)
    (harea : ∫ p, (D p).det ∂μ ≤ 1) (hK : ∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ K₀)
    (hK_eq : K₀ = Real.exp (2 * t)) : ∀ᵐ p ∂μ, D p = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 := by
  have hsqrt := integrable_sqrt_det hint_det; have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hsqrt_K : Real.sqrt K₀ = Real.exp t := by
    rw [hK_eq, show 2 * t = (2 : ℕ) * t by ring, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_nonneg t)]
  have hae_d00 : (fun p ↦ D p 0 0) ≤ᵐ[μ] fun p ↦ Real.exp t * Real.sqrt (D p).det :=
    (ae_entry_le_sqrt_mul_sqrt_det hdet_pos hK).2.mono fun _ hp ↦ hsqrt_K ▸ hp
  have hint_chain1 : ∫ p, D p 0 0 ∂μ ≤ Real.exp t * ∫ p, Real.sqrt (D p).det ∂μ := by
    rw [← integral_const_mul]; exact integral_mono_ae hint00 (hsqrt.const_mul _) hae_d00
  have hint_sqrt_eq : ∫ p, Real.sqrt (D p).det ∂μ = 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (integral_sqrt_det_le_one hint_det hdet_pos harea)
      hexp_pos.le]
  have hint_d00_eq : ∫ p, D p 0 0 ∂μ = Real.exp t := by nlinarith
  let havg : U → ℝ := fun p ↦ (1 + (D p).det) / 2
  have hhavg : Integrable havg μ := ((integrable_const (1 : ℝ)).add hint_det).div_const 2
  let g : U → ℝ := fun p ↦ havg p - Real.sqrt (D p).det
  have hg_nonneg : 0 ≤ᵐ[μ] g := hdet_pos.mono fun p hp ↦ by
    change 0 ≤ (1 + (D p).det) / 2 - Real.sqrt (D p).det
    nlinarith [sq_nonneg (1 - Real.sqrt (D p).det), Real.sq_sqrt hp.le]
  have hg_zero : ∫ p, g p ∂μ = 0 := by
    have hcalc : ∫ p, g p ∂μ = (1 + ∫ p, (D p).det ∂μ) / 2 - ∫ p, Real.sqrt (D p).det ∂μ := by
      rw [integral_sub hhavg hsqrt]; dsimp only [havg]
      rw [integral_div, integral_add (integrable_const (1 : ℝ)) hint_det, integral_const]; simp
    linarith [integral_nonneg_of_ae hg_nonneg]
  have hg_ae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg (hhavg.sub hsqrt)).mp hg_zero
  let f : U → ℝ := fun p ↦ Real.exp t * Real.sqrt (D p).det - D p 0 0
  have hf_ae := (integral_eq_zero_iff_of_nonneg_ae (f := f)
    (hae_d00.mono fun _ hp ↦ sub_nonneg.mpr hp) ((hsqrt.const_mul _).sub hint00)).mp
    (by rw [integral_sub (hsqrt.const_mul _) hint00, integral_const_mul, hint_sqrt_eq, mul_one,
      hint_d00_eq, sub_self])
  filter_upwards [hdet_pos, hK, hg_ae, hf_ae] with p hp_det hp_K hp_g hp_f
  have hdet_one : (D p).det = 1 := by
    change (1 + (D p).det) / 2 - Real.sqrt (D p).det = 0 at hp_g
    nlinarith [Real.sq_sqrt hp_det.le, sq_eq_zero_iff.mp
      (show (1 - Real.sqrt (D p).det) ^ 2 = 0 by nlinarith [Real.sq_sqrt hp_det.le])]
  have hd00 : D p 0 0 = Real.exp t := by
    dsimp only [f, Pi.zero_apply] at hp_f; rw [hdet_one, Real.sqrt_one, mul_one] at hp_f; linarith
  rw [← teichDiagMatrix_def]; exact eq_teichDiag_of_det_eq_one hdet_one hd00
    (by have h1 := (div_le_iff₀ hp_det).mp hp_K; rwa [hdet_one, mul_one, hK_eq] at h1)

/-- **Sharp `K₀`-free Teichmüller dilatation characterization** (`K(D) ≤ e^{2t}` a.e. iff
`D = diag(e^t, e^{-t})` a.e.). -/
theorem planarQuasiconformalDilatation_ae_le_exp_two_mul_iff
    {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t)
    {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint00 : Integrable (fun p ↦ D p 0 0) μ) (hint_det : Integrable (fun p ↦ (D p).det) μ)
    (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det) (hstretch : Real.exp t ≤ ∫ p, D p 0 0 ∂μ)
    (harea : ∫ p, (D p).det ∂μ ≤ 1) :
    (∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ Real.exp (2 * t)) ↔
      ∀ᵐ p ∂μ, D p = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 :=
  ⟨fun hK ↦ ae_eq_teichDiag_of_planarQuasiconformalDilatation_ae_le hint00 hint_det hdet_pos
    hstretch harea hK rfl, fun hD ↦ hD.mono fun _ hp ↦ by
      rw [hp, ← teichDiagMatrix_def, planarQuasiconformalDilatation_teichDiagMatrix ht]⟩

/-- **Teichmüller quasiconformal extremality and uniqueness** for `IsLeast` dilatation `K₀`. -/
theorem teichmuller_quasiconformal_extremality
    {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {t K₀ : ℝ}
    (ht : 0 ≤ t) {D : U → Matrix (Fin 2) (Fin 2) ℝ}
    (hint00 : Integrable (fun p ↦ D p 0 0) μ) (hint_det : Integrable (fun p ↦ (D p).det) μ)
    (hdet_pos : ∀ᵐ p ∂μ, 0 < (D p).det) (hstretch : Real.exp t ≤ ∫ p, D p 0 0 ∂μ)
    (harea : ∫ p, (D p).det ∂μ ≤ 1)
    (hK₀ : IsLeast {K : ℝ | ∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ K} K₀) :
    Real.exp (2 * t) ≤ K₀ ∧ (K₀ = Real.exp (2 * t) ↔ ∀ᵐ p ∂μ, D p = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0) := by
  have hlow := exp_two_mul_le_of_planarQuasiconformalDilatation_ae_le hint00 hint_det hdet_pos
    hstretch harea hK₀.1
  refine ⟨hlow, ⟨ae_eq_teichDiag_of_planarQuasiconformalDilatation_ae_le hint00 hint_det hdet_pos
    hstretch harea hK₀.1, fun hD ↦ le_antisymm (hK₀.2 (
      (planarQuasiconformalDilatation_ae_le_exp_two_mul_iff ht hint00 hint_det hdet_pos hstretch
        harea).mpr hD)) hlow⟩⟩

/-- Separation witness showing `IsLeast` in `teichmuller_quasiconformal_extremality` is needed. -/
theorem exists_ae_eq_teichDiag_and_dilatation_ae_le_and_ne :
    let μ : Measure ℝ := Measure.dirac 0
    ∃ (t K₀ : ℝ) (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ t ∧ (∀ i j, Measurable fun p ↦ D p i j) ∧ (∀ i j, Integrable (fun p ↦ D p i j) μ) ∧
      Integrable (fun p ↦ D p 0 0) μ ∧ Integrable (fun p ↦ (D p).det) μ ∧
      (∀ᵐ p ∂μ, 0 < (D p).det) ∧ Real.exp t ≤ ∫ p, D p 0 0 ∂μ ∧ ∫ p, (D p).det ∂μ ≤ 1 ∧
      (∀ᵐ p ∂μ, planarQuasiconformalDilatation (D p) ≤ K₀) ∧
      (∀ᵐ p ∂μ, D p = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0) ∧
      K₀ ≠ Real.exp (2 * t) := by
  refine ⟨0, 2, fun _ ↦ 1, le_rfl, fun _ _ ↦ measurable_const, fun _ _ ↦ integrable_const _,
    integrable_const _, integrable_const _, Filter.Eventually.of_forall fun _ ↦ by simp, by simp,
    by simp, Filter.Eventually.of_forall fun _ ↦ by norm_num [planarQuasiconformalDilatation_one],
    Filter.Eventually.of_forall fun _ ↦ ?_, by norm_num⟩
  simpa [teichDiagMatrix_def] using teichDiagMatrix_zero.symm
end PlanarDilatation

section CompatibleHodge
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Ω : LinearMap.BilinForm ℝ V}
  {J : Module.End ℝ V}
/-- Compatible Hodge structure `J : Module.End ℝ V` on `(V, Ω)`: skew-symmetric `Ω`, `J² = -id`,
`Ω(J u, J v) = Ω(u, v)`, and `Ω(u, J u) > 0` for `u ≠ 0`. -/
def IsCompatibleHodge (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) : Prop :=
  (∀ u v : V, Ω u v = -Ω v u) ∧ (∀ u : V, J (J u) = -u) ∧
    (∀ u v : V, Ω (J u) (J v) = Ω u v) ∧ (∀ u : V, u ≠ 0 → 0 < Ω u (J u))

/-- Definitional unfolding of `Dynamics.IsCompatibleHodge`. -/
theorem isCompatibleHodge_def (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) :
    IsCompatibleHodge Ω J = ((∀ u v : V, Ω u v = -Ω v u) ∧ (∀ u : V, J (J u) = -u) ∧
      (∀ u v : V, Ω (J u) (J v) = Ω u v) ∧ (∀ u : V, u ≠ 0 → 0 < Ω u (J u))) := by rfl

/-- Characterization of `Dynamics.IsCompatibleHodge`. -/
@[simp, grind =] theorem isCompatibleHodge_iff :
    IsCompatibleHodge Ω J ↔ (∀ u v : V, Ω u v = -Ω v u) ∧ (∀ u : V, J (J u) = -u) ∧
      (∀ u v : V, Ω (J u) (J v) = Ω u v) ∧ (∀ u : V, u ≠ 0 → 0 < Ω u (J u)) := by rfl

private lemma IsCompatibleHodge.omega_self (h : IsCompatibleHodge Ω J) (u : V) : Ω u u = 0 := by
  linarith [h.1 u u]

private lemma IsCompatibleHodge.nonneg (h : IsCompatibleHodge Ω J) (u : V) : 0 ≤ Ω u (J u) := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  exact (h.2.2.2 u hu).le

private lemma IsCompatibleHodge.eq_zero_iff (h : IsCompatibleHodge Ω J) {u : V} :
    Ω u (J u) = 0 ↔ u = 0 :=
  ⟨fun h0 ↦ by by_contra hu; exact (h.2.2.2 u hu).ne' h0, fun hu ↦ by simp [hu]⟩

/-- The **Hodge inner product** `⟨u, v⟩_J = Ω u (J v)` associated with `(Ω, J)`. -/
def hodgeInner (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (u v : V) : ℝ := Ω u (J v)

/-- Definitional unfolding of `Dynamics.hodgeInner`. -/
theorem hodgeInner_def (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (u v : V) :
    hodgeInner Ω J u v = Ω u (J v) := by rfl

/-- Additivity in the first argument of `Dynamics.hodgeInner`. -/
@[simp, grind =] theorem hodgeInner_add_left (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V)
    (u v w : V) : hodgeInner Ω J (u + v) w = hodgeInner Ω J u w + hodgeInner Ω J v w := by
  simp [hodgeInner]

/-- Additivity in the second argument of `Dynamics.hodgeInner`. -/
@[simp, grind =] theorem hodgeInner_add_right (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V)
    (u v w : V) : hodgeInner Ω J u (v + w) = hodgeInner Ω J u v + hodgeInner Ω J u w := by
  simp [hodgeInner]

/-- Scalar homogeneity in the first argument of `Dynamics.hodgeInner`. -/
@[simp, grind =] theorem hodgeInner_smul_left (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V)
    (c : ℝ) (u v : V) : hodgeInner Ω J (c • u) v = c * hodgeInner Ω J u v := by simp [hodgeInner]

/-- Scalar homogeneity in the second argument of `Dynamics.hodgeInner`. -/
@[simp, grind =] theorem hodgeInner_smul_right (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V)
    (c : ℝ) (u v : V) : hodgeInner Ω J u (c • v) = c * hodgeInner Ω J u v := by simp [hodgeInner]

/-- Symmetry of `hodgeInner Ω J` under `IsCompatibleHodge Ω J`. -/
theorem IsCompatibleHodge.hodgeInner_symm (h : IsCompatibleHodge Ω J) (u v : V) :
    hodgeInner Ω J u v = hodgeInner Ω J v u := by
  rw [hodgeInner_def, hodgeInner_def, ← h.2.2.1 u (J v), h.2.1 v, map_neg, h.1 (J u) v, neg_neg]

/-- The **Hodge norm** `‖u‖_J = √(hodgeInner Ω J u u)` induced by `(Ω, J)`. -/
noncomputable def hodgeNorm (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (u : V) : ℝ :=
  Real.sqrt (hodgeInner Ω J u u)

/-- Definitional unfolding of `Dynamics.hodgeNorm`. -/
theorem hodgeNorm_def (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (u : V) :
    hodgeNorm Ω J u = Real.sqrt (hodgeInner Ω J u u) := by rfl

/-- The Hodge norm of `0` is `0`. -/
@[simp, grind =] theorem hodgeNorm_zero (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) :
    hodgeNorm Ω J 0 = 0 := by simp [hodgeNorm, hodgeInner]

/-- Negation invariance of `Dynamics.hodgeNorm`. -/
@[simp, grind =] theorem hodgeNorm_neg (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (u : V) :
    hodgeNorm Ω J (-u) = hodgeNorm Ω J u := by simp [hodgeNorm, hodgeInner]

/-- Absolute homogeneity of `Dynamics.hodgeNorm` under scalar multiplication. -/
@[simp, grind =] theorem hodgeNorm_smul (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (c : ℝ)
    (u : V) : hodgeNorm Ω J (c • u) = |c| * hodgeNorm Ω J u := by
  rw [hodgeNorm_def, hodgeNorm_def, hodgeInner_smul_left, hodgeInner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Packages `IsCompatibleHodge Ω J` into an `InnerProductSpace.Core ℝ V` structure. -/
@[implicit_reducible]
def IsCompatibleHodge.innerProductSpaceCore (h : IsCompatibleHodge Ω J) :
    InnerProductSpace.Core ℝ V where
  inner u v := hodgeInner Ω J u v
  conj_inner_symm u v := by simpa using h.hodgeInner_symm v u
  re_inner_nonneg u := h.nonneg u
  add_left u v w := hodgeInner_add_left Ω J u v w
  smul_left _ _ _ := by simp
  definite _ hu := h.eq_zero_iff.mp hu

/-- The inner product of `h.innerProductSpaceCore` evaluates to `hodgeInner Ω J u v`. -/
theorem IsCompatibleHodge.innerProductSpaceCore_inner (h : IsCompatibleHodge Ω J) (u v : V) :
    @inner ℝ V h.innerProductSpaceCore.toInner u v = hodgeInner Ω J u v := by rfl
end CompatibleHodge

section HodgeInnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V}
/-- Compatible Hodge–symplectic structure `(Ω, J)` whose ambient `inner ℝ` equals `Ω u (J v)`. -/
def IsHodgeInnerProduct (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) : Prop :=
  IsCompatibleHodge Ω J ∧ ∀ u v : V, inner ℝ u v = Ω u (J v)

/-- Definitional unfolding of `Dynamics.IsHodgeInnerProduct`. -/
theorem isHodgeInnerProduct_def (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) :
    IsHodgeInnerProduct Ω J =
      (IsCompatibleHodge Ω J ∧ ∀ u v : V, inner ℝ u v = Ω u (J v)) := by rfl

/-- Characterization of `Dynamics.IsHodgeInnerProduct`. -/
@[simp, grind =] theorem isHodgeInnerProduct_iff :
    IsHodgeInnerProduct Ω J ↔ IsCompatibleHodge Ω J ∧ ∀ u v : V, inner ℝ u v = Ω u (J v) := by rfl

/-- Ambient norm compatibility `‖u‖ = hodgeNorm Ω J u` under `IsHodgeInnerProduct Ω J`. -/
theorem IsHodgeInnerProduct.norm_eq_hodgeNorm (h : IsHodgeInnerProduct Ω J) (u : V) :
    ‖u‖ = hodgeNorm Ω J u := by rw [norm_eq_sqrt_real_inner, h.2 u u, hodgeNorm_def, hodgeInner_def]

/-- Under `IsHodgeInnerProduct Ω J`, `J` is an isometric linear automorphism `V ≃ₗᵢ[ℝ] V`. -/
noncomputable def IsHodgeInnerProduct.linearIsometryEquiv (h : IsHodgeInnerProduct Ω J) :
    V ≃ₗᵢ[ℝ] V where
  toLinearEquiv :=
    { toLinearMap := J, invFun := -J,
      left_inv := fun u ↦ by simp [h.1.2.1], right_inv := fun u ↦ by simp [h.1.2.1] }
  norm_map' u := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h.2, h.2]
    exact congrArg Real.sqrt (h.1.2.2.1 u (J u))

/-- Evaluation of `IsHodgeInnerProduct.linearIsometryEquiv` as the complex structure `J`. -/
@[simp, grind =] theorem IsHodgeInnerProduct.linearIsometryEquiv_apply
    (h : IsHodgeInnerProduct Ω J) (u : V) : h.linearIsometryEquiv u = J u := by rfl
end HodgeInnerProduct

section TautologicalSplitting
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Ω : LinearMap.BilinForm ℝ V}
  {J : Module.End ℝ V} {α β : V}
/-- Unit-area tautological pair `(α, β)` satisfying `J α = β` and `Ω α β = 1`. -/
def IsUnitTautologicalPair (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (α β : V) : Prop :=
  J α = β ∧ Ω α β = 1

/-- Definitional unfolding of `Dynamics.IsUnitTautologicalPair`. -/
theorem isUnitTautologicalPair_def (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V) (α β : V) :
    IsUnitTautologicalPair Ω J α β = (J α = β ∧ Ω α β = 1) := by rfl

/-- Characterization of `Dynamics.IsUnitTautologicalPair`. -/
@[simp, grind =] theorem isUnitTautologicalPair_iff :
    IsUnitTautologicalPair Ω J α β ↔ J α = β ∧ Ω α β = 1 := by rfl

private lemma IsUnitTautologicalPair.map_right (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) : J β = -α := by rw [← hp.1, hJ.2.1 α]

private lemma IsUnitTautologicalPair.omega_symm (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) : Ω β α = -1 := by rw [hJ.1 β α, hp.2]

/-- Orthonormality of `(α, β)` with respect to `hodgeInner Ω J`. -/
theorem IsUnitTautologicalPair.hodgeInner_orthonormal (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) : hodgeInner Ω J α α = 1 ∧ hodgeInner Ω J β β = 1 ∧
      hodgeInner Ω J α β = 0 ∧ hodgeInner Ω J β α = 0 :=
  ⟨by rw [hodgeInner_def, hp.1, hp.2],
   by rw [hodgeInner_def, hp.map_right hJ, map_neg, hp.omega_symm hJ, neg_neg],
   by rw [hodgeInner_def, hp.map_right hJ, map_neg, hJ.omega_self, neg_zero],
   by rw [hodgeInner_def, hp.1, hJ.omega_self]⟩

/-- The **tautological plane** `E_taut(α, β) = Submodule.span ℝ {α, β}`. -/
def tautologicalPlane (α β : V) : Submodule ℝ V := Submodule.span ℝ {α, β}

/-- Definitional unfolding of `Dynamics.tautologicalPlane`. -/
theorem tautologicalPlane_def (α β : V) : tautologicalPlane α β = Submodule.span ℝ {α, β} := by rfl

/-- The **symplectic complement** `E_⊥(α, β) = {c ∈ V | Ω c α = 0 ∧ Ω c β = 0}`. -/
def symplecticComplement (Ω : LinearMap.BilinForm ℝ V) (α β : V) : Submodule ℝ V :=
  (Ω.flip α).ker ⊓ (Ω.flip β).ker

/-- Definitional unfolding of `Dynamics.symplecticComplement`. -/
theorem symplecticComplement_def (Ω : LinearMap.BilinForm ℝ V) (α β : V) :
    symplecticComplement Ω α β = (Ω.flip α).ker ⊓ (Ω.flip β).ker := by rfl

/-- Membership characterization for `Dynamics.symplecticComplement`. -/
@[simp, grind =] theorem mem_symplecticComplement_iff {c : V} :
    c ∈ symplecticComplement Ω α β ↔ Ω c α = 0 ∧ Ω c β = 0 := by rfl

private lemma IsUnitTautologicalPair.map_mem_symplecticComplement {c : V}
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J)
    (hc : c ∈ symplecticComplement Ω α β) : J c ∈ symplecticComplement Ω α β := by
  rw [mem_symplecticComplement_iff] at hc ⊢
  refine ⟨?_, by rw [← hp.1, hJ.2.2.1, hc.1]⟩
  rw [show α = -J β by rw [hp.map_right hJ, neg_neg], map_neg, hJ.2.2.1, hc.2, neg_zero]

/-- `symplecticComplement Ω α β` equals the `hodgeInner Ω J`-orthogonal complement of
`tautologicalPlane α β`. -/
theorem mem_symplecticComplement_iff_forall_hodgeInner_eq_zero {c : V}
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) :
    c ∈ symplecticComplement Ω α β ↔ ∀ u ∈ tautologicalPlane α β, hodgeInner Ω J c u = 0 := by
  refine ⟨fun hc u hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu; rw [mem_symplecticComplement_iff] at hc
    rw [hodgeInner_add_right, hodgeInner_smul_right, hodgeInner_smul_right, hodgeInner_def,
      hodgeInner_def, hp.1, hp.map_right hJ, map_neg, hc.1, hc.2]; ring
  · have hα := h α (Submodule.subset_span (by simp))
    have hβ := h β (Submodule.subset_span (by simp))
    rw [hodgeInner_def, hp.1] at hα
    rw [hodgeInner_def, hp.map_right hJ, map_neg, neg_eq_zero] at hβ
    exact mem_symplecticComplement_iff.mpr ⟨hβ, hα⟩

/-- `tautologicalPlane α β` and `symplecticComplement Ω α β` are `Ω`-orthogonal. -/
theorem omega_eq_zero_of_mem_tautologicalPlane_of_mem_symplecticComplement
    (hJ : IsCompatibleHodge Ω J) {u w : V} (hu : u ∈ tautologicalPlane α β)
    (hw : w ∈ symplecticComplement Ω α β) : Ω u w = 0 ∧ Ω w u = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu; rw [mem_symplecticComplement_iff] at hw
  have hwu : Ω w (a • α + b • β) = 0 := by simp [hw.1, hw.2]
  exact ⟨by rw [hJ.1 _ w, hwu, neg_zero], hwu⟩

/-- `tautologicalPlane α β` and `symplecticComplement Ω α β` are `hodgeInner Ω J`-orthogonal. -/
theorem hodgeInner_eq_zero_of_mem_tautologicalPlane_of_mem_symplecticComplement {u w : V}
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J)
    (hu : u ∈ tautologicalPlane α β) (hw : w ∈ symplecticComplement Ω α β) :
    hodgeInner Ω J u w = 0 ∧ hodgeInner Ω J w u = 0 := by
  have hwu := (mem_symplecticComplement_iff_forall_hodgeInner_eq_zero hp hJ).mp hw u hu
  exact ⟨by rw [hJ.hodgeInner_symm, hwu], hwu⟩

/-- Direct-sum decomposition `V = tautologicalPlane α β ⊕ symplecticComplement Ω α β`. -/
theorem isCompl_tautologicalPlane_symplecticComplement (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) :
    IsCompl (tautologicalPlane α β) (symplecticComplement Ω α β) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr fun v hv ↦ ?_) (eq_top_iff.mpr fun v _ ↦ ?_)
  · rw [Submodule.mem_inf, tautologicalPlane_def, Submodule.mem_span_pair,
      mem_symplecticComplement_iff] at hv
    obtain ⟨⟨a, b, rfl⟩, h1, h2⟩ := hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hJ.omega_self, hp.2, hp.omega_symm hJ, mul_zero, mul_one, mul_neg, zero_add,
      add_zero] at h1 h2
    simp [h2, neg_eq_zero.mp h1]
  · let p : V := Ω v β • α - Ω v α • β
    have hp_mem : p ∈ tautologicalPlane α β :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hq_mem : v - p ∈ symplecticComplement Ω α β := by
      rw [mem_symplecticComplement_iff]; simp [p, hJ.omega_self, hp.2, hp.omega_symm hJ]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hp_mem hq_mem

/-- The **Teichmüller-deformed tautological Hodge family**
`J_t v = J v + ((e^{-2t} - 1) * Ω v β) • β + ((e^{2t} - 1) * Ω v α) • α`. -/
noncomputable def teichDeformedHodge (Ω : LinearMap.BilinForm ℝ V) (J : Module.End ℝ V)
    (α β : V) (t : ℝ) : Module.End ℝ V where
  toFun v := J v + ((Real.exp (-2 * t) - 1) * Ω v β) • β + ((Real.exp (2 * t) - 1) * Ω v α) • α
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply, mul_add, add_smul]; abel
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul,
      mul_left_comm c]

/-- Evaluation formula for `Dynamics.teichDeformedHodge`. -/
@[simp, grind =] theorem teichDeformedHodge_apply (Ω : LinearMap.BilinForm ℝ V)
    (J : Module.End ℝ V) (α β : V) (t : ℝ) (v : V) : teichDeformedHodge Ω J α β t v =
      J v + ((Real.exp (-2 * t) - 1) * Ω v β) • β + ((Real.exp (2 * t) - 1) * Ω v α) • α := by rfl

/-- At `t = 0`, `Dynamics.teichDeformedHodge` reduces to the undeformed Hodge operator `J`. -/
@[simp, grind =] theorem teichDeformedHodge_zero (Ω : LinearMap.BilinForm ℝ V)
    (J : Module.End ℝ V) (α β : V) : teichDeformedHodge Ω J α β 0 = J := by ext v; simp

private lemma IsUnitTautologicalPair.teichDeformedHodge_apply_left
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    teichDeformedHodge Ω J α β t α = Real.exp (-2 * t) • β := by
  rw [teichDeformedHodge_apply, hp.1, hp.2, hJ.omega_self]; simp [sub_smul]

/-- Along `teichDeformedHodge Ω J α β t`, `J_t (e^t • α) = e^{-t} • β`. -/
theorem IsUnitTautologicalPair.teichDeformedHodge_apply_exp_smul_left
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    teichDeformedHodge Ω J α β t (Real.exp t • α) = Real.exp (-t) • β := by
  rw [map_smul, hp.teichDeformedHodge_apply_left hJ, smul_smul, ← Real.exp_add,
    show t + -2 * t = -t by ring]

private lemma IsUnitTautologicalPair.teichDeformedHodge_apply_right
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    teichDeformedHodge Ω J α β t β = -(Real.exp (2 * t) • α) := by
  rw [teichDeformedHodge_apply, hp.map_right hJ, hJ.omega_self, hp.omega_symm hJ]
  simp only [mul_zero, zero_smul, add_zero, mul_neg, mul_one, neg_sub, sub_smul, one_smul]; abel

private lemma teichDeformedHodge_apply_of_mem_symplecticComplement {w : V}
    (hw : w ∈ symplecticComplement Ω α β) (t : ℝ) : teichDeformedHodge Ω J α β t w = J w := by
  rw [mem_symplecticComplement_iff] at hw; simp [hw.1, hw.2]

private lemma exists_teichDeformedHodge_decomp (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) (t : ℝ) (v : V) :
    ∃ w ∈ symplecticComplement Ω α β, v = Ω v β • α + (-Ω v α) • β + w ∧
      teichDeformedHodge Ω J α β t v =
        (Real.exp (2 * t) * Ω v α) • α + (Real.exp (-2 * t) * Ω v β) • β + J w := by
  let w := v - (Ω v β • α + (-Ω v α) • β)
  have hw : w ∈ symplecticComplement Ω α β := by
    rw [mem_symplecticComplement_iff]; simp [w, hJ.omega_self, hp.2, hp.omega_symm hJ]
  have hv : v = Ω v β • α + (-Ω v α) • β + w := by simp only [w]; abel
  refine ⟨w, hw, hv, ?_⟩; conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, hp.teichDeformedHodge_apply_left hJ,
    hp.teichDeformedHodge_apply_right hJ, teichDeformedHodge_apply_of_mem_symplecticComplement hw,
    smul_smul, smul_neg, neg_smul, neg_neg, smul_smul, add_comm ((Ω v β * Real.exp (-2 * t)) • β),
    mul_comm (Ω v α) (Real.exp (2 * t)), mul_comm (Ω v β) (Real.exp (-2 * t))]

private lemma omega_lin_comb_symplecticComplement (hp : IsUnitTautologicalPair Ω J α β)
    (hJ : IsCompatibleHodge Ω J) {a₁ b₁ a₂ b₂ : ℝ} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ symplecticComplement Ω α β) (hz₂ : z₂ ∈ symplecticComplement Ω α β) :
    Ω (a₁ • α + b₁ • β + z₁) (a₂ • α + b₂ • β + z₂) = a₁ * b₂ - b₁ * a₂ + Ω z₁ z₂ := by
  obtain ⟨hz₁α, hz₁β⟩ := mem_symplecticComplement_iff.mp hz₁
  obtain ⟨hz₂α, hz₂β⟩ := mem_symplecticComplement_iff.mp hz₂
  have hαz₂ : Ω α z₂ = 0 := by rw [hJ.1, hz₂α, neg_zero]
  have hβz₂ : Ω β z₂ = 0 := by rw [hJ.1, hz₂β, neg_zero]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hJ.omega_self, hp.2, hp.omega_symm hJ, hz₁α, hz₁β, hαz₂, hβz₂]; ring

/-- For every `t : ℝ`, `teichDeformedHodge Ω J α β t` is a compatible Hodge structure for `Ω`. -/
theorem IsUnitTautologicalPair.isCompatibleHodge_teichDeformedHodge
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    IsCompatibleHodge Ω (teichDeformedHodge Ω J α β t) := by
  let Jt := teichDeformedHodge Ω J α β t
  have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  refine ⟨hJ.1, fun u ↦ ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨w, hw, hu_eq, hJt_u⟩ := exists_teichDeformedHodge_decomp hp hJ t u
    change Jt (Jt u) = -u
    rw [hJt_u, map_add, map_add, map_smul, map_smul, hp.teichDeformedHodge_apply_left hJ,
      hp.teichDeformedHodge_apply_right hJ,
      teichDeformedHodge_apply_of_mem_symplecticComplement
        (hp.map_mem_symplecticComplement hJ hw), hJ.2.1 w, smul_smul, smul_neg, smul_smul,
      show Real.exp (2 * t) * Ω u α * Real.exp (-2 * t) = Ω u α by linear_combination Ω u α * hexp,
      show Real.exp (-2 * t) * Ω u β * Real.exp (2 * t) = Ω u β by linear_combination Ω u β * hexp]
    conv_rhs => rw [hu_eq]
    rw [neg_smul]; abel
  · obtain ⟨w₁, hw₁, hu_eq, hJt_u⟩ := exists_teichDeformedHodge_decomp hp hJ t u
    obtain ⟨w₂, hw₂, hv_eq, hJt_v⟩ := exists_teichDeformedHodge_decomp hp hJ t v
    change Ω (teichDeformedHodge Ω J α β t u) (teichDeformedHodge Ω J α β t v) = Ω u v
    rw [hJt_u, hJt_v, omega_lin_comb_symplecticComplement hp hJ
      (hp.map_mem_symplecticComplement hJ hw₁) (hp.map_mem_symplecticComplement hJ hw₂), hJ.2.2.1]
    conv_rhs => rw [hu_eq, hv_eq]
    rw [omega_lin_comb_symplecticComplement hp hJ hw₁ hw₂]
    linear_combination (Ω u α * Ω v β - Ω u β * Ω v α) * hexp
  · obtain ⟨w, hw, hu_eq, hJt_u⟩ := exists_teichDeformedHodge_decomp hp hJ t u
    have hquad : Ω u (Jt u) =
        Real.exp (-2 * t) * Ω u β ^ 2 + Real.exp (2 * t) * Ω u α ^ 2 + Ω w (J w) := by
      rw [congrArg (fun x ↦ Ω x (Jt u)) hu_eq]
      change Ω (Ω u β • α + (-Ω u α) • β + w) (teichDeformedHodge Ω J α β t u) = _
      rw [hJt_u, omega_lin_comb_symplecticComplement hp hJ hw
        (hp.map_mem_symplecticComplement hJ hw)]; ring
    rw [hquad]
    by_cases hb : Ω u β ≠ 0
    · nlinarith [hJ.nonneg w, mul_pos (Real.exp_pos (-2 * t)) (sq_pos_of_ne_zero hb),
        mul_nonneg (Real.exp_nonneg (2 * t)) (sq_nonneg (Ω u α))]
    · push Not at hb; by_cases ha : Ω u α ≠ 0
      · nlinarith [hJ.nonneg w, mul_pos (Real.exp_pos (2 * t)) (sq_pos_of_ne_zero ha),
          mul_nonneg (Real.exp_nonneg (-2 * t)) (sq_nonneg (Ω u β))]
      · push Not at ha
        nlinarith [hJ.2.2.2 w (fun hw0 ↦ hu (by rw [hu_eq, ha, hb, hw0]; simp)),
          mul_nonneg (Real.exp_nonneg (-2 * t)) (sq_nonneg (Ω u β)),
          mul_nonneg (Real.exp_nonneg (2 * t)) (sq_nonneg (Ω u α))]

/-- Along `teichDeformedHodge Ω J α β t`, `hodgeNorm Ω J_t α = e^{-t}`. -/
theorem IsUnitTautologicalPair.hodgeNorm_teichDeformedHodge_left
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    hodgeNorm Ω (teichDeformedHodge Ω J α β t) α = Real.exp (-t) := by
  rw [hodgeNorm_def, hodgeInner_def, hp.teichDeformedHodge_apply_left hJ, map_smul, smul_eq_mul,
    hp.2, mul_one, show -2 * t = (2 : ℕ) * (-t) by ring, Real.exp_nat_mul,
    Real.sqrt_sq (Real.exp_nonneg _)]

/-- Along `teichDeformedHodge Ω J α β t`, `hodgeNorm Ω J_t β = e^t`. -/
theorem IsUnitTautologicalPair.hodgeNorm_teichDeformedHodge_right
    (hp : IsUnitTautologicalPair Ω J α β) (hJ : IsCompatibleHodge Ω J) (t : ℝ) :
    hodgeNorm Ω (teichDeformedHodge Ω J α β t) β = Real.exp t := by
  rw [hodgeNorm_def, hodgeInner_def, hp.teichDeformedHodge_apply_right hJ, map_neg, map_smul,
    smul_eq_mul, hp.omega_symm hJ, mul_neg, mul_one, neg_neg,
    show 2 * t = (2 : ℕ) * t by ring, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_nonneg _)]
end TautologicalSplitting

section TautologicalInnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ω : LinearMap.BilinForm ℝ V} {J : Module.End ℝ V} {α β : V}
/-- In an inner product space satisfying `IsHodgeInnerProduct Ω J`, `![α, β]` is orthonormal. -/
theorem IsUnitTautologicalPair.orthonormal_pair (hp : IsUnitTautologicalPair Ω J α β)
    (h : IsHodgeInnerProduct Ω J) : Orthonormal ℝ ![α, β] := by
  obtain ⟨hαα, hββ, hαβ, hβα⟩ := hp.hodgeInner_orthonormal h.1
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, h.2, ← hodgeInner_def, hαα, hββ, hαβ, hβα]

/-- Under `IsHodgeInnerProduct Ω J`, `symplecticComplement Ω α β = (tautologicalPlane α β)ᗮ`. -/
theorem symplecticComplement_eq_orthogonal (hp : IsUnitTautologicalPair Ω J α β)
    (h : IsHodgeInnerProduct Ω J) : symplecticComplement Ω α β = (tautologicalPlane α β)ᗮ := by
  ext c
  rw [Submodule.mem_orthogonal, mem_symplecticComplement_iff_forall_hodgeInner_eq_zero hp h.1]
  exact ⟨fun hc u hu ↦ by rw [real_inner_comm, h.2, ← hodgeInner_def, hc u hu],
    fun hc u hu ↦ by rw [hodgeInner_def, ← h.2, real_inner_comm, hc u hu]⟩
end TautologicalInnerProduct

section SymplecticSingularValues
variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {Ω₁ : LinearMap.BilinForm ℝ V₁} {J₁ : Module.End ℝ V₁}
  {Ω₂ : LinearMap.BilinForm ℝ V₂} {J₂ : Module.End ℝ V₂}
/-- For symplectic `L : V₁ ≃ₗ[ℝ] V₂`, `LinearMap.adjoint L.toLinearMap = -J₁ ∘ₗ L.symm ∘ₗ J₂`. -/
theorem adjoint_symplectic_linearEquiv (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) {L : V₁ ≃ₗ[ℝ] V₂}
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    LinearMap.adjoint L.toLinearMap = -J₁ ∘ₗ L.symm.toLinearMap ∘ₗ J₂ := by
  ext w; refine ext_inner_left ℝ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right, h₂.2, h₁.2]
  simp only [LinearEquiv.coe_coe, LinearMap.neg_apply, LinearMap.comp_apply, map_neg,
    h₁.1.2.1, neg_neg]
  simpa using hL u (L.symm (J₂ w))

private lemma symplectic_gram_inv_eq (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) {L : V₁ ≃ₗ[ℝ] V₂}
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    (-J₁ ∘ₗ (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ J₁) =
      L.symm.toLinearMap ∘ₗ LinearMap.adjoint L.symm.toLinearMap := by
  have hsymm : ∀ x y : V₂, Ω₁ (L.symm x) (L.symm y) = Ω₂ x y := fun x y ↦ by
    simpa using (hL (L.symm x) (L.symm y)).symm
  ext u; rw [adjoint_symplectic_linearEquiv h₁ h₂ hL, adjoint_symplectic_linearEquiv h₂ h₁ hsymm]
  simp [h₁.1.2.1]

/-- Right-inverse identity `(L† L) ∘ (-J₁ ∘ (L† L) ∘ J₁) = id` (`-J₁ ∘ G ∘ J₁ = J₁ ∘ G ∘ J₁⁻¹`). -/
theorem symplectic_gram_comp_inv (h₁ : IsHodgeInnerProduct Ω₁ J₁) (h₂ : IsHodgeInnerProduct Ω₂ J₂)
    {L : V₁ ≃ₗ[ℝ] V₂} (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ
      (-J₁ ∘ₗ (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ J₁) = LinearMap.id := by
  have hadj : LinearMap.adjoint L.toLinearMap ∘ₗ LinearMap.adjoint L.symm.toLinearMap =
      LinearMap.id := by rw [← LinearMap.adjoint_comp, L.symm_comp, LinearMap.adjoint_id]
  ext u; rw [symplectic_gram_inv_eq h₁ h₂ hL]; simpa [LinearMap.comp_apply] using
    LinearMap.congr_fun hadj u

/-- Left-inverse identity `(-J₁ ∘ (L† L) ∘ J₁) ∘ (L† L) = id`. -/
theorem inv_comp_symplectic_gram (h₁ : IsHodgeInnerProduct Ω₁ J₁) (h₂ : IsHodgeInnerProduct Ω₂ J₂)
    {L : V₁ ≃ₗ[ℝ] V₂} (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    (-J₁ ∘ₗ (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ J₁) ∘ₗ
      (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) = LinearMap.id := by
  have hadj : LinearMap.adjoint L.symm.toLinearMap ∘ₗ LinearMap.adjoint L.toLinearMap =
      LinearMap.id := by rw [← LinearMap.adjoint_comp, L.comp_symm, LinearMap.adjoint_id]
  ext u; rw [symplectic_gram_inv_eq h₁ h₂ hL]; simpa [LinearMap.comp_apply] using
    congrArg L.symm (LinearMap.congr_fun hadj (L u))

/-- Gram operator `L† L` of symplectic `L` as `V₁ ≃ₗ[ℝ] V₁` with inverse `-J₁ ∘ₗ (L† L) ∘ₗ J₁`. -/
noncomputable def symplecticGramLinearEquiv (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) (L : V₁ ≃ₗ[ℝ] V₂)
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) : V₁ ≃ₗ[ℝ] V₁ :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap)
    (-J₁ ∘ₗ (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ J₁)
    (symplectic_gram_comp_inv h₁ h₂ hL) (inv_comp_symplectic_gram h₁ h₂ hL)

/-- Underlying linear map of `Dynamics.symplecticGramLinearEquiv` is `L† ∘ₗ L`. -/
@[simp, grind =] theorem symplecticGramLinearEquiv_toLinearMap (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) (L : V₁ ≃ₗ[ℝ] V₂)
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    (symplecticGramLinearEquiv h₁ h₂ L hL).toLinearMap =
      LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap := by rfl

/-- Underlying linear map of `(symplecticGramLinearEquiv h₁ h₂ L hL).symm` is
`-J₁ ∘ₗ (L† ∘ₗ L) ∘ₗ J₁`. -/
@[simp, grind =] theorem symplecticGramLinearEquiv_symm_toLinearMap (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) (L : V₁ ≃ₗ[ℝ] V₂)
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) :
    (symplecticGramLinearEquiv h₁ h₂ L hL).symm.toLinearMap =
      -J₁ ∘ₗ (LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap) ∘ₗ J₁ := by rfl

/-- Positivity of the first `2 * g` singular values of `L : V₁ ≃ₗ[ℝ] V₂` when `dim V₁ = 2 * g`. -/
theorem singularValues_symplectic_pos {g : ℕ} (hdim : finrank ℝ V₁ = 2 * g) (L : V₁ ≃ₗ[ℝ] V₂)
    {i : ℕ} (hi : i < 2 * g) : 0 < L.toLinearMap.singularValues i :=
  (L.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp L.injective) i (hdim ▸ hi)

/-- **Symplectic singular-value reciprocity**: for `i < 2 * g`, `0 < σ_i(L)` and
`σ_{2g - 1 - i}(L) = σ_i(L)⁻¹`. -/
theorem singularValues_symplectic_reciprocity {g : ℕ} (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) (hdim : finrank ℝ V₁ = 2 * g) {L : V₁ ≃ₗ[ℝ] V₂}
    (hL : ∀ u v : V₁, Ω₂ (L u) (L v) = Ω₁ u v) {i : ℕ} (hi : i < 2 * g) :
    0 < L.toLinearMap.singularValues i ∧
      L.toLinearMap.singularValues (2 * g - 1 - i) = (L.toLinearMap.singularValues i)⁻¹ := by
  let A : V₁ →ₗ[ℝ] V₂ := L.toLinearMap; let G : V₁ →ₗ[ℝ] V₁ := LinearMap.adjoint A ∘ₗ A
  have hpos_all : ∀ k < 2 * g, 0 < A.singularValues k :=
    fun k hk ↦ singularValues_symplectic_pos hdim L hk
  refine ⟨hpos_all i hi, ?_⟩
  let π : Fin (finrank ℝ V₁) ≃ Fin (2 * g) := (finCongr hdim).trans Fin.revPerm
  let e : OrthonormalBasis (Fin (2 * g)) ℝ V₁ :=
    (A.rightSingularBasis.reindex π).map h₁.linearIsometryEquiv
  let μ : Fin (2 * g) → ℝ := fun k ↦ (A.singularValues k.rev)⁻¹ ^ 2
  have hμ : Antitone μ := fun k₁ k₂ hk ↦
    pow_le_pow_left₀ (inv_nonneg.mpr (A.singularValues_nonneg _)) (inv_anti₀
      (hpos_all k₁.rev k₁.rev.isLt) (A.singularValues_antitone (by simp [Fin.rev]; omega))) 2
  have hgram : G ∘ₗ (-J₁ ∘ₗ G ∘ₗ J₁) = LinearMap.id := symplectic_gram_comp_inv h₁ h₂ hL
  have he : ∀ k : Fin (2 * g), (LinearMap.adjoint A ∘ₗ A) (e k) = μ k • e k := fun k ↦ by
    let idx : Fin (finrank ℝ V₁) := π.symm k
    have hidx : (idx : ℕ) = k.rev := by simp [idx, π, Fin.revPerm]
    have hvv : G (A.rightSingularBasis idx) =
        A.singularValues idx ^ 2 • A.rightSingularBasis idx :=
      A.adjoint_comp_self_rightSingularBasis idx
    have hstep : G ((-J₁ ∘ₗ G ∘ₗ J₁) (J₁ (A.rightSingularBasis idx))) =
        J₁ (A.rightSingularBasis idx) := by
      simpa [LinearMap.comp_apply] using
        LinearMap.congr_fun hgram (J₁ (A.rightSingularBasis idx))
    have hin : (-J₁ ∘ₗ G ∘ₗ J₁) (J₁ (A.rightSingularBasis idx)) =
        (A.singularValues idx ^ 2) • J₁ (A.rightSingularBasis idx) := by
      change -J₁ (G (J₁ (J₁ _))) = _; rw [h₁.1.2.1, map_neg, map_neg, neg_neg, hvv, map_smul]
    rw [hin, map_smul] at hstep
    have hσ_ne : A.singularValues idx ^ 2 ≠ 0 :=
      hidx ▸ pow_ne_zero 2 (hpos_all k.rev k.rev.isLt).ne'
    change G (e k) = μ k • e k; rw [show e k = J₁ (A.rightSingularBasis idx) by simp [e, idx]]
    calc G (J₁ (A.rightSingularBasis idx))
        = (A.singularValues idx ^ 2)⁻¹ •
            ((A.singularValues idx ^ 2) • G (J₁ (A.rightSingularBasis idx))) := by
          rw [smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
      _ = μ k • J₁ (A.rightSingularBasis idx) := by rw [hstep, hidx]; simp [μ, inv_pow]
  let k₀ : Fin (2 * g) := ⟨2 * g - 1 - i, by omega⟩
  have hk₀_rev : (k₀.rev : ℕ) = i := by simp [k₀, Fin.rev]; omega
  have hsq := A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he k₀
  rw [show μ k₀ = (A.singularValues i)⁻¹ ^ 2 by simp only [μ, hk₀_rev]] at hsq
  exact (sq_eq_sq₀ (A.singularValues_nonneg _)
    (inv_nonneg.mpr (A.singularValues_nonneg _))).mp hsq

/-- Symplectic linear maps between `2 * g`-dimensional Hodge inner product spaces satisfy
singular-value reciprocity. -/
theorem singularValues_symplectic_linearMap_reciprocity {g : ℕ} (h₁ : IsHodgeInnerProduct Ω₁ J₁)
    (h₂ : IsHodgeInnerProduct Ω₂ J₂) (hdim₁ : finrank ℝ V₁ = 2 * g)
    (hdim₂ : finrank ℝ V₂ = 2 * g) {f : V₁ →ₗ[ℝ] V₂}
    (hf : ∀ u v : V₁, Ω₂ (f u) (f v) = Ω₁ u v) {i : ℕ} (hi : i < 2 * g) :
    0 < f.singularValues i ∧ f.singularValues (2 * g - 1 - i) = (f.singularValues i)⁻¹ := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
    exact h₁.1.eq_zero_iff.mp (by rw [← hf u (J₁ u), LinearMap.mem_ker.mp hu, map_zero]; rfl)
  exact singularValues_symplectic_reciprocity h₁ h₂ hdim₁ (L := LinearEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim₁.trans hdim₂.symm)).mp hinj⟩)
    hf hi
end SymplecticSingularValues

section FlatFormContraction
variable {U : Type*} [MeasurableSpace U]
/-- The `t`-deformed Hodge norm `‖η‖_t = √(∫ (e^{-2t} p^2 + e^{2t} q^2) dμ)` of a flat `1`-form. -/
noncomputable def flatFormDeformedNorm (μ : Measure U) (p q : U → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x, (Real.exp (-2 * t) * p x ^ 2 + Real.exp (2 * t) * q x ^ 2) ∂μ)

/-- Definitional unfolding of `Dynamics.flatFormDeformedNorm`. -/
theorem flatFormDeformedNorm_def (μ : Measure U) (p q : U → ℝ) (t : ℝ) :
    flatFormDeformedNorm μ p q t =
      Real.sqrt (∫ x, (Real.exp (-2 * t) * p x ^ 2 + Real.exp (2 * t) * q x ^ 2) ∂μ) := by rfl

private lemma flatFormDeformedNorm_nonneg (μ : Measure U) (p q : U → ℝ) (t : ℝ) :
    0 ≤ flatFormDeformedNorm μ p q t := Real.sqrt_nonneg _

/-- The deformed flat-form norm of the zero `1`-form vanishes. -/
@[simp, grind =] theorem flatFormDeformedNorm_zero_fun (μ : Measure U) (t : ℝ) :
    flatFormDeformedNorm μ 0 0 t = 0 := by simp [flatFormDeformedNorm]

/-- At `t = 0`, `flatFormDeformedNorm μ p q 0` equals `√(∫ (p² + q²) dμ)`. -/
@[simp, grind =] theorem flatFormDeformedNorm_zero_time (μ : Measure U) (p q : U → ℝ) :
    flatFormDeformedNorm μ p q 0 = Real.sqrt (∫ x, (p x ^ 2 + q x ^ 2) ∂μ) := by
  simp [flatFormDeformedNorm]

/-- Negating the time parameter swaps the horizontal and vertical components `(p, q)`. -/
@[simp, grind =] theorem flatFormDeformedNorm_neg_time (μ : Measure U) (p q : U → ℝ) (t : ℝ) :
    flatFormDeformedNorm μ p q (-t) = flatFormDeformedNorm μ q p t := by
  simp only [flatFormDeformedNorm_def]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring_nf)

private lemma sq_flatFormDeformedNorm {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ) (t : ℝ) :
    flatFormDeformedNorm μ p q t ^ 2 =
      Real.exp (-2 * t) * (∫ x, p x ^ 2 ∂μ) + Real.exp (2 * t) * (∫ x, q x ^ 2 ∂μ) := by
  rw [flatFormDeformedNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
    integral_add (hp.const_mul _) (hq.const_mul _), integral_const_mul, integral_const_mul]

/-- Universal lower Lipschitz bound `e^{-|t|} ‖η‖₀ ≤ ‖η‖_t`. -/
theorem exp_neg_abs_mul_le_flatFormDeformedNorm {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ) (t : ℝ) :
    Real.exp (-|t|) * flatFormDeformedNorm μ p q 0 ≤ flatFormDeformedNorm μ p q t := by
  have hP : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (p x)
  have hQ : 0 ≤ ∫ x, q x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (q x)
  refine (pow_le_pow_iff_left₀
    (mul_nonneg (Real.exp_nonneg _) (flatFormDeformedNorm_nonneg μ p q 0))
    (flatFormDeformedNorm_nonneg μ p q t) two_ne_zero).mp ?_
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-|t|) = -2 * |t| by ring,
    sq_flatFormDeformedNorm hp hq 0, sq_flatFormDeformedNorm hp hq t]
  simp only [mul_zero, Real.exp_zero, one_mul]
  nlinarith [Real.exp_le_exp.mpr (show -2 * |t| ≤ -2 * t by linarith [le_abs_self t]),
    Real.exp_le_exp.mpr (show -2 * |t| ≤ 2 * t by linarith [neg_abs_le t])]

/-- Universal upper Lipschitz bound `‖η‖_t ≤ e^{|t|} ‖η‖₀`. -/
theorem flatFormDeformedNorm_le_exp_abs_mul {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ) (t : ℝ) :
    flatFormDeformedNorm μ p q t ≤ Real.exp |t| * flatFormDeformedNorm μ p q 0 := by
  have hP : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (p x)
  have hQ : 0 ≤ ∫ x, q x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg (q x)
  refine (pow_le_pow_iff_left₀ (flatFormDeformedNorm_nonneg μ p q t)
    (mul_nonneg (Real.exp_nonneg _) (flatFormDeformedNorm_nonneg μ p q 0)) two_ne_zero).mp ?_
  rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * |t| = 2 * |t| by ring,
    sq_flatFormDeformedNorm hp hq 0, sq_flatFormDeformedNorm hp hq t]
  simp only [mul_zero, Real.exp_zero, one_mul]
  nlinarith [Real.exp_le_exp.mpr (show -2 * t ≤ 2 * |t| by linarith [neg_abs_le t]),
    Real.exp_le_exp.mpr (show 2 * t ≤ 2 * |t| by linarith [le_abs_self t])]

/-- Universal two-sided Lipschitz bounds `e^{-|t|} ‖η‖₀ ≤ ‖η‖_t ≤ e^{|t|} ‖η‖₀`. -/
theorem flatFormDeformedNorm_bounds {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ) (t : ℝ) :
    Real.exp (-|t|) * flatFormDeformedNorm μ p q 0 ≤ flatFormDeformedNorm μ p q t ∧
      flatFormDeformedNorm μ p q t ≤ Real.exp |t| * flatFormDeformedNorm μ p q 0 :=
  ⟨exp_neg_abs_mul_le_flatFormDeformedNorm hp hq t, flatFormDeformedNorm_le_exp_abs_mul hp hq t⟩

/-- Strict forward-time contraction `‖η‖_t < e^{|t|} ‖η‖₀` for `t > 0` when `0 < ∫ p^2 dμ`. -/
theorem flatFormDeformedNorm_lt_exp_abs_mul_of_pos {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ)
    {t : ℝ} (ht : 0 < t) (hp_pos : 0 < ∫ x, p x ^ 2 ∂μ) :
    flatFormDeformedNorm μ p q t < Real.exp |t| * flatFormDeformedNorm μ p q 0 := by
  refine (pow_lt_pow_iff_left₀ (flatFormDeformedNorm_nonneg μ p q t)
    (mul_nonneg (Real.exp_nonneg _) (flatFormDeformedNorm_nonneg μ p q 0)) two_ne_zero).mp ?_
  rw [abs_of_pos ht, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * t = 2 * t by ring,
    sq_flatFormDeformedNorm hp hq 0, sq_flatFormDeformedNorm hp hq t]
  simp only [mul_zero, Real.exp_zero, one_mul]
  nlinarith [Real.exp_lt_exp.mpr (show -2 * t < 2 * t by linarith)]

/-- Strict backward-time contraction `‖η‖_t < e^{|t|} ‖η‖₀` for `t < 0` when `0 < ∫ q^2 dμ`. -/
theorem flatFormDeformedNorm_lt_exp_abs_mul_of_neg {μ : Measure U} {p q : U → ℝ}
    (hp : Integrable (fun x ↦ p x ^ 2) μ) (hq : Integrable (fun x ↦ q x ^ 2) μ)
    {t : ℝ} (ht : t < 0) (hq_pos : 0 < ∫ x, q x ^ 2 ∂μ) :
    flatFormDeformedNorm μ p q t < Real.exp |t| * flatFormDeformedNorm μ p q 0 := by
  have h := flatFormDeformedNorm_lt_exp_abs_mul_of_pos hq hp (neg_pos.mpr ht) hq_pos
  have h0 : flatFormDeformedNorm μ q p 0 = flatFormDeformedNorm μ p q 0 := by
    have hneg := flatFormDeformedNorm_neg_time μ q p 0; rwa [neg_zero] at hneg
  rwa [← flatFormDeformedNorm_neg_time, neg_neg, abs_neg, h0] at h
end FlatFormContraction

section Witnesses
/-- Standard planar symplectic bilinear form `Ω(u, v) = u₀ v₁ - u₁ v₀` on `ℝ²`. -/
noncomputable def stdPlanarSymplecticForm : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Evaluation formula for `Dynamics.stdPlanarSymplecticForm`. -/
@[simp, grind =] theorem stdPlanarSymplecticForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlanarSymplecticForm u v = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by rfl

/-- Standard planar Hodge complex structure `J(x, y) = (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def stdPlanarHodgeEnd : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun u := planarVec (-u.ofLp 1) (u.ofLp 0)
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Zeroth coordinate of `Dynamics.stdPlanarHodgeEnd u`. -/
@[simp, grind =] theorem stdPlanarHodgeEnd_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    (stdPlanarHodgeEnd u).ofLp 0 = -u.ofLp 1 := by rfl

/-- First coordinate of `Dynamics.stdPlanarHodgeEnd u`. -/
@[simp, grind =] theorem stdPlanarHodgeEnd_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    (stdPlanarHodgeEnd u).ofLp 1 = u.ofLp 0 := by rfl

/-- Positive witness: `stdPlanarHodgeEnd` is compatible with `stdPlanarSymplecticForm`. -/
theorem isCompatibleHodge_stdPlanar :
    IsCompatibleHodge stdPlanarSymplecticForm stdPlanarHodgeEnd := by
  refine ⟨fun _ _ ↦ by simp; ring, fun u ↦ by ext i; fin_cases i <;> simp,
    fun _ _ ↦ by simp; ring, fun u hu ↦ ?_⟩
  have hne : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0 := by
    by_contra h; push Not at h; apply hu; ext i; fin_cases i <;> simp [h.1, h.2]
  rw [stdPlanarSymplecticForm_apply, stdPlanarHodgeEnd_apply_zero, stdPlanarHodgeEnd_apply_one]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u.ofLp 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u.ofLp 0)]

/-- Positive witness: `(stdPlanarSymplecticForm, stdPlanarHodgeEnd)` induces `inner ℝ`. -/
theorem isHodgeInnerProduct_stdPlanar :
    IsHodgeInnerProduct stdPlanarSymplecticForm stdPlanarHodgeEnd :=
  ⟨isCompatibleHodge_stdPlanar, fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]⟩

/-- Negative witness for `IsCompatibleHodge` and `IsHodgeInnerProduct` on `ℝ²`. -/
theorem not_isCompatibleHodge_neg_stdPlanar :
    ¬ IsCompatibleHodge stdPlanarSymplecticForm (-stdPlanarHodgeEnd) ∧
      ¬ IsHodgeInnerProduct stdPlanarSymplecticForm (-stdPlanarHodgeEnd) := by
  have hnot : ¬ IsCompatibleHodge stdPlanarSymplecticForm (-stdPlanarHodgeEnd) := fun h ↦ by
    have hv : planarVec 1 0 ≠ 0 := fun h0 ↦ by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0; norm_num at this
    have hpos := h.2.2.2 _ hv; simp [stdPlanarSymplecticForm_apply] at hpos; linarith
  exact ⟨hnot, fun h ↦ hnot h.1⟩

/-- Positive and negative witnesses for `IsUnitTautologicalPair` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_pos_and_neg_isUnitTautologicalPair_stdPlanar :
    (∃ α β : EuclideanSpace ℝ (Fin 2),
      IsUnitTautologicalPair stdPlanarSymplecticForm stdPlanarHodgeEnd α β) ∧
    (∃ α β : EuclideanSpace ℝ (Fin 2),
      ¬ IsUnitTautologicalPair stdPlanarSymplecticForm stdPlanarHodgeEnd α β) :=
  ⟨⟨planarVec 1 0, planarVec 0 1, ⟨by ext i; fin_cases i <;> simp, by simp⟩⟩, ⟨0, 0, by simp⟩⟩

/-- Active witness for `singularValues_symplectic_reciprocity` and strict flat-form contraction. -/
theorem exists_active_symplectic_reciprocity_and_flatForm_contraction :
    (∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ u v, stdPlanarSymplecticForm (L u) (L v) = stdPlanarSymplecticForm u v) ∧
      L.toLinearMap.singularValues 1 = (L.toLinearMap.singularValues 0)⁻¹ ∧
      1 < L.toLinearMap.singularValues 0) ∧
    (∃ p q : ℝ → ℝ,
      flatFormDeformedNorm (Measure.dirac (0 : ℝ)) p q 1 <
        Real.exp |(1 : ℝ)| * flatFormDeformedNorm (Measure.dirac (0 : ℝ)) p q 0) := by
  refine ⟨?_, ⟨fun _ ↦ 1, fun _ ↦ 0, flatFormDeformedNorm_lt_exp_abs_mul_of_pos
    (integrable_const _) (integrable_const _) zero_lt_one (by simp)⟩⟩
  have hmul : ∀ t : ℝ, teichDiagMatrix t * teichDiagMatrix (-t) = 1 := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  have hinv : ∀ t v, planarMatrixCLM (teichDiagMatrix t)
      (planarMatrixCLM (teichDiagMatrix (-t)) v) = v := fun t v ↦ by
    have h := DFunLike.congr_fun (planarMatrixCLM_mul (teichDiagMatrix t) (teichDiagMatrix (-t))) v
    rw [hmul t, planarMatrixCLM_one] at h; exact h.symm
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.equivOfInverse (planarMatrixCLM (teichDiagMatrix 1))
      (planarMatrixCLM (teichDiagMatrix (-1)))
      (fun v ↦ by simpa using hinv (-1) v) (hinv 1)).toLinearEquiv
  have hL : ∀ u v, stdPlanarSymplecticForm (L u) (L v) = stdPlanarSymplecticForm u v := by
    intro u v; change stdPlanarSymplecticForm (planarMatrixCLM (teichDiagMatrix 1) u)
      (planarMatrixCLM (teichDiagMatrix 1) v) = _
    have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [stdPlanarSymplecticForm_apply, planarMatrixCLM_apply, teichDiagMatrix_zero_zero,
      teichDiagMatrix_zero_one, teichDiagMatrix_one_zero, teichDiagMatrix_one_one, zero_mul,
      add_zero, zero_add]
    linear_combination (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * hexp1
  have hrec := (singularValues_symplectic_reciprocity isHodgeInnerProduct_stdPlanar
    isHodgeInnerProduct_stdPlanar (show finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 * 1 by simp)
    hL (i := 0) (by omega)).2
  have hv_norm : ‖planarVec 1 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_planarVec]; norm_num
  have hLv_norm : ‖L.toLinearMap (planarVec 1 0)‖ = Real.exp 1 :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.exp_nonneg 1)).mp
      (by change ‖planarMatrixCLM _ _‖ ^ 2 = _; rw [norm_sq_planarMatrixCLM_apply]; simp)
  have hle := L.toLinearMap.norm_apply_le_singularValues_mul_norm (n := 0) (x := planarVec 1 0)
    (by simp)
  rw [hv_norm, mul_one, hLv_norm] at hle
  exact ⟨L, hL, hrec, (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hle⟩
end Witnesses

end Dynamics
