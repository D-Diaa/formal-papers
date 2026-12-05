module

public import PaperLib.Analysis.Sobolev.UnitTorus.Duality
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

/-!
# Spectral Differential Operators, Korn Identity, Leray Projection, and Stokes Inf–Sup on `𝕋ⁿ`

Constant-coefficient differential operators on `ToroidalSobolev n s` over `𝕋ⁿ = (ℝ / ℤ)^n`,
Poincaré–Korn norm equivalences, and solenoidal Stokes saddle-point stability under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Differential operators: `UnitAddTorus.partDeriv`, `UnitAddTorus.partDerivSobolev`,
  `UnitAddTorus.sobolevGrad`, `UnitAddTorus.vecGrad`, `UnitAddTorus.torusDiv`,
  `UnitAddTorus.symmGrad`, `UnitAddTorus.torusNegLaplacian`.
* Poincaré–Korn identities: `UnitAddTorus.two_pi_sq_mul_norm_sq_le_sobolevGrad`,
  `UnitAddTorus.two_mul_norm_sq_symmGrad_eq`, `UnitAddTorus.norm_sq_vecGrad_le_two_mul_symmGrad`.
* Solenoidal Stokes theory: `UnitAddTorus.ToroidalSolenoidal`, `UnitAddTorus.divRightInv`,
  `UnitAddTorus.lerayProj`, `UnitAddTorus.divConstraintForm`,
  `UnitAddTorus.satisfiesInfSupWith_flip_divConstraintForm`.
-/

public section
noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

/-! ### 1. Spectral Differential Operators and Integration by Parts -/

section DifferentialOperators
variable {n : ℕ} {s t : ℝ}

private theorem one_add_pos (ξ : Fin n → ℤ) : 0 < 1 + waveNormSq ξ :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (waveNormSq_nonneg ξ))

private theorem rpow_sub_one_mul (s : ℝ) (ξ : Fin n → ℤ) :
    (1 + waveNormSq ξ) ^ (s - 1) * (1 + waveNormSq ξ) = (1 + waveNormSq ξ) ^ s := by
  rw [← Real.rpow_add_one (one_add_pos ξ).ne', sub_add_cancel]

private theorem sq_coord_le (ξ : Fin n → ℤ) (j : Fin n) : (ξ j : ℝ) ^ 2 ≤ waveNormSq ξ := by
  rw [waveNormSq_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)

private theorem norm_two_pi_I (z : ℂ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * z‖ = 2 * Real.pi * ‖z‖ := by
  have hc : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_of_nonneg (by positivity), mul_one]

private theorem norm_two_pi_I_coord (ξ : Fin n → ℤ) (j : Fin n) (z : ℂ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * z‖ = 2 * Real.pi * |(ξ j : ℝ)| * ‖z‖ := by
  rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I), norm_two_pi_I, norm_mul,
    ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]

private theorem bessel_mul_le_of_sq {s t C : ℝ} {c z : ℂ} {ξ : Fin n → ℤ} (hC : 0 ≤ C)
    (h : (1 + waveNormSq ξ) ^ t * ‖c‖ ^ 2 ≤ C ^ 2 * (1 + waveNormSq ξ) ^ s) :
    besselWeight t ξ * ‖c * z‖ ≤ C * (besselWeight s ξ * ‖z‖) := by
  have hc : besselWeight t ξ * ‖c‖ ≤ C * besselWeight s ξ := by
    rw [← sq_le_sq₀ (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
      (mul_nonneg hC (besselWeight_nonneg _ _)), mul_pow, mul_pow, besselWeight_sq,
      besselWeight_sq]
    exact h
  rw [norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (mul_assoc _ _ _)

private def fourierMultZM {n : ℕ} (s t : ℝ) (c : (Fin n → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hc0 : c 0 = 0) (hc : ∀ ξ, c (-ξ) = starRingEnd ℂ (c ξ))
    (hb : ∀ ξ, (1 + waveNormSq ξ) ^ t * ‖c ξ‖ ^ 2 ≤ C ^ 2 * (1 + waveNormSq ξ) ^ s) :
    ToroidalSobolev n s →L[ℝ] ToroidalZeroMean n t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨⟨fun ξ ↦ c ξ * u.coeff ξ, fun ξ ↦ by simp [hc ξ, u.hermitian ξ],
        memℓp_of_forall_le hC fun ξ ↦ bessel_mul_le_of_sq hC (hb ξ)⟩,
        mem_toroidalZeroMeanSubmodule.2 (by simp [hc0])⟩
      map_add' := fun _ _ ↦ Subtype.ext <| ToroidalSobolev.ext <| funext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ Subtype.ext <| ToroidalSobolev.ext <| funext fun _ ↦ by
        simp only [Submodule.coe_smul_of_tower, smul_coeff, RingHom.id_apply]; ring }
    C fun _ ↦ norm_le_of_forall_le hC fun ξ ↦ bessel_mul_le_of_sq hC (hb ξ)

private theorem opNorm_fourierMultZM_le {n : ℕ} (s t : ℝ) (c : (Fin n → ℤ) → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hc0 : c 0 = 0) (hc : ∀ ξ, c (-ξ) = starRingEnd ℂ (c ξ))
    (hb : ∀ ξ, (1 + waveNormSq ξ) ^ t * ‖c ξ‖ ^ 2 ≤ C ^ 2 * (1 + waveNormSq ξ) ^ s) :
    ‖fourierMultZM s t c C hC hc0 hc hb‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

/-- Spectral `j`-th partial derivative `∂_j : H^s_#(𝕋ⁿ) →L[ℝ] Ḣ^(s - 1)_#(𝕋ⁿ)`. -/
def partDeriv (n : ℕ) (s : ℝ) (j : Fin n) :
    ToroidalSobolev n s →L[ℝ] ToroidalZeroMean n (s - 1) :=
  fourierMultZM s (s - 1) (fun ξ ↦ 2 * Real.pi * Complex.I * (ξ j : ℂ)) (2 * Real.pi)
    (by positivity) (by simp)
    (fun ξ ↦ by
      simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_intCast]; ring)
    fun ξ ↦ by
      have hn : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ j : ℂ)‖ = 2 * Real.pi * |(ξ j : ℝ)| := by
        simpa only [mul_one, norm_one] using norm_two_pi_I_coord ξ j 1
      have hm := mul_le_mul_of_nonneg_left
        ((sq_coord_le ξ j).trans (le_add_of_nonneg_left zero_le_one))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ 2)
          (Real.rpow_nonneg (one_add_pos ξ).le (s - 1)))
      rw [hn, mul_pow, sq_abs, ← rpow_sub_one_mul s ξ]; linarith

/-- Definition lemma for `partDeriv`. -/
theorem partDeriv_def (n : ℕ) (s : ℝ) (j : Fin n) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (partDeriv n s j u : ToroidalSobolev n (s - 1)).coeff ξ =
      2 * Real.pi * Complex.I * (ξ j : ℂ) * u.coeff ξ := by rfl

/-- Fourier-coefficient formula for `partDeriv`. -/
@[simp, grind =] theorem partDeriv_coeff (n : ℕ) (s : ℝ) (j : Fin n) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) : (partDeriv n s j u : ToroidalSobolev n (s - 1)).coeff ξ =
      2 * Real.pi * Complex.I * (ξ j : ℂ) * u.coeff ξ := by rfl

/-- Spectral `j`-th partial derivative `∂_j : H^s_#(𝕋ⁿ) →L[ℝ] H^(s - 1)_#(𝕋ⁿ)`. -/
def partDerivSobolev (n : ℕ) (s : ℝ) (j : Fin n) :
    ToroidalSobolev n s →L[ℝ] ToroidalSobolev n (s - 1) :=
  (toroidalZeroMeanSubmodule n (s - 1)).subtypeL.comp (partDeriv n s j)

/-- Definition lemma for `partDerivSobolev`. -/
theorem partDerivSobolev_def (n : ℕ) (s : ℝ) (j : Fin n) :
    partDerivSobolev n s j =
      (toroidalZeroMeanSubmodule n (s - 1)).subtypeL.comp (partDeriv n s j) := by rfl

/-- Fourier-coefficient formula for `partDerivSobolev`. -/
@[simp, grind =] theorem partDerivSobolev_coeff (n : ℕ) (s : ℝ) (j : Fin n)
    (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (partDerivSobolev n s j u).coeff ξ = 2 * Real.pi * Complex.I * (ξ j : ℂ) * u.coeff ξ := by rfl

/-- Operator norm bound `‖partDeriv n s j‖ ≤ 2π`. -/
theorem opNorm_partDeriv_le (n : ℕ) (s : ℝ) (j : Fin n) : ‖partDeriv n s j‖ ≤ 2 * Real.pi :=
  opNorm_fourierMultZM_le s (s - 1) _ (2 * Real.pi) _ _ _ _

/-- Norm bound `‖partDeriv n s j u‖ ≤ 2π ‖u‖`. -/
theorem norm_partDeriv_le (n : ℕ) (s : ℝ) (j : Fin n) (u : ToroidalSobolev n s) :
    ‖partDeriv n s j u‖ ≤ 2 * Real.pi * ‖u‖ :=
  (partDeriv n s j).le_of_opNorm_le (opNorm_partDeriv_le n s j) u

/-- Commutation of `partDeriv` with Sobolev `inclusion` and `zeroMeanInclusion`. -/
theorem partDeriv_inclusion (h : t ≤ s) (j : Fin n) (u : ToroidalSobolev n s) :
    partDeriv n t j (inclusion h u) =
      zeroMeanInclusion (sub_le_sub_right h 1) (partDeriv n s j u) := by
  apply Subtype.ext; ext ξ; simp

/-- Commutation of `partDeriv` with finite-ball spectral truncation `freqTrunc`. -/
theorem partDeriv_freqTrunc (n : ℕ) (s : ℝ) (j : Fin n) (m : ℕ) (u : ToroidalSobolev n s) :
    (partDeriv n s j (freqTrunc n s m u) : ToroidalSobolev n (s - 1)) =
      freqTrunc n (s - 1) m (partDeriv n s j u) := by
  ext ξ; simp only [partDeriv_coeff, freqTrunc_coeff]; split_ifs <;> simp

/-- Symmetry of mixed spectral partial derivatives. -/
theorem partDerivSobolev_comm (n : ℕ) (s : ℝ) (i j : Fin n) (u : ToroidalSobolev n s) :
    partDerivSobolev n (s - 1) i (partDerivSobolev n s j u) =
      partDerivSobolev n (s - 1) j (partDerivSobolev n s i u) := by
  ext ξ; simp only [partDerivSobolev_coeff]; ring

private theorem coord_ite_mul (ξ η : Fin n → ℤ) (j : Fin n) :
    (η j : ℂ) * (if η = ξ then 1 else 0) = (ξ j : ℂ) * (if η = ξ then 1 else 0) := by
  split_ifs with h <;> simp [h]

/-- Explicit action of `partDeriv` on `singleCos`: `∂_j cos(2π ξ·x) = -2π ξ_j sin(2π ξ·x)`. -/
theorem partDeriv_singleCos (n : ℕ) (s : ℝ) (j : Fin n) (ξ : Fin n → ℤ) :
    (partDeriv n s j (singleCos n s ξ) : ToroidalSobolev n (s - 1)) =
      -(2 * Real.pi * (ξ j : ℝ)) • singleSin n (s - 1) ξ := by
  ext η; have h1 := coord_ite_mul ξ η j; have h2 := coord_ite_mul (-ξ) η j
  simp only [Pi.neg_apply, Int.cast_neg] at h2
  simp only [partDeriv_coeff, singleCos_coeff, neg_smul, neg_coeff, smul_coeff, singleSin_coeff,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  linear_combination (Real.pi : ℂ) * Complex.I * h1 + (Real.pi : ℂ) * Complex.I * h2

/-- Explicit action of `partDeriv` on `singleSin`: `∂_j sin(2π ξ·x) = 2π ξ_j cos(2π ξ·x)`. -/
theorem partDeriv_singleSin (n : ℕ) (s : ℝ) (j : Fin n) (ξ : Fin n → ℤ) :
    (partDeriv n s j (singleSin n s ξ) : ToroidalSobolev n (s - 1)) =
      (2 * Real.pi * (ξ j : ℝ)) • singleCos n (s - 1) ξ := by
  ext η; have h1 := coord_ite_mul ξ η j; have h2 := coord_ite_mul (-ξ) η j
  simp only [Pi.neg_apply, Int.cast_neg] at h2
  simp only [partDeriv_coeff, singleSin_coeff, smul_coeff, singleCos_coeff,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  linear_combination -(Real.pi : ℂ) * (Complex.I * Complex.I) * h1 +
    (Real.pi : ℂ) * (Complex.I * Complex.I) * h2 - (Real.pi : ℂ) * (ξ j : ℂ) *
      ((if η = ξ then (1 : ℂ) else 0) + (if η = -ξ then 1 else 0)) * Complex.I_mul_I

/-- Skew-symmetry / integration by parts for `partDerivSobolev` under `dualPairing`. -/
theorem dualPairing_partDeriv (j : Fin n) (u : ToroidalSobolev n s)
    (v : ToroidalSobolev n (1 - s)) :
    dualPairing (partDerivSobolev n s j u) (recast (by ring : 1 - s = -(s - 1)) v) =
      -dualPairing u (recast (by ring : 1 - s - 1 = -s) (partDerivSobolev n (1 - s) j v)) := by
  rw [dualPairing_def, dualPairing_def, ← Complex.neg_re, ← tsum_neg]
  congr 2; ext ξ
  simp only [partDerivSobolev_coeff, recast_coeff, Pi.neg_apply, Int.cast_neg]; ring

/-- `H¹` integration-by-parts specialization of `dualPairing_partDeriv` at `s = 1`. -/
theorem dualPairing_partDeriv_one (j : Fin n) (u v : ToroidalSobolev n 1) :
    dualPairing (recast (sub_self 1) (partDerivSobolev n 1 j u))
        (recast neg_zero.symm (inclusion zero_le_one v)) =
      -dualPairing (inclusion zero_le_one u)
        (recast (by ring : (1 : ℝ) - 1 = -0) (partDerivSobolev n 1 j v)) := by
  rw [dualPairing_def, dualPairing_def, ← Complex.neg_re, ← tsum_neg]
  congr 2; ext ξ
  simp only [recast_coeff, partDerivSobolev_coeff, inclusion_coeff, Pi.neg_apply, Int.cast_neg]
  ring

private theorem hasSum_sum_partDeriv (u : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ 4 * Real.pi ^ 2 * (1 + waveNormSq ξ) ^ (s - 1) * waveNormSq ξ *
        ‖u.coeff ξ‖ ^ 2) (∑ j : Fin n, ‖partDeriv n s j u‖ ^ 2) := by
  have hj (j : Fin n) : HasSum (fun ξ ↦ (1 + waveNormSq ξ) ^ (s - 1) *
      (4 * Real.pi ^ 2 * (ξ j : ℝ) ^ 2 * ‖u.coeff ξ‖ ^ 2)) (‖partDeriv n s j u‖ ^ 2) :=
    (hasSum_norm_sq (partDeriv n s j u).1).congr_fun fun ξ ↦ by
      rw [partDeriv_coeff, norm_two_pi_I_coord, mul_pow, mul_pow, sq_abs]; ring
  refine (hasSum_sum fun j _ ↦ hj j).congr_fun fun ξ ↦ ?_
  rw [waveNormSq_def]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private theorem sum_partDeriv_le (u : ToroidalSobolev n s) :
    ∑ j : Fin n, ‖partDeriv n s j u‖ ^ 2 ≤ (2 * Real.pi * ‖u‖) ^ 2 := by
  have hrhs : HasSum (fun ξ ↦ 4 * Real.pi ^ 2 * ((1 + waveNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2))
      ((2 * Real.pi * ‖u‖) ^ 2) := by
    convert (hasSum_norm_sq u).mul_left (4 * Real.pi ^ 2) using 1; ring
  refine hasSum_le (fun ξ ↦ ?_) (hasSum_sum_partDeriv u) hrhs
  have hle := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Real.rpow_nonneg (one_add_pos ξ).le _)).trans_eq (rpow_sub_one_mul s ξ)
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u.coeff ξ‖))
    (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)]

/-- Scalar spectral gradient `∇ : H^s_#(𝕋ⁿ) →L[ℝ] (Ḣ^(s - 1)_#(𝕋ⁿ))ⁿ`. -/
def sobolevGrad (n : ℕ) (s : ℝ) : ToroidalSobolev n s →L[ℝ] ToroidalVecZeroMean n (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ partDeriv n s j u
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp }
    (2 * Real.pi) fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
      exact sum_partDeriv_le u

/-- Definition lemma for `sobolevGrad`. -/
theorem sobolevGrad_def (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s) :
    sobolevGrad n s u = WithLp.toLp 2 fun j ↦ partDeriv n s j u := by rfl

/-- Coordinate evaluation of `sobolevGrad`. -/
@[simp, grind =] theorem sobolevGrad_apply (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s) (j : Fin n) :
    sobolevGrad n s u j = partDeriv n s j u := by rfl

/-- Exact Fourier Parseval series for `‖sobolevGrad n s u‖ ^ 2`. -/
theorem hasSum_norm_sq_sobolevGrad (u : ToroidalSobolev n s) :
    HasSum (fun ξ ↦ 4 * Real.pi ^ 2 * (1 + waveNormSq ξ) ^ (s - 1) * waveNormSq ξ *
        ‖u.coeff ξ‖ ^ 2) (‖sobolevGrad n s u‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]; exact hasSum_sum_partDeriv u

/-- Dimension-free norm bound `‖sobolevGrad n s u‖ ≤ 2π ‖u‖`. -/
theorem norm_sobolevGrad_le (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s) :
    ‖sobolevGrad n s u‖ ≤ 2 * Real.pi * ‖u‖ :=
  (sobolevGrad n s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) u

/-- Scalar spectral gradient `∇ : H^s_#(𝕋ⁿ) →L[ℝ] (H^(s - 1)_#(𝕋ⁿ))ⁿ` into `ToroidalVec`. -/
def torusGradVec (n : ℕ) (s : ℝ) : ToroidalSobolev n s →L[ℝ] ToroidalVec n (s - 1) :=
  (ToroidalVecZeroMean.toVecCLM n (s - 1)).comp (sobolevGrad n s)

/-- Definition lemma for `torusGradVec`. -/
theorem torusGradVec_def (n : ℕ) (s : ℝ) :
    torusGradVec n s = (ToroidalVecZeroMean.toVecCLM n (s - 1)).comp (sobolevGrad n s) := by rfl

/-- Coordinate evaluation of `torusGradVec`. -/
@[simp, grind =] theorem torusGradVec_apply (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s)
    (j : Fin n) : torusGradVec n s u j = partDerivSobolev n s j u := by
  rw [torusGradVec_def, ContinuousLinearMap.comp_apply, ToroidalVecZeroMean.toVecCLM_apply]; rfl

/-- Vector Jacobian `(∇v)_{j, β} = ∂_j v_β` from `ToroidalVec n s` to `ToroidalMat n (s - 1)`. -/
def vecGrad (n : ℕ) (s : ℝ) : ToroidalVec n s →L[ℝ] ToroidalMat n (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin n × Fin n ↦ partDerivSobolev n s p.1 (v p.2)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 p; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 p; simp }
    (2 * Real.pi) fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine (Finset.sum_le_sum fun β _ ↦ sum_partDeriv_le (v β)).trans_eq ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definition lemma for `vecGrad`. -/
theorem vecGrad_def (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    vecGrad n s v = WithLp.toLp 2 fun p : Fin n × Fin n ↦ partDerivSobolev n s p.1 (v p.2) := by
  rfl

/-- Matrix-entry evaluation of `vecGrad`. -/
@[simp, grind =] theorem vecGrad_apply (n : ℕ) (s : ℝ) (v : ToroidalVec n s) (j β : Fin n) :
    vecGrad n s v (j, β) = partDerivSobolev n s j (v β) := by rfl

/-- Squared Frobenius–Sobolev norm of `vecGrad` equals the sum of component gradient norms. -/
theorem norm_sq_vecGrad_eq_sum_sobolevGrad (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ‖vecGrad n s v‖ ^ 2 = ∑ β : Fin n, ‖sobolevGrad n s (v β)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- Dimension-free norm bound `‖vecGrad n s v‖ ≤ 2π ‖v‖`. -/
theorem norm_vecGrad_le (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ‖vecGrad n s v‖ ≤ 2 * Real.pi * ‖v‖ :=
  (vecGrad n s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) v

private theorem norm_sum_partDeriv_le (v : ToroidalVec n s) :
    ‖∑ j : Fin n, partDeriv n s j (v j)‖ ≤ 2 * Real.pi * ‖v‖ := by
  let d : ToroidalZeroMean n (s - 1) := ∑ j : Fin n, partDeriv n s j (v j)
  have hrhs : HasSum (fun ξ ↦ 4 * Real.pi ^ 2 *
        ∑ j : Fin n, (1 + waveNormSq ξ) ^ s * ‖(v j).coeff ξ‖ ^ 2) ((2 * Real.pi * ‖v‖) ^ 2) := by
    have h := (hasSum_sum (s := Finset.univ) fun j _ ↦ hasSum_norm_sq (v j)).mul_left
      (4 * Real.pi ^ 2)
    rw [← PiLp.norm_sq_eq_of_L2] at h; convert h using 1; ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (hasSum_le (fun ξ ↦ ?_) (hasSum_norm_sq d.1) hrhs)
  have h1 : ‖∑ j : Fin n, (ξ j : ℂ) * (v j).coeff ξ‖ ≤
      ∑ j : Fin n, |(ξ j : ℝ)| * ‖(v j).coeff ξ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs])
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |(ξ j : ℝ)|) (fun j ↦ ‖(v j).coeff ξ‖))
  simp only [sq_abs, ← waveNormSq_def] at hcs
  have hsq := hcs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcoeff : (d : ToroidalSobolev n (s - 1)).coeff ξ =
      2 * Real.pi * Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (v j).coeff ξ := by
    rw [Submodule.coe_sum, sum_coeff]; simp_rw [partDeriv_coeff, mul_assoc, ← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg
    (Real.rpow_nonneg (one_add_pos ξ).le (s - 1)) (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2))
  rw [hcoeff, norm_two_pi_I, mul_pow, Finset.mul_sum]
  simp_rw [← rpow_sub_one_mul s ξ, ← Finset.mul_sum]; linarith

/-- Spectral divergence `div : (H^s_#(𝕋ⁿ))ⁿ →L[ℝ] Ḣ^(s - 1)_#(𝕋ⁿ)` given by `∑ j, ∂_j v_j`. -/
def torusDiv (n : ℕ) (s : ℝ) : ToroidalVec n s →L[ℝ] ToroidalZeroMean n (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∑ j : Fin n, partDeriv n s j (v j)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
    (2 * Real.pi) norm_sum_partDeriv_le

/-- Definition lemma for `torusDiv`. -/
theorem torusDiv_def (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    torusDiv n s v = ∑ j : Fin n, partDeriv n s j (v j) := by rfl

/-- Fourier-coefficient formula for `torusDiv`. -/
@[simp, grind =] theorem torusDiv_coeff (n : ℕ) (s : ℝ) (v : ToroidalVec n s) (ξ : Fin n → ℤ) :
    (torusDiv n s v : ToroidalSobolev n (s - 1)).coeff ξ =
      2 * Real.pi * Complex.I * ∑ j : Fin n, (ξ j : ℂ) * (v j).coeff ξ := by
  rw [torusDiv_def, Submodule.coe_sum, sum_coeff]
  simp_rw [partDeriv_coeff, mul_assoc, ← Finset.mul_sum]

/-- Dimension-free norm bound `‖torusDiv n s v‖ ≤ 2π ‖v‖`. -/
theorem norm_torusDiv_le (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ‖torusDiv n s v‖ ≤ 2 * Real.pi * ‖v‖ := norm_sum_partDeriv_le v

/-- Coordinatewise integration by parts for `torusDiv` against `φ : ToroidalSobolev n (1 - s)`. -/
theorem dualPairing_torusDiv (v : ToroidalVec n s) (φ : ToroidalSobolev n (1 - s)) :
    dualPairing (torusDiv n s v : ToroidalSobolev n (s - 1))
        (recast (by ring : 1 - s = -(s - 1)) φ) =
      -∑ j : Fin n, dualPairing (v j)
        (recast (by ring : 1 - s - 1 = -s) (partDerivSobolev n (1 - s) j φ)) := by
  rw [← dualPairingCLM_apply, torusDiv_def, Submodule.coe_sum, map_sum, FunLike.coe_sum,
    Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [partDerivSobolev_def] using dualPairing_partDeriv j (v j) φ

/-- Integration by parts intertwining `torusDiv` and `-torusGradVec` across regularity `s : ℝ`. -/
theorem dualPairing_torusDiv_eq_neg_vecDualPairing_torusGrad (v : ToroidalVec n s)
    (φ : ToroidalSobolev n (1 - s)) :
    dualPairing (torusDiv n s v : ToroidalSobolev n (s - 1))
        (recast (by ring : 1 - s = -(s - 1)) φ) =
      -vecDualPairing v (WithLp.toLp 2 fun j ↦
        recast (by ring : 1 - s - 1 = -s) (torusGradVec n (1 - s) φ j)) := by
  rw [dualPairing_torusDiv, vecDualPairing_def]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- `H¹` integration-by-parts specialization of `torusDiv` against `q : ToroidalSobolev n 1`. -/
theorem dualPairing_torusDiv_one (v : ToroidalVec n 1) (q : ToroidalSobolev n 1) :
    dualPairing (recast (sub_self 1) (torusDiv n 1 v : ToroidalSobolev n (1 - 1)))
        (recast neg_zero.symm (inclusion zero_le_one q)) =
      -vecDualPairing (vecInclusion zero_le_one v)
        (WithLp.toLp 2 fun j ↦ recast (by ring : (1 : ℝ) - 1 = -0) (torusGradVec n 1 q j)) := by
  rw [← dualPairingCLM_apply, torusDiv_def, Submodule.coe_sum, map_sum, map_sum, FunLike.coe_sum,
    Finset.sum_apply, vecDualPairing_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [vecInclusion_apply, torusGradVec_apply, dualPairingCLM_apply]
  exact dualPairing_partDeriv_one j (v j) q

private theorem norm_matT {t : ℝ} (M : ToroidalMat n t) :
    ‖WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.swap)‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]; rfl

private def matTranspose (n : ℕ) (t : ℝ) : ToroidalMat n t →L[ℝ] ToroidalMat n t :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ WithLp.toLp 2 fun p : Fin n × Fin n ↦ M p.swap
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 p; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 p; simp }
    1 fun M ↦ by
      change ‖WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.swap)‖ ≤ _; rw [one_mul, norm_matT]

/-- Symmetric strain tensor `D(v)_{j, β} = (1 / 2) (∂_j v_β + ∂_β v_j)`. -/
def symmGrad (n : ℕ) (s : ℝ) : ToroidalVec n s →L[ℝ] ToroidalMat n (s - 1) :=
  (1 / 2 : ℝ) • (vecGrad n s + (matTranspose n (s - 1)).comp (vecGrad n s))

/-- Definition lemma for `symmGrad`. -/
theorem symmGrad_def (n : ℕ) (s : ℝ) (v : ToroidalVec n s) (j β : Fin n) :
    symmGrad n s v (j, β) =
      (1 / 2 : ℝ) • (partDerivSobolev n s j (v β) + partDerivSobolev n s β (v j)) := by rfl

/-- Matrix-entry evaluation of `symmGrad`. -/
@[simp, grind =] theorem symmGrad_apply (n : ℕ) (s : ℝ) (v : ToroidalVec n s) (j β : Fin n) :
    symmGrad n s v (j, β) =
      (1 / 2 : ℝ) • (partDerivSobolev n s j (v β) + partDerivSobolev n s β (v j)) := by rfl

/-- Index symmetry of the symmetric strain tensor `symmGrad`. -/
theorem symmGrad_swap (n : ℕ) (s : ℝ) (v : ToroidalVec n s) (j β : Fin n) :
    symmGrad n s v (j, β) = symmGrad n s v (β, j) := by simp only [symmGrad_apply, add_comm]

/-- Pointwise norm contraction `‖symmGrad n s v‖ ≤ ‖vecGrad n s v‖`. -/
theorem norm_symmGrad_le (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ‖symmGrad n s v‖ ≤ ‖vecGrad n s v‖ := by
  have hT : ‖matTranspose n (s - 1) (vecGrad n s v)‖ = ‖vecGrad n s v‖ := norm_matT _
  change ‖(1 / 2 : ℝ) • (vecGrad n s v + matTranspose n (s - 1) (vecGrad n s v))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [norm_add_le (vecGrad n s v) (matTranspose n (s - 1) (vecGrad n s v))]

/-- Trace identity `∑ j, symmGrad n s v (j, j) = torusDiv n s v`. -/
theorem sum_diag_symmGrad (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ∑ j : Fin n, symmGrad n s v (j, j) = (torusDiv n s v : ToroidalSobolev n (s - 1)) := by
  rw [torusDiv_def, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext ξ
  simp only [symmGrad_apply, smul_coeff, add_coeff, partDerivSobolev_coeff, partDeriv_coeff]
  push_cast; ring

/-- Negative spectral Laplacian `-Δ : H^s_#(𝕋ⁿ) →L[ℝ] Ḣ^(s - 2)_#(𝕋ⁿ)`. -/
def torusNegLaplacian (n : ℕ) (s : ℝ) :
    ToroidalSobolev n s →L[ℝ] ToroidalZeroMean n (s - 2) :=
  fourierMultZM s (s - 2) (fun ξ ↦ (4 * Real.pi ^ 2 * waveNormSq ξ : ℂ)) (4 * Real.pi ^ 2)
    (by positivity) (by simp [waveNormSq_zero])
    (fun ξ ↦ by
      have hc : ∀ η : Fin n → ℤ, (4 * Real.pi ^ 2 * waveNormSq η : ℂ) =
          ((4 * Real.pi ^ 2 * waveNormSq η : ℝ) : ℂ) := fun _ ↦ by push_cast; rfl
      rw [hc (-ξ), hc ξ, waveNormSq_neg, Complex.conj_ofReal])
    fun ξ ↦ by
      have hc : (4 * Real.pi ^ 2 * waveNormSq ξ : ℂ) =
          ((4 * Real.pi ^ 2 * waveNormSq ξ : ℝ) : ℂ) := by push_cast; rfl
      have hr : (1 + waveNormSq ξ) ^ (s - 2) * (1 + waveNormSq ξ) ^ 2 =
          (1 + waveNormSq ξ) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (one_add_pos ξ), Nat.cast_ofNat, sub_add_cancel]
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (waveNormSq_nonneg ξ) (le_add_of_nonneg_left zero_le_one) 2)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (4 * Real.pi ^ 2) ^ 2)
          (Real.rpow_nonneg (one_add_pos ξ).le (s - 2)))
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (waveNormSq_nonneg ξ)), mul_pow, ← hr]; linarith

/-- Definition lemma for `torusNegLaplacian`. -/
theorem torusNegLaplacian_def (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (torusNegLaplacian n s u : ToroidalSobolev n (s - 2)).coeff ξ =
      (4 * Real.pi ^ 2 * waveNormSq ξ : ℂ) * u.coeff ξ := by rfl

/-- Fourier-coefficient formula for `torusNegLaplacian`. -/
@[simp, grind =] theorem torusNegLaplacian_coeff (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) : (torusNegLaplacian n s u : ToroidalSobolev n (s - 2)).coeff ξ =
      (4 * Real.pi ^ 2 * waveNormSq ξ : ℂ) * u.coeff ξ := by rfl

/-- Dimension-free norm bound `‖torusNegLaplacian n s u‖ ≤ 4π² ‖u‖`. -/
theorem norm_torusNegLaplacian_le (n : ℕ) (s : ℝ) (u : ToroidalSobolev n s) :
    ‖torusNegLaplacian n s u‖ ≤ 4 * Real.pi ^ 2 * ‖u‖ :=
  (torusNegLaplacian n s).le_of_opNorm_le
    (opNorm_fourierMultZM_le s (s - 2) _ (4 * Real.pi ^ 2) _ _ _ _) u

/-- Operator factorization `-Δu = -∑ j, ∂_j (∂_j u)` (up to `s - 1 - 1 = s - 2`). -/
theorem torusNegLaplacian_eq_neg_sum_partDerivSobolev (n : ℕ) (s : ℝ)
    (u : ToroidalSobolev n s) :
    (torusNegLaplacian n s u : ToroidalSobolev n (s - 2)) =
      recast (by ring : s - 1 - 1 = s - 2)
        (-∑ j : Fin n, partDerivSobolev n (s - 1) j (partDerivSobolev n s j u)) := by
  ext ξ; rw [recast_coeff, torusNegLaplacian_coeff, neg_coeff, sum_coeff, waveNormSq_def]
  simp only [partDerivSobolev_coeff, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination 4 * (Real.pi : ℂ) ^ 2 * (ξ j : ℂ) ^ 2 * u.coeff ξ * Complex.I_mul_I

end DifferentialOperators

/-! ### 2. Zero-Mean Gradient Norm Equivalence and First Korn Identity -/

section GradientAndKorn
variable {n : ℕ} {s : ℝ}

/-- Poincaré-type lower bound `2π² ‖g‖² ≤ ‖∇g‖²` on `ToroidalZeroMean n s`. -/
theorem two_pi_sq_mul_norm_sq_le_sobolevGrad (g : ToroidalZeroMean n s) :
    2 * Real.pi ^ 2 * ‖g‖ ^ 2 ≤ ‖sobolevGrad n s (g : ToroidalSobolev n s)‖ ^ 2 := by
  refine hasSum_le (fun ξ ↦ ?_)
    (ToroidalZeroMean.norm_subtype g ▸ (hasSum_norm_sq g.1).mul_left (2 * Real.pi ^ 2))
    (hasSum_norm_sq_sobolevGrad g.1)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hhalf := half_rhoWeight_sq_le_waveNormSq hξ
    rw [rhoWeight_def, Real.sq_sqrt (one_add_pos ξ).le] at hhalf
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
        (Real.rpow_nonneg (one_add_pos ξ).le (s - 1))))
      (sq_nonneg ‖(g : ToroidalSobolev n s).coeff ξ‖)
    rw [← rpow_sub_one_mul s ξ]; linarith

/-- Upper gradient norm bound `‖∇g‖² ≤ 4π² ‖g‖²` on `ToroidalZeroMean n s`. -/
theorem norm_sq_sobolevGrad_le_four_pi_sq (g : ToroidalZeroMean n s) :
    ‖sobolevGrad n s (g : ToroidalSobolev n s)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖g‖ ^ 2 := by
  refine hasSum_le (fun ξ ↦ ?_) (hasSum_norm_sq_sobolevGrad g.1)
    (ToroidalZeroMean.norm_subtype g ▸ (hasSum_norm_sq g.1).mul_left (4 * Real.pi ^ 2))
  have hup := waveNormSq_le_rhoWeight_sq ξ
  rw [rhoWeight_def, Real.sq_sqrt (one_add_pos ξ).le] at hup
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
      (Real.rpow_nonneg (one_add_pos ξ).le (s - 1))))
    (sq_nonneg ‖(g : ToroidalSobolev n s).coeff ξ‖)
  rw [← rpow_sub_one_mul s ξ]; linarith

/-- Vector Poincaré-type lower bound `2π² ‖v‖² ≤ ‖∇v‖²` on `ToroidalVecZeroMean n s`. -/
theorem two_pi_sq_mul_norm_sq_le_vecGrad (v : ToroidalVecZeroMean n s) :
    2 * Real.pi ^ 2 * ‖v‖ ^ 2 ≤ ‖vecGrad n s (ToroidalVecZeroMean.toVecCLM n s v)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, norm_sq_vecGrad_eq_sum_sobolevGrad]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [ToroidalVecZeroMean.toVecCLM_apply]; exact two_pi_sq_mul_norm_sq_le_sobolevGrad (v β)

/-- Vector upper gradient bound `‖∇v‖² ≤ 4π² ‖v‖²` on `ToroidalVecZeroMean n s`. -/
theorem norm_sq_vecGrad_le_four_pi_sq (v : ToroidalVecZeroMean n s) :
    ‖vecGrad n s (ToroidalVecZeroMean.toVecCLM n s v)‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_vecGrad_eq_sum_sobolevGrad, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [ToroidalVecZeroMean.toVecCLM_apply]; exact norm_sq_sobolevGrad_le_four_pi_sq (v β)

private theorem sum_symm_norm_sq_complex (k : Fin n → ℝ) (c : Fin n → ℂ) :
    ∑ j : Fin n, ∑ β : Fin n, ‖(k j : ℂ) * c β + (k β : ℂ) * c j‖ ^ 2 =
      2 * (∑ j : Fin n, k j ^ 2) * (∑ β : Fin n, ‖c β‖ ^ 2) +
        2 * ‖∑ j : Fin n, (k j : ℂ) * c j‖ ^ 2 := by
  have hreal (x : Fin n → ℝ) :
      ∑ j : Fin n, ∑ β : Fin n, (k j * x β + k β * x j) ^ 2 =
        2 * (∑ j : Fin n, k j ^ 2) * (∑ β : Fin n, x β ^ 2) +
          2 * (∑ j : Fin n, k j * x j) ^ 2 := by
    simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      show ∀ j β : Fin n, 2 * (k j * x β) * (k β * x j) = 2 * ((k j * x j) * (k β * x β))
        from fun _ _ ↦ by ring, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hnorm, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Finset.sum_add_distrib, hreal, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  linarith [Finset.sum_add_distrib (s := Finset.univ)
    (f := fun β : Fin n ↦ (c β).re ^ 2) (g := fun β : Fin n ↦ (c β).im ^ 2)]

/-- **Exact Fourier First Korn Identity**:
`2 * ‖symmGrad n s v‖ ^ 2 = ‖vecGrad n s v‖ ^ 2 + ‖torusDiv n s v‖ ^ 2`. -/
theorem two_mul_norm_sq_symmGrad_eq (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    2 * ‖symmGrad n s v‖ ^ 2 = ‖vecGrad n s v‖ ^ 2 + ‖torusDiv n s v‖ ^ 2 := by
  have hsymm : HasSum (fun ξ ↦ 2 * ∑ p : Fin n × Fin n,
        (1 + waveNormSq ξ) ^ (s - 1) * ‖(symmGrad n s v p).coeff ξ‖ ^ 2)
      (2 * ‖symmGrad n s v‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (hasSum_sum fun p _ ↦ hasSum_norm_sq (symmGrad n s v p)).mul_left 2
  have hvec : HasSum (fun ξ ↦ ∑ p : Fin n × Fin n,
        (1 + waveNormSq ξ) ^ (s - 1) * ‖(vecGrad n s v p).coeff ξ‖ ^ 2)
      (‖vecGrad n s v‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]; exact hasSum_sum fun p _ ↦ hasSum_norm_sq (vecGrad n s v p)
  refine hsymm.unique ((hvec.add (hasSum_norm_sq (torusDiv n s v).1)).congr_fun fun ξ ↦ ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs_t (j β : Fin n) : ‖(symmGrad n s v (j, β)).coeff ξ‖ ^ 2 =
      Real.pi ^ 2 * ‖((ξ j : ℝ) : ℂ) * (v β).coeff ξ + ((ξ β : ℝ) : ℂ) * (v j).coeff ξ‖ ^ 2 := by
    have heq : (symmGrad n s v (j, β)).coeff ξ = (Real.pi : ℂ) * Complex.I *
        (((ξ j : ℝ) : ℂ) * (v β).coeff ξ + ((ξ β : ℝ) : ℂ) * (v j).coeff ξ) := by
      simp only [symmGrad_apply, smul_coeff, add_coeff, partDerivSobolev_coeff,
        Complex.ofReal_intCast]; push_cast; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_nonneg, mul_one, mul_pow]
  have hv_t (j β : Fin n) : ‖(vecGrad n s v (j, β)).coeff ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * ((ξ j : ℝ) ^ 2 * ‖(v β).coeff ξ‖ ^ 2) := by
    rw [vecGrad_apply, partDerivSobolev_coeff, norm_two_pi_I_coord, mul_pow, mul_pow, sq_abs]
    ring
  have hd_t : ‖(torusDiv n s v : ToroidalSobolev n (s - 1)).coeff ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * ‖∑ j : Fin n, ((ξ j : ℝ) : ℂ) * (v j).coeff ξ‖ ^ 2 := by
    rw [torusDiv_coeff, norm_two_pi_I]; simp only [Complex.ofReal_intCast]; ring
  simp_rw [hs_t, hv_t, hd_t, ← Finset.mul_sum, ← Finset.sum_mul, sum_symm_norm_sq_complex]; ring

/-- **Periodic First Korn Inequality**: `‖vecGrad n s v‖ ^ 2 ≤ 2 * ‖symmGrad n s v‖ ^ 2`. -/
theorem norm_sq_vecGrad_le_two_mul_symmGrad (n : ℕ) (s : ℝ) (v : ToroidalVec n s) :
    ‖vecGrad n s v‖ ^ 2 ≤ 2 * ‖symmGrad n s v‖ ^ 2 := by
  linarith [two_mul_norm_sq_symmGrad_eq n s v, sq_nonneg ‖torusDiv n s v‖]

end GradientAndKorn

/-! ### 3. Solenoidal Space, Divergence Right-Inverse, Leray Projection, and Inf–Sup -/

section SolenoidalAndInfSup

/-- Closed divergence-free submodule `toroidalSolenoidalSubmodule n s ⊆ ToroidalVecZeroMean n s`.
-/
def toroidalSolenoidalSubmodule (n : ℕ) (s : ℝ) : Submodule ℝ (ToroidalVecZeroMean n s) :=
  LinearMap.ker ((torusDiv n s).comp (ToroidalVecZeroMean.toVecCLM n s)).toLinearMap

/-- `toroidalSolenoidalSubmodule n s` is closed in `ToroidalVecZeroMean n s`. -/
theorem isClosed_toroidalSolenoidalSubmodule (n : ℕ) (s : ℝ) :
    IsClosed (toroidalSolenoidalSubmodule n s : Set (ToroidalVecZeroMean n s)) :=
  ContinuousLinearMap.isClosed_ker ((torusDiv n s).comp (ToroidalVecZeroMean.toVecCLM n s))

instance instCompleteSpaceToroidalSolenoidalSubmodule (n : ℕ) (s : ℝ) :
    CompleteSpace (toroidalSolenoidalSubmodule n s) :=
  (isClosed_toroidalSolenoidalSubmodule n s).completeSpace_coe

/-- The divergence-free zero-mean toroidal Sobolev Hilbert space `Ḣ^s_σ(𝕋ⁿ)`. -/
abbrev ToroidalSolenoidal (n : ℕ) (s : ℝ) : Type := ↥(toroidalSolenoidalSubmodule n s)

/-- Canonical isometric embedding `ToroidalSolenoidal n s →L[ℝ] ToroidalVecZeroMean n s`. -/
def ToroidalSolenoidal.toVecZeroMeanCLM (n : ℕ) (s : ℝ) :
    ToroidalSolenoidal n s →L[ℝ] ToroidalVecZeroMean n s :=
  (toroidalSolenoidalSubmodule n s).subtypeL

/-- Definition lemma for `ToroidalSolenoidal.toVecZeroMeanCLM`. -/
theorem ToroidalSolenoidal.toVecZeroMeanCLM_def (n : ℕ) (s : ℝ) :
    ToroidalSolenoidal.toVecZeroMeanCLM n s = (toroidalSolenoidalSubmodule n s).subtypeL := by rfl

/-- Evaluation of `ToroidalSolenoidal.toVecZeroMeanCLM`. -/
@[simp, grind =] theorem ToroidalSolenoidal.toVecZeroMeanCLM_apply {n : ℕ} {s : ℝ}
    (w : ToroidalSolenoidal n s) :
    ToroidalSolenoidal.toVecZeroMeanCLM n s w = (w : ToroidalVecZeroMean n s) := by rfl

/-- Canonical isometric embedding `ToroidalSolenoidal n s →L[ℝ] ToroidalVec n s`. -/
def ToroidalSolenoidal.toVecCLM (n : ℕ) (s : ℝ) :
    ToroidalSolenoidal n s →L[ℝ] ToroidalVec n s :=
  (ToroidalVecZeroMean.toVecCLM n s).comp (ToroidalSolenoidal.toVecZeroMeanCLM n s)

/-- Definition lemma for `ToroidalSolenoidal.toVecCLM`. -/
theorem ToroidalSolenoidal.toVecCLM_def (n : ℕ) (s : ℝ) :
    ToroidalSolenoidal.toVecCLM n s =
      (ToroidalVecZeroMean.toVecCLM n s).comp (ToroidalSolenoidal.toVecZeroMeanCLM n s) := by rfl

/-- Coordinate evaluation of `ToroidalSolenoidal.toVecCLM`. -/
@[simp, grind =] theorem ToroidalSolenoidal.toVecCLM_apply {n : ℕ} {s : ℝ}
    (w : ToroidalSolenoidal n s) (j : Fin n) : ToroidalSolenoidal.toVecCLM n s w j =
      ((w : ToroidalVecZeroMean n s) j : ToroidalSobolev n s) := by
  simp [ToroidalSolenoidal.toVecCLM_def]

/-- Fourier incompressibility characterization of `toroidalSolenoidalSubmodule n s`. -/
@[simp, grind =] theorem mem_toroidalSolenoidalSubmodule_iff {n : ℕ} {s : ℝ}
    {w : ToroidalVecZeroMean n s} : w ∈ toroidalSolenoidalSubmodule n s ↔
      ∀ ξ : Fin n → ℤ, ∑ j : Fin n, (ξ j : ℂ) * (w j : ToroidalSobolev n s).coeff ξ = 0 := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero
  change torusDiv n s (ToroidalVecZeroMean.toVecCLM n s w) = 0 ↔ _
  rw [Subtype.ext_iff, ToroidalSobolev.ext_iff, funext_iff]
  refine forall_congr' fun ξ ↦ ?_
  rw [ZeroMemClass.coe_zero, zero_coeff, torusDiv_coeff]
  simp only [ToroidalVecZeroMean.toVecCLM_apply, mul_eq_zero, hc, false_or]

/-- Continuous solenoidal inclusion `ToroidalSolenoidal n s →L[ℝ] ToroidalSolenoidal n t`. -/
def solenoidalInclusion {n : ℕ} {t s : ℝ} (h : t ≤ s) :
    ToroidalSolenoidal n s →L[ℝ] ToroidalSolenoidal n t :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨vecZeroMeanInclusion h w.1,
        mem_toroidalSolenoidalSubmodule_iff.2 fun ξ ↦ by
          simpa using (mem_toroidalSolenoidalSubmodule_iff.1 w.2) ξ⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (vecZeroMeanInclusion h) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (vecZeroMeanInclusion h) c u.1) }
    1 fun w ↦ by rw [one_mul]; exact norm_vecZeroMeanInclusion_le h w.1

/-- Definition lemma for `solenoidalInclusion`. -/
theorem solenoidalInclusion_def {n : ℕ} {t s : ℝ} (h : t ≤ s) (w : ToroidalSolenoidal n s) :
    (solenoidalInclusion h w : ToroidalVecZeroMean n t) = vecZeroMeanInclusion h w.1 := by rfl

/-- Coercion of `solenoidalInclusion`. -/
@[simp, grind =] theorem solenoidalInclusion_coe {n : ℕ} {t s : ℝ} (h : t ≤ s)
    (w : ToroidalSolenoidal n s) :
    (solenoidalInclusion h w : ToroidalVecZeroMean n t) = vecZeroMeanInclusion h w.1 := by rfl

private def divRightInvMul {n : ℕ} (j : Fin n) (ξ : Fin n → ℤ) : ℂ :=
  if ξ = 0 then 0 else Complex.I * (ξ j : ℂ) / (2 * Real.pi * waveNormSq ξ)

private theorem norm_divRightInvMul_sq {n : ℕ} (j : Fin n) {ξ : Fin n → ℤ} (hξ : ξ ≠ 0) :
    ‖divRightInvMul j ξ‖ ^ 2 = (ξ j : ℝ) ^ 2 / (4 * Real.pi ^ 2 * waveNormSq ξ ^ 2) := by
  have hWpos : 0 < waveNormSq ξ := zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)
  have hcast : (2 * Real.pi * waveNormSq ξ : ℂ) =
      ((2 * Real.pi * waveNormSq ξ : ℝ) : ℂ) := by push_cast; rfl
  rw [divRightInvMul, ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim), hcast, norm_div, norm_mul,
    Complex.norm_I, one_mul, ← Complex.ofReal_intCast, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity) hWpos.le), div_pow, sq_abs]
  ring

private def divRightInvCoord (n : ℕ) (s : ℝ) (j : Fin n) :
    ToroidalZeroMean n (s - 1) →L[ℝ] ToroidalZeroMean n s :=
  (fourierMultZM (s - 1) s (divRightInvMul j) 1 zero_le_one (by simp [divRightInvMul])
    (fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ; simp [divRightInvMul]
      · have hc : ∀ η : Fin n → ℤ, (2 * Real.pi * waveNormSq η : ℂ) =
            ((2 * Real.pi * waveNormSq η : ℝ) : ℂ) := fun _ ↦ by push_cast; rfl
        simp only [divRightInvMul, hξ, neg_ne_zero.2 hξ, ite_false, Pi.neg_apply, Int.cast_neg,
          waveNormSq_neg, hc ξ, map_div₀, map_mul, Complex.conj_I, map_intCast,
          Complex.conj_ofReal]; ring)
    fun ξ ↦ by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp only [divRightInvMul, ite_true, norm_zero, sq, mul_zero, one_mul]
        exact Real.rpow_nonneg (one_add_pos 0).le (s - 1)
      · have hW1 := waveNormSq_pos_of_ne_zero hξ; have hc := sq_coord_le ξ j
        have hw : (1 + waveNormSq ξ) * (ξ j : ℝ) ^ 2 ≤ 4 * Real.pi ^ 2 * waveNormSq ξ ^ 2 :=
          (by nlinarith : (1 + waveNormSq ξ) * (ξ j : ℝ) ^ 2 ≤ 2 * waveNormSq ξ ^ 2).trans
            (mul_le_mul_of_nonneg_right (by nlinarith [Real.two_le_pi]) (sq_nonneg _))
        have h1 : (1 + waveNormSq ξ) * ((ξ j : ℝ) ^ 2 / (4 * Real.pi ^ 2 * waveNormSq ξ ^ 2)) ≤
            1 := by rw [mul_div_assoc']; exact div_le_one_of_le₀ hw (by positivity)
        rw [norm_divRightInvMul_sq j hξ, ← rpow_sub_one_mul s ξ, mul_assoc, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_pos ξ).le (s - 1))
        |>.trans_eq (mul_one _)).comp (toroidalZeroMeanSubmodule n (s - 1)).subtypeL

private theorem sum_divRightInvCoord_le {n : ℕ} {s : ℝ} (q : ToroidalZeroMean n (s - 1)) :
    ∑ j : Fin n, ‖divRightInvCoord n s j q‖ ^ 2 ≤
      ((1 / (Real.sqrt 2 * Real.pi)) * ‖q‖) ^ 2 := by
  have hrhs : HasSum (fun ξ ↦ (1 / (2 * Real.pi ^ 2)) *
        ((1 + waveNormSq ξ) ^ (s - 1) * ‖(q : ToroidalSobolev n (s - 1)).coeff ξ‖ ^ 2))
      (((1 / (Real.sqrt 2 * Real.pi)) * ‖q‖) ^ 2) := by
    have h := (hasSum_norm_sq q.1).mul_left (1 / (2 * Real.pi ^ 2))
    rw [ToroidalZeroMean.norm_subtype] at h
    convert h using 1; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, one_pow]
  refine hasSum_le (fun ξ ↦ ?_) (hasSum_sum fun j _ ↦ hasSum_norm_sq (divRightInvCoord n s j q).1)
    hrhs
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hW1 := waveNormSq_pos_of_ne_zero hξ
    have hWpos : 0 < waveNormSq ξ := zero_lt_one.trans_le hW1
    have hterm (j : Fin n) : ‖(divRightInvCoord n s j q : ToroidalSobolev n s).coeff ξ‖ ^ 2 =
        ((ξ j : ℝ) ^ 2 / (4 * Real.pi ^ 2 * waveNormSq ξ ^ 2)) *
          ‖(q : ToroidalSobolev n (s - 1)).coeff ξ‖ ^ 2 := by
      change ‖divRightInvMul j ξ * (q : ToroidalSobolev n (s - 1)).coeff ξ‖ ^ 2 = _
      rw [norm_mul, mul_pow, norm_divRightInvMul_sq j hξ]
    have hsum_eq : (∑ j : Fin n, (1 + waveNormSq ξ) ^ s *
          ‖(divRightInvCoord n s j q : ToroidalSobolev n s).coeff ξ‖ ^ 2) =
        ((1 + waveNormSq ξ) / (4 * Real.pi ^ 2 * waveNormSq ξ)) *
          ((1 + waveNormSq ξ) ^ (s - 1) * ‖(q : ToroidalSobolev n (s - 1)).coeff ξ‖ ^ 2) := by
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv, ← Finset.sum_mul,
        ← waveNormSq_def, ← rpow_sub_one_mul s ξ]
      field_simp [hWpos.ne', Real.pi_ne_zero]
    have hfrac : (1 + waveNormSq ξ) / (4 * Real.pi ^ 2 * waveNormSq ξ) ≤
        1 / (2 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right hfrac
      (mul_nonneg (Real.rpow_nonneg (one_add_pos ξ).le _) (sq_nonneg _))

/-- Fourier right-inverse `R = ∇(-Δ)⁻¹ : Ḣ^(s - 1)_#(𝕋ⁿ) →L[ℝ] (Ḣ^s_#(𝕋ⁿ))ⁿ`. -/
def divRightInv (n : ℕ) (s : ℝ) :
    ToroidalZeroMean n (s - 1) →L[ℝ] ToroidalVecZeroMean n s :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ WithLp.toLp 2 fun j ↦ divRightInvCoord n s j q
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective 2; ext1 j; simp }
    (1 / (Real.sqrt 2 * Real.pi)) fun q ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2]
      exact sum_divRightInvCoord_le q

/-- Definition lemma for `divRightInv`. -/
theorem divRightInv_def (n : ℕ) (s : ℝ) (q : ToroidalZeroMean n (s - 1)) (j : Fin n)
    (ξ : Fin n → ℤ) : (divRightInv n s q j : ToroidalSobolev n s).coeff ξ =
      if ξ = 0 then 0 else (Complex.I * (ξ j : ℂ) / (2 * Real.pi * waveNormSq ξ)) *
        (q : ToroidalSobolev n (s - 1)).coeff ξ := by
  change divRightInvMul j ξ * (q : ToroidalSobolev n (s - 1)).coeff ξ = _
  rw [divRightInvMul]; split_ifs <;> simp

/-- Fourier-coefficient formula for `divRightInv`. -/
@[simp, grind =] theorem divRightInv_coeff (n : ℕ) (s : ℝ) (q : ToroidalZeroMean n (s - 1))
    (j : Fin n) (ξ : Fin n → ℤ) : (divRightInv n s q j : ToroidalSobolev n s).coeff ξ =
      if ξ = 0 then 0 else (Complex.I * (ξ j : ℂ) / (2 * Real.pi * waveNormSq ξ)) *
        (q : ToroidalSobolev n (s - 1)).coeff ξ := divRightInv_def n s q j ξ

/-- Pointwise norm bound `‖divRightInv n s q‖ ≤ (1 / (√2 * π)) * ‖q‖`. -/
theorem norm_divRightInv_le (n : ℕ) (s : ℝ) (q : ToroidalZeroMean n (s - 1)) :
    ‖divRightInv n s q‖ ≤ (1 / (Real.sqrt 2 * Real.pi)) * ‖q‖ :=
  (divRightInv n s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) q

/-- Right-inverse identity `torusDiv (divRightInv q) = -q` on `ToroidalZeroMean n (s - 1)`. -/
@[simp] theorem torusDiv_divRightInv (n : ℕ) (s : ℝ) (q : ToroidalZeroMean n (s - 1)) :
    torusDiv n s (ToroidalVecZeroMean.toVecCLM n s (divRightInv n s q)) = -q := by
  apply Subtype.ext; ext ξ
  rw [torusDiv_coeff, NegMemClass.coe_neg, neg_coeff]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [coeff_zero_eq_zero q]
  · have hWne : (waveNormSq ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)).ne'
    have hden : 2 * (Real.pi : ℂ) * (waveNormSq ξ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) hWne
    simp only [ToroidalVecZeroMean.toVecCLM_apply, divRightInv_coeff, hξ, ite_false]
    have hsum : (∑ j : Fin n, (ξ j : ℂ) *
        (Complex.I * (ξ j : ℂ) / (2 * (Real.pi : ℂ) * (waveNormSq ξ : ℂ)) *
          (q : ToroidalSobolev n (s - 1)).coeff ξ)) =
        (waveNormSq ξ : ℂ) * (Complex.I / (2 * (Real.pi : ℂ) * (waveNormSq ξ : ℂ)) *
          (q : ToroidalSobolev n (s - 1)).coeff ξ) := by
      rw [waveNormSq_def, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.ofReal_intCast]; ring
    rw [hsum]; field_simp [hden]
    linear_combination (q : ToroidalSobolev n (s - 1)).coeff ξ * Complex.I_mul_I

private def lerayAmbientCLM (n : ℕ) (s : ℝ) :
    ToroidalVecZeroMean n s →L[ℝ] ToroidalVecZeroMean n s :=
  ContinuousLinearMap.id ℝ (ToroidalVecZeroMean n s) +
    (divRightInv n s).comp ((torusDiv n s).comp (ToroidalVecZeroMean.toVecCLM n s))

/-- Leray–Helmholtz orthogonal projection `ℙ : (Ḣ^s_#(𝕋ⁿ))ⁿ →L[ℝ] Ḣ^s_σ(𝕋ⁿ)`. -/
def lerayProj (n : ℕ) (s : ℝ) : ToroidalVecZeroMean n s →L[ℝ] ToroidalSolenoidal n s :=
  (lerayAmbientCLM n s).codRestrict (toroidalSolenoidalSubmodule n s) fun v ↦ by
    change torusDiv n s (ToroidalVecZeroMean.toVecCLM n s (lerayAmbientCLM n s v)) = 0
    simp [lerayAmbientCLM]

/-- Definition lemma for `lerayProj`. -/
theorem lerayProj_def (n : ℕ) (s : ℝ) (v : ToroidalVecZeroMean n s) :
    (lerayProj n s v : ToroidalVecZeroMean n s) =
      v + divRightInv n s (torusDiv n s (ToroidalVecZeroMean.toVecCLM n s v)) := by rfl

/-- Fourier-coefficient formula for `lerayProj`. -/
@[simp, grind =] theorem lerayProj_coeff (n : ℕ) (s : ℝ) (v : ToroidalVecZeroMean n s)
    (j : Fin n) (ξ : Fin n → ℤ) :
    (((lerayProj n s v : ToroidalVecZeroMean n s) j : ToroidalZeroMean n s) :
        ToroidalSobolev n s).coeff ξ =
      if ξ = 0 then 0 else (v j : ToroidalSobolev n s).coeff ξ -
        ((ξ j : ℂ) / (waveNormSq ξ : ℂ)) *
          ∑ k : Fin n, (ξ k : ℂ) * (v k : ToroidalSobolev n s).coeff ξ := by
  rw [lerayProj_def, PiLp.add_apply, Submodule.coe_add, add_coeff, divRightInv_coeff]
  split_ifs with hξ
  · subst hξ; simp [coeff_zero_eq_zero (v j)]
  · rw [torusDiv_coeff]
    have hpine : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    have hWne : (waveNormSq ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (waveNormSq_pos_of_ne_zero hξ)).ne'
    simp only [ToroidalVecZeroMean.toVecCLM_apply]; field_simp [hpine, hWne]
    linear_combination (ξ j : ℂ) *
      (∑ k : Fin n, (ξ k : ℂ) * (v k : ToroidalSobolev n s).coeff ξ) * Complex.I_mul_I

/-- `lerayProj` acts as the identity on solenoidal fields `w : ToroidalSolenoidal n s`. -/
@[simp] theorem lerayProj_id_on_solenoidal (n : ℕ) (s : ℝ) (w : ToroidalSolenoidal n s) :
    lerayProj n s w.1 = w := by
  apply Subtype.ext; rw [lerayProj_def]
  have hw : torusDiv n s (ToroidalVecZeroMean.toVecCLM n s w.1) = 0 := w.2
  rw [hw, map_zero, add_zero]

/-- Orthogonality of `(lerayProj n s v : ToroidalVecZeroMean n s) - v` to `ToroidalSolenoidal`. -/
theorem inner_lerayProj_sub_eq_zero (n : ℕ) (s : ℝ) (v : ToroidalVecZeroMean n s)
    (w : ToroidalSolenoidal n s) :
    ⟪(lerayProj n s v : ToroidalVecZeroMean n s) - v, (w : ToroidalVecZeroMean n s)⟫_ℝ = 0 := by
  let q : ToroidalZeroMean n (s - 1) := torusDiv n s (ToroidalVecZeroMean.toVecCLM n s v)
  rw [show (lerayProj n s v : ToroidalVecZeroMean n s) - v = divRightInv n s q by
    rw [lerayProj_def, add_sub_cancel_left], PiLp.inner_apply]
  have hsum : HasSum (fun ξ ↦ ∑ j : Fin n, (1 + waveNormSq ξ) ^ s *
        Complex.re (starRingEnd ℂ ((divRightInv n s q j : ToroidalSobolev n s).coeff ξ) *
          ((w : ToroidalVecZeroMean n s) j : ToroidalSobolev n s).coeff ξ))
      (∑ j : Fin n, ⟪divRightInv n s q j, (w : ToroidalVecZeroMean n s) j⟫_ℝ) :=
    hasSum_sum fun j _ ↦
      ToroidalZeroMean.inner_subtype (divRightInv n s q j) ((w : ToroidalVecZeroMean n s) j) ▸
        hasSum_inner (divRightInv n s q j).1 ((w : ToroidalVecZeroMean n s) j).1
  refine (hasSum_zero.unique (hsum.congr_fun fun ξ ↦ ?_)).symm
  rw [← Finset.mul_sum, ← Complex.re_sum]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hc : (2 * Real.pi * waveNormSq ξ : ℂ) =
        ((2 * Real.pi * waveNormSq ξ : ℝ) : ℂ) := by push_cast; rfl
    have hfactor : (∑ j : Fin n,
        starRingEnd ℂ ((divRightInv n s q j : ToroidalSobolev n s).coeff ξ) *
          ((w : ToroidalVecZeroMean n s) j : ToroidalSobolev n s).coeff ξ) =
        (-Complex.I / (2 * (Real.pi : ℂ) * (waveNormSq ξ : ℂ)) *
          starRingEnd ℂ ((q : ToroidalSobolev n (s - 1)).coeff ξ)) *
          ∑ j : Fin n, (ξ j : ℂ) *
            ((w : ToroidalVecZeroMean n s) j : ToroidalSobolev n s).coeff ξ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [divRightInv_coeff, hξ, ite_false, hc, map_mul, map_div₀, Complex.conj_I,
        map_intCast, Complex.conj_ofReal]; push_cast; ring
    rw [hfactor, mem_toroidalSolenoidalSubmodule_iff.1 w.2 ξ, mul_zero, Complex.zero_re, mul_zero]

/-- `lerayProj n s` is an orthogonal projection contraction: `‖lerayProj n s v‖ ≤ ‖v‖`. -/
theorem norm_lerayProj_le (n : ℕ) (s : ℝ) (v : ToroidalVecZeroMean n s) :
    ‖lerayProj n s v‖ ≤ ‖v‖ := by
  let p : ToroidalVecZeroMean n s := (lerayProj n s v : ToroidalVecZeroMean n s)
  have horth : ⟪p, -(p - v)⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, inner_lerayProj_sub_eq_zero n s v (lerayProj n s v),
      neg_zero]
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖-(p - v)‖ ^ 2 := by
    conv_lhs => rw [show v = p + -(p - v) by simp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by change ‖p‖ ^ 2 ≤ ‖v‖ ^ 2; linarith [sq_nonneg ‖-(p - v)‖])

private theorem dualPairing_self_zero {n : ℕ} (u : ToroidalSobolev n 0) :
    dualPairing u (recast neg_zero.symm u) = ‖u‖ ^ 2 := by
  have heq : recast neg_zero.symm u = rieszEquiv n 0 u := by ext ξ; simp
  rw [heq, dualPairing_rieszEquiv, real_inner_self_eq_norm_sq]

private def divZeroCLM (n : ℕ) : ToroidalVecZeroMean n 1 →L[ℝ] ToroidalSobolev n 0 :=
  (recast (sub_self 1)).toLinearIsometry.toContinuousLinearMap.comp
    ((toroidalZeroMeanSubmodule n (1 - 1)).subtypeL.comp
      ((torusDiv n 1).comp (ToroidalVecZeroMean.toVecCLM n 1)))

private def pressureZeroCLM (n : ℕ) : ToroidalZeroMean n 0 →L[ℝ] ToroidalSobolev n (-0) :=
  (recast neg_zero.symm).toLinearIsometry.toContinuousLinearMap.comp
    (toroidalZeroMeanSubmodule n 0).subtypeL

/-- Continuous bilinear Stokes divergence constraint form
`b(v, q) = -⟨div v, q⟩_𝕋 : ToroidalVecZeroMean n 1 →L[ℝ] ToroidalZeroMean n 0 →L[ℝ] ℝ`. -/
def divConstraintForm (n : ℕ) :
    ToroidalVecZeroMean n 1 →L[ℝ] ToroidalZeroMean n 0 →L[ℝ] ℝ :=
  -((ContinuousLinearMap.compL ℝ (ToroidalZeroMean n 0) (ToroidalSobolev n (-0)) ℝ).flip
      (pressureZeroCLM n)).comp ((dualPairingCLM n 0).comp (divZeroCLM n))

/-- Definition lemma for `divConstraintForm`. -/
theorem divConstraintForm_def (n : ℕ) (v : ToroidalVecZeroMean n 1) (q : ToroidalZeroMean n 0) :
    divConstraintForm n v q = -dualPairing
        (recast (sub_self 1)
          (torusDiv n 1 (ToroidalVecZeroMean.toVecCLM n 1 v) : ToroidalSobolev n (1 - 1)))
        (recast neg_zero.symm (q : ToroidalSobolev n 0)) := by
  simp [divConstraintForm, divZeroCLM, pressureZeroCLM]

/-- Evaluation of `divConstraintForm`. -/
@[simp, grind =] theorem divConstraintForm_apply (n : ℕ) (v : ToroidalVecZeroMean n 1)
    (q : ToroidalZeroMean n 0) :
    divConstraintForm n v q = -dualPairing
        (recast (sub_self 1)
          (torusDiv n 1 (ToroidalVecZeroMean.toVecCLM n 1 v) : ToroidalSobolev n (1 - 1)))
        (recast neg_zero.symm (q : ToroidalSobolev n 0)) := divConstraintForm_def n v q

/-- The algebraic kernel of `divConstraintForm n` equals `toroidalSolenoidalSubmodule n 1`. -/
theorem ker_divConstraintForm (n : ℕ) :
    LinearMap.ker (divConstraintForm n).toLinearMap = toroidalSolenoidalSubmodule n 1 := by
  ext v; rw [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · let d : ToroidalZeroMean n 0 :=
      ⟨recast (sub_self 1) (torusDiv n 1 (ToroidalVecZeroMean.toVecCLM n 1 v) :
        ToroidalSobolev n (1 - 1)), by simp⟩
    have h0 : divConstraintForm n v d = 0 := by simpa using congr($hv d)
    rw [divConstraintForm_apply] at h0
    change -dualPairing d.1 (recast neg_zero.symm d.1) = 0 at h0
    rw [dualPairing_self_zero, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at h0
    apply Subtype.ext; simpa [d] using congrArg (recast (sub_self 1)).symm h0
  · ext q; have hdiv : torusDiv n 1 (ToroidalVecZeroMean.toVecCLM n 1 v) = 0 := hv
    simp [divConstraintForm_apply, hdiv, ← dualPairingCLM_apply]

/-- Continuous-linear-map kernel of `divConstraintForm n`. -/
theorem clmKer_divConstraintForm (n : ℕ) :
    (divConstraintForm n).ker = toroidalSolenoidalSubmodule n 1 := ker_divConstraintForm n

/-- Dimension-free operator norm bound `‖divConstraintForm n‖ ≤ 2π`. -/
theorem norm_divConstraintForm_le (n : ℕ) : ‖divConstraintForm n‖ ≤ 2 * Real.pi :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg v)) fun q ↦ by
      rw [divConstraintForm_apply, Real.norm_eq_abs, abs_neg]
      refine (abs_dualPairing_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        ToroidalZeroMean.norm_subtype, ToroidalZeroMean.norm_subtype]
      exact (mul_le_mul_of_nonneg_right (norm_torusDiv_le n 1 _) (norm_nonneg q)).trans_eq
        (by rw [norm_toVecCLM])

/-- **Periodic Ladyzhenskaya–Babuška–Brezzi Inf–Sup Theorem**: for every dimension `n : ℕ`,
`(divConstraintForm n).flip` satisfies the trial inf–sup condition with constant `√2 * π`. -/
theorem satisfiesInfSupWith_flip_divConstraintForm (n : ℕ) :
    (divConstraintForm n).flip.SatisfiesInfSupWith (Real.sqrt 2 * Real.pi) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by positivity, fun q ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    let q' : ToroidalZeroMean n (1 - 1) := ⟨recast (sub_self 1).symm q.1, by simp⟩
    let v : ToroidalVecZeroMean n 1 := divRightInv n 1 q'
    have hdiv : recast (sub_self 1)
        (torusDiv n 1 (ToroidalVecZeroMean.toVecCLM n 1 v) : ToroidalSobolev n (1 - 1)) =
        -(q : ToroidalSobolev n 0) := by rw [torusDiv_divRightInv]; ext ξ; simp [q']
    have hval : (divConstraintForm n).flip q v = ‖q‖ ^ 2 := by
      change divConstraintForm n v q = ‖q‖ ^ 2
      rw [divConstraintForm_apply, hdiv, ← dualPairingCLM_apply, map_neg, neg_apply, neg_neg,
        dualPairingCLM_apply, dualPairing_self_zero, ToroidalZeroMean.norm_subtype]
    have hv_norm : ‖v‖ ≤ ‖q‖ / (Real.sqrt 2 * Real.pi) := by
      have h := norm_divRightInv_le n 1 q'
      have hqn : ‖q'‖ = ‖q‖ := (recast (sub_self 1).symm).norm_map q.1
      rwa [hqn, one_div_mul_eq_div] at h
    have hcs : ‖q‖ ^ 2 ≤ ‖(divConstraintForm n).flip q‖ * (‖q‖ / (Real.sqrt 2 * Real.pi)) :=
      (Real.norm_of_nonneg (sq_nonneg ‖q‖) ▸ hval ▸ ((divConstraintForm n).flip q).le_opNorm v
        ).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
    have hcpos : 0 < Real.sqrt 2 * Real.pi := by positivity
    have hr : Real.sqrt 2 * Real.pi *
        (‖(divConstraintForm n).flip q‖ * (‖q‖ / (Real.sqrt 2 * Real.pi))) =
        ‖(divConstraintForm n).flip q‖ * ‖q‖ := by field_simp [hcpos.ne']
    exact le_of_mul_le_mul_right
      (by linarith [mul_le_mul_of_nonneg_left hcs hcpos.le]) hqpos

/-- Adjoint nondegeneracy of `divConstraintForm n`: any zero-mean pressure `q` orthogonal to all
periodic divergences vanishes. -/
theorem isAdjointNondegenerate_divConstraintForm (n : ℕ) :
    (divConstraintForm n).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr
    (satisfiesInfSupWith_flip_divConstraintForm n).ker_eq_bot

end SolenoidalAndInfSup

end UnitAddTorus

end
