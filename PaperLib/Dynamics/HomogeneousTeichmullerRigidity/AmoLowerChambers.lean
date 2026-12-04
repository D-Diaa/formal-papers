module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.QuasiperiodicSchrodinger

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Almost Mathieu Lower Bound, Chambers' Formula, Periodic Lyapunov Bounds, and Spectral Continuity

Foundations (under standard Lean axioms) for the Bourgain–Jitomirskaya–Avila exact complexified
Lyapunov formula of
the Almost Mathieu operator:

- Matrix $L^2$-operator norm inequalities, $2 \times 2$ Schur triangularization power bounds, and
  the Cayley–Hamilton lower bound $\log \rho(M) \ge \log \|M^2\| - \log \|M\| - \log 4$ on
  $\mathrm{SL}(2, \mathbb{C})$.
- Herman–Jensen lower bound
  $L(\alpha, A_{\lambda, E, \varepsilon}) \ge \max\{\log \lambda + 2\pi|\varepsilon|, 0\}$.
- Chambers' periodic trace formula $\mathrm{tr}\, M_q(z) = \Delta - 2\lambda^q \cos(2\pi q z)$ for
  coprime rational frequencies $p/q$, the explicit Floquet Green's function spectral bound
  $|\Delta| \le 2 + 2\lambda^q$, and the resulting periodic Lyapunov upper and lower bounds.
- Elementary $1/2$-Hölder approximation of Almost Mathieu spectral energies under frequency
  perturbation via Fejér tent cutoffs.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PaperLib.Dynamics
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace Dynamics

/-! ### 1. Matrix Norm, Schur Power Bounds, and Cayley–Hamilton Lower Bound -/

/-- Each matrix entry of `A : Mat2ℂ` is bounded by the Euclidean operator norm `‖A‖`. -/
theorem norm_entry_le_l2_opNorm (A : Mat2ℂ) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  let e_j : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j (1 : ℂ)
  have he_norm : ‖e_j‖ = 1 := by simp [e_j]
  have hcoord : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e_j) i = A i j := by
    fin_cases j <;> simp [e_j, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc ‖A i j‖
      = ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e_j) i‖ := by rw [hcoord]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A e_j‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖e_j‖ :=
        ContinuousLinearMap.le_opNorm _ e_j
    _ = ‖A‖ := by rw [he_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

/-- The Euclidean operator norm of `A : Mat2ℂ` is bounded by the sum of its entry moduli. -/
theorem l2_opNorm_le_sum_entries (A : Mat2ℂ) :
    ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ norm_nonneg _) fun x ↦ ?_
  have hcoord : ∀ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) i‖ ≤
      (∑ j : Fin 2, ‖A i j‖) * ‖x‖ := fun i ↦ by
    change ‖∑ j : Fin 2, A i j * x j‖ ≤ _
    calc ‖∑ j : Fin 2, A i j * x j‖
        ≤ ∑ j : Fin 2, ‖A i j * x j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 2, ‖A i j‖ * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j : Fin 2, ‖A i j‖ * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
      _ = (∑ j : Fin 2, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x‖ ^ 2 ≤
      ((∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) i‖ ^ 2
        ≤ ∑ i : Fin 2, ((∑ j : Fin 2, ‖A i j‖) * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hni : 0 ≤ ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x) i‖ := norm_nonneg _
            have hbi : 0 ≤ (∑ j : Fin 2, ‖A i j‖) * ‖x‖ :=
              mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (norm_nonneg _)
            exact sq_le_sq' (by linarith) (hcoord i)
      _ ≤ (∑ i : Fin 2, (∑ j : Fin 2, ‖A i j‖) * ‖x‖) ^ 2 := by
          have h0 : 0 ≤ (∑ j : Fin 2, ‖A 0 j‖) * ‖x‖ :=
            mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (norm_nonneg _)
          have h1 : 0 ≤ (∑ j : Fin 2, ‖A 1 j‖) * ‖x‖ :=
            mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (norm_nonneg _)
          simp only [Fin.sum_univ_two] at h0 h1 ⊢
          nlinarith
      _ = ((∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖) * ‖x‖) ^ 2 := by rw [← Finset.sum_mul]
  have hB : 0 ≤ (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖) * ‖x‖ :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
      (norm_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x), hB, hsq]

/-- Complex cosine norm bound `‖Complex.cos (2 * π * z)‖ ≤ Real.exp (2 * π * |z.im|)`. -/
theorem norm_cos_two_pi_le (z : ℂ) :
    ‖Complex.cos (2 * Real.pi * z)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (2 * Real.pi * z * Complex.I)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * z * Complex.I).re = -(2 * Real.pi * z.im) := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, neg_le_abs z.im, le_abs_self z.im])
  have h2 : ‖Complex.exp (-(2 * Real.pi * z) * Complex.I)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
    rw [Complex.norm_exp]
    have hre : (-(2 * (Real.pi : ℂ) * z) * Complex.I).re = 2 * Real.pi * z.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, le_abs_self z.im])
  calc ‖(Complex.exp (2 * Real.pi * z * Complex.I) +
          Complex.exp (-(2 * Real.pi * z) * Complex.I)) / 2‖
      = ‖Complex.exp (2 * Real.pi * z * Complex.I) +
          Complex.exp (-(2 * Real.pi * z) * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (2 * Real.pi * z * Complex.I)‖ +
          ‖Complex.exp (-(2 * Real.pi * z) * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp (2 * Real.pi * |z.im|) := by linarith

/-- Explicit operator norm bound for `almostMathieuCocycle lam E z`. -/
theorem l2_opNorm_almostMathieuCocycle_le {lam : ℝ} (hlam : 0 ≤ lam) (E z : ℂ) :
    ‖(almostMathieuCocycle lam E z : Mat2ℂ)‖ ≤
      ‖E‖ + 2 * lam * Real.exp (2 * Real.pi * |z.im|) + 2 := by
  refine (l2_opNorm_le_sum_entries _).trans ?_
  simp only [Fin.sum_univ_two, almostMathieuCocycle_def, coe_qpSchrodingerCocycle,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_neg, norm_one, norm_zero, add_zero, almostMathieuPotentialFun_apply]
  have hsub : ‖E - (2 * lam : ℂ) * Complex.cos (2 * Real.pi * z)‖ ≤
      ‖E‖ + 2 * lam * Real.exp (2 * Real.pi * |z.im|) := by
    calc ‖E - (2 * lam : ℂ) * Complex.cos (2 * Real.pi * z)‖
        ≤ ‖E‖ + ‖(2 * lam : ℂ) * Complex.cos (2 * Real.pi * z)‖ := norm_sub_le _ _
      _ = ‖E‖ + 2 * lam * ‖Complex.cos (2 * Real.pi * z)‖ := by
          rw [norm_mul, show (2 * lam : ℂ) = ((2 * lam : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖E‖ + 2 * lam * Real.exp (2 * Real.pi * |z.im|) := by
          gcongr; exact norm_cos_two_pi_le z
  linarith

/-- Cayley–Hamilton identity $M^2 - (\mathrm{tr}\, M) M + I = 0$ on $\mathrm{SL}(2, \mathbb{C})$. -/
theorem sl2_cayley_hamilton (M : SL2ℂ) :
    (M : Mat2ℂ) * (M : Mat2ℂ) = (M : Mat2ℂ).trace • (M : Mat2ℂ) - 1 := by
  have hdet : (M : Mat2ℂ).det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

/-- Spectral radius upper bound $\rho(M) \le |\mathrm{tr}\, M| + 1$ for
$M \in \mathrm{SL}(2, \mathbb{C})$. -/
theorem sl2SpectralRadius_le_norm_trace_add_one (M : SL2ℂ) :
    TransferCocycle.sl2SpectralRadius M ≤ ‖(M : Mat2ℂ).trace‖ + 1 := by
  obtain ⟨μ₁, μ₂, hsum, hprod, hrho⟩ := TransferCocycle.exists_sl2_eigenvalues M
  rw [hrho, max_le_iff]
  have hbound : ∀ a b : ℂ, a + b = (M : Mat2ℂ).trace → a * b = 1 →
      ‖a‖ ≤ ‖(M : Mat2ℂ).trace‖ + 1 := fun a b hab hmul ↦ by
    by_contra! hlt
    have ha_gt1 : 1 < ‖a‖ := lt_of_le_of_lt (by linarith [norm_nonneg (M : Mat2ℂ).trace]) hlt
    have hbn : ‖b‖ < 1 := by
      have hp : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg b]
    have htri : ‖a‖ ≤ ‖(M : Mat2ℂ).trace‖ + ‖b‖ := by
      rw [show a = (M : Mat2ℂ).trace - b by linear_combination hab]
      exact norm_sub_le _ _
    linarith
  exact ⟨hbound μ₁ μ₂ hsum hprod,
    hbound μ₂ μ₁ (by linear_combination hsum) (by linear_combination hprod)⟩

/-- Unconditional Cayley–Hamilton lower bound
$\log \|M^2\| - \log \|M\| - \log 4 \le \log \rho(M)$ on $\mathrm{SL}(2, \mathbb{C})$. -/
theorem log_sl2SpectralRadius_ge_log_norm_sq_sub (M : SL2ℂ) :
    Real.log ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ - Real.log ‖(M : Mat2ℂ)‖ - Real.log 4 ≤
      Real.log (TransferCocycle.sl2SpectralRadius M) := by
  have hM1 : 1 ≤ ‖(M : Mat2ℂ)‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe M
  have hrho1 : 1 ≤ TransferCocycle.sl2SpectralRadius M := TransferCocycle.one_le_sl2SpectralRadius M
  have hM2_eq : ((M ^ 2 : SL2ℂ) : Mat2ℂ) = (M : Mat2ℂ) * (M : Mat2ℂ) := by
    rw [sq, Matrix.SpecialLinearGroup.coe_mul]
  rcases le_or_gt ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ 2 with hle2 | hgt2
  · have hlog2 : Real.log ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ ≤ Real.log 2 :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one
        (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe (M ^ 2))) hle2
    have hlogM : 0 ≤ Real.log ‖(M : Mat2ℂ)‖ := Real.log_nonneg hM1
    have hlogrho : 0 ≤ Real.log (TransferCocycle.sl2SpectralRadius M) := Real.log_nonneg hrho1
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  · obtain ⟨μ₁, μ₂, hsum, _, hrho⟩ := TransferCocycle.exists_sl2_eigenvalues M
    have htr_le : ‖(M : Mat2ℂ).trace‖ ≤ 2 * TransferCocycle.sl2SpectralRadius M := by
      rw [← hsum, hrho]
      exact (norm_add_le μ₁ μ₂).trans
        (by linarith [le_max_left ‖μ₁‖ ‖μ₂‖, le_max_right ‖μ₁‖ ‖μ₂‖])
    have h1norm : ‖(1 : Mat2ℂ)‖ = 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
    have hch : ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ ≤ ‖(M : Mat2ℂ).trace‖ * ‖(M : Mat2ℂ)‖ + 1 := by
      rw [hM2_eq, sl2_cayley_hamilton M]
      calc ‖(M : Mat2ℂ).trace • (M : Mat2ℂ) - 1‖
          ≤ ‖(M : Mat2ℂ).trace • (M : Mat2ℂ)‖ + ‖(1 : Mat2ℂ)‖ := norm_sub_le _ _
        _ = ‖(M : Mat2ℂ).trace‖ * ‖(M : Mat2ℂ)‖ + 1 := by rw [norm_smul, h1norm]
    have hmul_ge : ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ ≤
        4 * TransferCocycle.sl2SpectralRadius M * ‖(M : Mat2ℂ)‖ := by
      have hhalf : ‖((M ^ 2 : SL2ℂ) : Mat2ℂ)‖ ≤ 2 * (‖(M : Mat2ℂ).trace‖ * ‖(M : Mat2ℂ)‖) := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_right htr_le (norm_nonneg (M : Mat2ℂ))]
    have hlog := Real.log_le_log (by linarith) hmul_ge
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) (by linarith)] at hlog
    linarith

private lemma exists_unit_eigenvector_sl2 (M : SL2ℂ) (μ : ℂ)
    (hdet : ((μ • (1 : Mat2ℂ)) - (M : Mat2ℂ)).det = 0) :
    ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M : Mat2ℂ) v = μ • v := by
  let N : Mat2ℂ := (M : Mat2ℂ) - μ • (1 : Mat2ℂ)
  have hNdet : N.det = 0 := by
    have : N = -((μ • (1 : Mat2ℂ)) - (M : Mat2ℂ)) := by simp [N]
    rw [this, Matrix.det_neg]; simp [hdet]
  have hvec : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ N.mulVec w = 0 := by
    by_cases h0 : N 0 0 = 0 ∧ N 0 1 = 0
    · by_cases h1 : N 1 0 = 0 ∧ N 1 1 = 0
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
      · refine ⟨![N 1 1, -N 1 0], fun h ↦ h1 ⟨?_, ?_⟩, ?_⟩
        · have := congrFun h 1; simpa using this
        · have := congrFun h 0; simpa using this
        · ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![N 0 1, -N 0 0], fun h ↦ h0 ⟨?_, ?_⟩, ?_⟩
      · have := congrFun h 1; simpa using this
      · have := congrFun h 0; simpa using this
      · rw [Matrix.det_fin_two] at hNdet
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination -hNdet
  obtain ⟨w, hw_ne, hNw⟩ := hvec
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 w
  have hx_ne : x ≠ 0 :=
    fun h ↦ hw_ne (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i) h)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let v : EuclideanSpace ℂ (Fin 2) := ((‖x‖ : ℂ)⁻¹) • x
  refine ⟨v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      inv_mul_cancel₀ hx_pos.ne']
  · have hMx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M : Mat2ℂ) x = μ • x := by
      ext i
      have hi := congrFun hNw i
      simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
      simpa [x, Matrix.toEuclideanCLM_apply] using hi
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M : Mat2ℂ) (((‖x‖ : ℂ)⁻¹) • x) = _
    rw [map_smul, hMx, smul_comm]

/-- Spectral radius power lower bound $\rho(M)^m \le \|M^m\|$ on $\mathrm{SL}(2, \mathbb{C})$. -/
theorem sl2SpectralRadius_pow_le_l2_opNorm (M : SL2ℂ) (m : ℕ) :
    TransferCocycle.sl2SpectralRadius M ^ m ≤ ‖((M ^ m : SL2ℂ) : Mat2ℂ)‖ := by
  obtain ⟨μ₁, μ₂, hsum, hprod, hrho⟩ := TransferCocycle.exists_sl2_eigenvalues M
  have hroot : ∀ μ : ℂ, μ ^ 2 - (M : Mat2ℂ).trace * μ + 1 = 0 →
      ‖μ‖ ^ m ≤ ‖((M ^ m : SL2ℂ) : Mat2ℂ)‖ := fun μ hμ ↦ by
    have hdet : ((μ • (1 : Mat2ℂ)) - (M : Mat2ℂ)).det = 0 := by
      have hMdet : (M : Mat2ℂ).det = 1 := M.2
      rw [Matrix.det_fin_two] at hMdet ⊢; rw [Matrix.trace_fin_two] at hμ
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_sub,
        one_ne_zero]
      linear_combination hμ + hMdet
    obtain ⟨v, hv1, hMv⟩ := exists_unit_eigenvector_sl2 M μ hdet
    have hpow : ∀ k : ℕ,
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((M ^ k : SL2ℂ) : Mat2ℂ) v = (μ ^ k) • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, map_mul, mul_apply_eq_comp,
          hMv, map_smul, ih, smul_smul, pow_succ']
    calc ‖μ‖ ^ m
        = ‖(μ ^ m) • v‖ := by rw [norm_smul, norm_pow, hv1, mul_one]
      _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((M ^ m : SL2ℂ) : Mat2ℂ) v‖ := by
          rw [hpow m]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((M ^ m : SL2ℂ) : Mat2ℂ)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ = ‖((M ^ m : SL2ℂ) : Mat2ℂ)‖ := by rw [hv1, mul_one, Matrix.l2_opNorm_toEuclideanCLM]
  rw [hrho]
  rcases le_total ‖μ₁‖ ‖μ₂‖ with hle | hle
  · rw [max_eq_right hle]
    exact hroot μ₂ (by rw [← hsum]; linear_combination -hprod)
  · rw [max_eq_left hle]
    exact hroot μ₁ (by rw [← hsum]; linear_combination -hprod)

/-- Explicit $2 \times 2$ Schur-triangularization power bound
$\|M^m\| \le (2 + m \|M\|) \rho(M)^m$ on $\mathrm{SL}(2, \mathbb{C})$. -/
theorem l2_opNorm_pow_le_of_sl2SpectralRadius (M : SL2ℂ) (m : ℕ) :
    ‖((M ^ m : SL2ℂ) : Mat2ℂ)‖ ≤
      (2 + (m : ℝ) * ‖(M : Mat2ℂ)‖) * TransferCocycle.sl2SpectralRadius M ^ m := by
  obtain ⟨μ₁, μ₂, hsum, hprod, hrho⟩ := TransferCocycle.exists_sl2_eigenvalues M
  have hdet1 : ((μ₁ • (1 : Mat2ℂ)) - (M : Mat2ℂ)).det = 0 := by
    have hMdet : (M : Mat2ℂ).det = 1 := M.2
    rw [Matrix.det_fin_two] at hMdet ⊢; rw [Matrix.trace_fin_two] at hsum
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_sub,
      one_ne_zero]
    linear_combination hMdet + μ₁ * hsum - hprod
  obtain ⟨v, hv1, hMv⟩ := exists_unit_eigenvector_sl2 M μ₁ hdet1
  let U : Mat2ℂ := Matrix.of ![![v 0, -starRingEnd ℂ (v 1)], ![v 1, starRingEnd ℂ (v 0)]]
  have hv_sq : starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1 = 1 := by
    have hnorm := congrArg (fun r : ℝ ↦ (r : ℂ) ^ 2) hv1
    have hsq : (‖v‖ : ℂ) ^ 2 = starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1 := by
      have hr : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq v
      rw [show (‖v‖ : ℂ) ^ 2 = ((‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hr,
        Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.conj_mul', ← Complex.conj_mul']
    rw [← hsq, hnorm, Complex.ofReal_one, one_pow]
  have hU_unitary : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hv_sq
    · ring
    · ring
    · linear_combination hv_sq
  have hU_unitary' : U * Uᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hv_sq
    · ring
    · ring
    · linear_combination hv_sq
  let T : Mat2ℂ := Uᴴ * (M : Mat2ℂ) * U
  have hT_col0 : ∀ i : Fin 2, (M : Mat2ℂ).mulVec (fun k ↦ U k 0) i = μ₁ * U i 0 := fun i ↦ by
    have hMv_i := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i) hMv
    fin_cases i <;> simpa [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hMv_i
  have hMU0 : ∀ i : Fin 2, ((M : Mat2ℂ) * U) i 0 = μ₁ * U i 0 := fun i ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hT_col0 i
  have hT00 : T 0 0 = μ₁ := by
    change (Uᴴ * (M : Mat2ℂ) * U) 0 0 = μ₁
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hMU0]
    have : starRingEnd ℂ (U 0 0) * (μ₁ * U 0 0) + starRingEnd ℂ (U 1 0) * (μ₁ * U 1 0) =
        μ₁ * (starRingEnd ℂ (v 0) * v 0 + starRingEnd ℂ (v 1) * v 1) := by
      simp [U]; ring
    simpa [star_def] using this.trans (by rw [hv_sq, mul_one])
  have hT10 : T 1 0 = 0 := by
    change (Uᴴ * (M : Mat2ℂ) * U) 1 0 = 0
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hMU0]
    simp [U]; ring
  have hT_tr : T.trace = (M : Mat2ℂ).trace := by
    change (Uᴴ * (M : Mat2ℂ) * U).trace = (M : Mat2ℂ).trace
    calc (Uᴴ * (M : Mat2ℂ) * U).trace
        = (Uᴴ * ((M : Mat2ℂ) * U)).trace := by rw [Matrix.mul_assoc]
      _ = (((M : Mat2ℂ) * U) * Uᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (M : Mat2ℂ).trace := by rw [Matrix.mul_assoc, hU_unitary', Matrix.mul_one]
  have hT11 : T 1 1 = μ₂ := by
    rw [Matrix.trace_fin_two, hT00] at hT_tr
    linear_combination hT_tr - hsum
  let b : ℂ := T 0 1
  have hnorm_unit : ∀ A : Mat2ℂ, ‖Uᴴ * A * U‖ = ‖A‖ := fun A ↦ by
    have h1 : ∀ X : Mat2ℂ, ‖Uᴴ * X‖ = ‖X‖ := fun X ↦ by
      have hsq : ‖Uᴴ * X‖ * ‖Uᴴ * X‖ = ‖X‖ * ‖X‖ := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc U Uᴴ X, hU_unitary', Matrix.one_mul]
      nlinarith [norm_nonneg (Uᴴ * X), norm_nonneg X]
    have h2 : ∀ X : Mat2ℂ, ‖X * U‖ = ‖X‖ := fun X ↦ by
      rw [← Matrix.l2_opNorm_conjTranspose (X * U), Matrix.conjTranspose_mul, h1,
        Matrix.l2_opNorm_conjTranspose]
    rw [h2, h1]
  have hb_le : ‖b‖ ≤ ‖(M : Mat2ℂ)‖ := by
    calc ‖b‖ = ‖T 0 1‖ := rfl
      _ ≤ ‖T‖ := norm_entry_le_l2_opNorm T 0 1
      _ = ‖(M : Mat2ℂ)‖ := hnorm_unit (M : Mat2ℂ)
  have hT_eq : T = Matrix.of ![![μ₁, b], ![0, μ₂]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hT00, hT10, hT11, b]
  have hT_pow : ∀ k : ℕ, ∃ c : ℂ, ‖c‖ ≤ (k : ℝ) * ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ k ∧
      T ^ k = Matrix.of ![![μ₁ ^ k, c], ![0, μ₂ ^ k]] := by
    intro k; induction k with
    | zero => exact ⟨0, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    | succ k ih =>
      obtain ⟨c, hc, hTk⟩ := ih
      refine ⟨μ₁ * c + b * μ₂ ^ k, ?_, ?_⟩
      · have hρ1 : 1 ≤ TransferCocycle.sl2SpectralRadius M :=
          TransferCocycle.one_le_sl2SpectralRadius M
        have hμ1 : ‖μ₁‖ ≤ TransferCocycle.sl2SpectralRadius M := by
          rw [hrho]; exact le_max_left _ _
        have hμ2 : ‖μ₂‖ ≤ TransferCocycle.sl2SpectralRadius M := by
          rw [hrho]; exact le_max_right _ _
        calc ‖μ₁ * c + b * μ₂ ^ k‖
            ≤ ‖μ₁ * c‖ + ‖b * μ₂ ^ k‖ := norm_add_le _ _
          _ = ‖μ₁‖ * ‖c‖ + ‖b‖ * ‖μ₂‖ ^ k := by rw [norm_mul, norm_mul, norm_pow]
          _ ≤ TransferCocycle.sl2SpectralRadius M *
                ((k : ℝ) * ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ k) +
                ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ k := by
              gcongr
          _ ≤ TransferCocycle.sl2SpectralRadius M *
                ((k : ℝ) * ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ k) +
                ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ (k + 1) := by
              have hpow_le : TransferCocycle.sl2SpectralRadius M ^ k ≤
                  TransferCocycle.sl2SpectralRadius M ^ (k + 1) := by
                rw [pow_succ]; nlinarith [pow_nonneg (zero_le_one.trans hρ1) k]
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ‖b‖ * TransferCocycle.sl2SpectralRadius M ^ (k + 1) := by
              push_cast; rw [pow_succ]; ring
      · rw [pow_succ', hTk, hT_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
  have hTm_conj : ∀ k : ℕ, T ^ k = Uᴴ * ((M ^ k : SL2ℂ) : Mat2ℂ) * U := by
    intro k; induction k with
    | zero => simp [hU_unitary]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      change Uᴴ * ((M ^ k : SL2ℂ) : Mat2ℂ) * U * (Uᴴ * (M : Mat2ℂ) * U) = _
      calc Uᴴ * ((M ^ k : SL2ℂ) : Mat2ℂ) * U * (Uᴴ * (M : Mat2ℂ) * U)
          = Uᴴ * ((M ^ k : SL2ℂ) : Mat2ℂ) * (U * Uᴴ) * (M : Mat2ℂ) * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᴴ * (((M ^ k : SL2ℂ) : Mat2ℂ) * (M : Mat2ℂ)) * U := by
            rw [hU_unitary', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  obtain ⟨c, hc, hTm⟩ := hT_pow m
  rw [← hnorm_unit ((M ^ m : SL2ℂ) : Mat2ℂ), ← hTm_conj m, hTm]
  refine (l2_opNorm_le_sum_entries _).trans ?_
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_pow, norm_zero, zero_add]
  have hμ1 : ‖μ₁‖ ^ m ≤ TransferCocycle.sl2SpectralRadius M ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [hrho]; exact le_max_left _ _) m
  have hμ2 : ‖μ₂‖ ^ m ≤ TransferCocycle.sl2SpectralRadius M ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [hrho]; exact le_max_right _ _) m
  have hρ0 : 0 ≤ TransferCocycle.sl2SpectralRadius M :=
    zero_le_one.trans (TransferCocycle.one_le_sl2SpectralRadius M)
  have hc' : ‖c‖ ≤ (m : ℝ) * ‖(M : Mat2ℂ)‖ * TransferCocycle.sl2SpectralRadius M ^ m :=
    hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg m)) (pow_nonneg hρ0 m))
  linarith

/-! ### 2. Polynomial Matrix Lift and Herman–Jensen Lower Bound -/

/-- Polynomial matrix lift $B_{\lambda, E}(w) = \begin{pmatrix} Ew - \lambda(w^2 + 1) & -w \\
w & 0 \end{pmatrix}$ satisfying $B_{\lambda, E}(e^{2\pi i z}) = e^{2\pi i z} A_{\lambda, E}(z)$. -/
@[expose] def amoPolyMat (lam : ℝ) (E w : ℂ) : Mat2ℂ :=
  Matrix.of ![![E * w - (lam : ℂ) * (w ^ 2 + 1), -w], ![w, 0]]

lemma amoPolyMat_def (lam : ℝ) (E w : ℂ) :
    amoPolyMat lam E w = Matrix.of ![![E * w - (lam : ℂ) * (w ^ 2 + 1), -w], ![w, 0]] := rfl

/-- Iterated polynomial matrix product
$B_n(w) = B(e^{2\pi i (n-1)\alpha} w) \cdots B(e^{2\pi i \alpha} w) B(w)$. -/
@[expose] noncomputable def amoPolyProd (α lam : ℝ) (E : ℂ) : ℕ → ℂ → Mat2ℂ
  | 0, _ => 1
  | n + 1, w => amoPolyMat lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) *
      amoPolyProd α lam E n w

lemma amoPolyProd_zero (α lam : ℝ) (E : ℂ) (w : ℂ) : amoPolyProd α lam E 0 w = 1 := rfl

lemma amoPolyProd_succ (α lam : ℝ) (E : ℂ) (n : ℕ) (w : ℂ) :
    amoPolyProd α lam E (n + 1) w =
      amoPolyMat lam E (Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) * w) *
        amoPolyProd α lam E n w := rfl

lemma amoPolyMat_exp (lam : ℝ) (E z : ℂ) :
    amoPolyMat lam E (Complex.exp (2 * Real.pi * Complex.I * z)) =
      Complex.exp (2 * Real.pi * Complex.I * z) • (almostMathieuCocycle lam E z : Mat2ℂ) := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  have hcos : 2 * Complex.cos (2 * Real.pi * z) = w + w⁻¹ := by
    rw [Complex.cos]
    have h1 : 2 * (Real.pi : ℂ) * z * Complex.I = 2 * Real.pi * Complex.I * z := by ring
    have h2 : -(2 * (Real.pi : ℂ) * z) * Complex.I = -(2 * Real.pi * Complex.I * z) := by ring
    rw [h1, h2, Complex.exp_neg]
    dsimp only [w]; ring
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  ext i j; fin_cases i <;> fin_cases j
  · simp only [amoPolyMat, almostMathieuCocycle_def, coe_qpSchrodingerCocycle,
      almostMathieuPotentialFun_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fin.zero_eta, Matrix.cons_val_zero]
    have hmul : w * ((2 * (lam : ℂ)) * Complex.cos (2 * Real.pi * z)) =
        (lam : ℂ) * (w ^ 2 + 1) := by
      calc w * ((2 * (lam : ℂ)) * Complex.cos (2 * Real.pi * z))
          = (lam : ℂ) * (w * (2 * Complex.cos (2 * Real.pi * z))) := by ring
        _ = (lam : ℂ) * (w * (w + w⁻¹)) := by rw [hcos]
        _ = (lam : ℂ) * (w ^ 2 + 1) := by rw [mul_add, mul_inv_cancel₀ hw_ne, sq]
    linear_combination hmul
  · simp [amoPolyMat, almostMathieuCocycle_def]
  · simp [amoPolyMat, almostMathieuCocycle_def]
  · simp [amoPolyMat, almostMathieuCocycle_def]

lemma amoPolyProd_exp (α lam : ℝ) (E : ℂ) (n : ℕ) (z : ℂ) :
    ∃ θ : ℝ, amoPolyProd α lam E n (Complex.exp (2 * Real.pi * Complex.I * z)) =
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * z) ^ n) •
        (TransferCocycle.complexIterate α (almostMathieuCocycle lam E) n z : Mat2ℂ) := by
  induction n with
  | zero => exact ⟨0, by simp [amoPolyProd]⟩
  | succ n ih =>
    obtain ⟨θ, hθ⟩ := ih
    refine ⟨θ + 2 * Real.pi * ((n : ℝ) * α), ?_⟩
    rw [amoPolyProd, hθ, TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) *
          Complex.exp (2 * Real.pi * Complex.I * z) =
        Complex.exp (2 * Real.pi * Complex.I * (z + (n : ℂ) * (α : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, amoPolyMat_exp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← hexp, pow_succ, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hphase : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * α)) =
        Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hphase]; ring

lemma amoPolyProd_zero_apply (α lam : ℝ) (E : ℂ) (n : ℕ) :
    amoPolyProd α lam E n 0 =
      Matrix.of ![![(-lam : ℂ) ^ n, 0], ![0, if n = 0 then 1 else 0]] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [amoPolyProd]
  | succ n ih =>
    rw [amoPolyProd, mul_zero, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [amoPolyMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

lemma analyticOnNhd_amoPolyProd_entry (α lam : ℝ) (E : ℂ) (n : ℕ) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ amoPolyProd α lam E n w i j) univ := by
  have hall : ∀ k : ℕ, ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (fun w : ℂ ↦ amoPolyProd α lam E k w a b) univ := by
    intro k; induction k with
    | zero =>
      intro a b; simp only [amoPolyProd]; exact analyticOnNhd_const
    | succ k ih =>
      intro a b
      simp only [amoPolyProd, Matrix.mul_apply, Fin.sum_univ_two]
      have hmat : ∀ r s : Fin 2, AnalyticOnNhd ℂ (fun w : ℂ ↦
          amoPolyMat lam E (Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * α)) * w) r s)
            univ := by
        intro r s
        have hl : AnalyticOnNhd ℂ (fun w : ℂ ↦
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * α)) * w) univ :=
          analyticOnNhd_const.mul analyticOnNhd_id
        fin_cases r <;> fin_cases s <;> simp only [amoPolyMat, Matrix.of_apply]
        · exact (analyticOnNhd_const.mul hl).sub
            (analyticOnNhd_const.mul ((hl.pow 2).add analyticOnNhd_const))
        · exact hl.neg
        · exact hl
        · exact analyticOnNhd_const
      exact ((hmat a 0).mul (ih 0 b)).add ((hmat a 1).mul (ih 1 b))
  exact hall n i j

/-- **Herman–Jensen Lower Bound**: for EVERY frequency $\alpha \in \mathbb{R}$, coupling
$\lambda > 0$, real energy $E \in \mathbb{R}$, and shift $\varepsilon \in \mathbb{R}$,
$L(\alpha, A_{\lambda, E, \varepsilon}) \ge \max\{\log \lambda + 2\pi|\varepsilon|, 0\}$. -/
theorem complexifiedLyapunov_almostMathieu_ge (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (E ε : ℝ) :
    max (Real.log lam + 2 * Real.pi * |ε|) 0 ≤
      TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε := by
  have hnonneg :
      0 ≤ TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) ε :=
    TransferCocycle.qpLyapunov_nonneg α _
  have hstep : ∀ t : ℝ,
      Real.log lam + 2 * Real.pi * t ≤
        TransferCocycle.complexifiedLyapunov α (almostMathieuCocycle lam (E : ℂ)) t := by
    intro t
    have hδ : |t| < |t| + 1 := by linarith
    have hv := isAnalyticPotential_almostMathieuPotentialFun
      (by positivity : (0 : ℝ) < |t| + 1) lam
    have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)
    have ht_mem : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := abs_lt.mp hδ
    rw [almostMathieuCocycle_def]
    refine ge_of_tendsto (TransferCocycle.tendsto_qpLyapunov α
      (hA.continuous_complexifiedSlice ht_mem) (hA.periodic_complexifiedSlice ht_mem)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let R : ℝ := Real.exp (-2 * Real.pi * t)
    have hR_pos : 0 < R := Real.exp_pos _
    let g : ℂ → ℂ := fun w ↦ amoPolyProd α lam (E : ℂ) n w 0 0
    have hg_ana : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |R|) :=
      (analyticOnNhd_amoPolyProd_entry α lam (E : ℂ) n 0 0).mono (subset_univ _)
    have hg0 : g 0 = (-lam : ℂ) ^ n := by
      simp [g, amoPolyProd_zero_apply]
    have hg0_ne : g 0 ≠ 0 := by
      rw [hg0]; exact pow_ne_zero n (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne'))
    have hjensen := hg_ana.circleAverage_log_norm hg0_ne
    have hsum_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall (0 : ℂ) |R|) u *
        Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
      refine finsum_nonneg fun u ↦ ?_
      by_cases hu : u ∈ closedBall (0 : ℂ) |R|
      · by_cases hu0 : u = 0
        · subst hu0
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ana hu,
            (hg_ana 0 hu).analyticOrderAt_eq_zero.mpr hg0_ne]
          simp
        · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_ana u) ?_
          rw [zero_sub, norm_neg]
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hu_le : ‖u‖ ≤ R := by
            simpa [mem_closedBall, dist_zero_right, abs_of_pos hR_pos] using hu
          exact Real.log_nonneg ((le_mul_inv_iff₀ hu_pos).mpr (by simpa using hu_le))
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
    have havg_ge : (n : ℝ) * Real.log lam ≤ Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R := by
      have hlog0 : Real.log ‖g 0‖ = (n : ℝ) * Real.log lam := by
        rw [hg0, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le, Real.log_pow]
      linarith [hjensen, hsum_nonneg]
    have hcircle : ∀ x : ℝ, circleMap (0 : ℂ) R (2 * Real.pi * x) =
        Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (t : ℂ) * Complex.I)) := fun x ↦ by
      rw [circleMap, zero_add, show (R : ℂ) = Complex.exp ((-2 * Real.pi * t : ℝ) : ℂ) by
        simp [R, Complex.ofReal_exp], ← Complex.exp_add]
      congr 1
      have hI2 : (2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) =
          -(2 * (Real.pi : ℂ) * (t : ℂ)) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
            = (2 * (Real.pi : ℂ) * (t : ℂ)) * (Complex.I ^ 2) := by ring
          _ = -(2 * (Real.pi : ℂ) * (t : ℂ)) := by rw [Complex.I_sq]; ring
      rw [mul_add, hI2]
      push_cast; ring
    have havg_le : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R ≤
        (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice
              (qpSchrodingerCocycle (E : ℂ) (almostMathieuPotentialFun lam)) t)
            (n : ℤ) x : Mat2ℂ)‖) - 2 * Real.pi * (n : ℝ) * t := by
      have hint_g : CircleIntegrable (fun w ↦ Real.log ‖g w‖) 0 R :=
        (hg_ana.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      let F : ℝ → ℝ := fun x ↦
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice
            (qpSchrodingerCocycle (E : ℂ) (almostMathieuPotentialFun lam)) t)
          (n : ℤ) x : Mat2ℂ)‖ - 2 * Real.pi * (n : ℝ) * t
      have hF_cont : Continuous F :=
        (TransferCocycle.continuous_log_norm_qpIterate α
          (hA.continuous_complexifiedSlice ht_mem) n).sub continuous_const
      have havg_eq : Real.circleAverage (fun w ↦ Real.log ‖g w‖) 0 R =
          ∫ x in (0 : ℝ)..1, Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I)))‖ := by
        rw [Real.circleAverage_def, smul_eq_mul]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun θ : ℝ ↦ Real.log ‖g (circleMap 0 R θ)‖) (a := 0) (b := 1) Real.two_pi_pos.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hcircle x]
      have hsub_ae : ∀ᵐ (x : ℝ) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)),
          Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ F x := by
        have hzeros : (volume : Measure ℝ) {θ : ℝ | g (circleMap 0 R θ) = 0} = 0 := by
          have hfin : ({z ∈ sphere (0 : ℂ) |R| | g z = 0}).Finite := by
            have hdiv := (MeromorphicOn.divisor g (closedBall (0 : ℂ) |R|)).finiteSupport
              (isCompact_closedBall 0 |R|)
            refine hdiv.subset fun z ⟨hzs, hz0⟩ ↦ ?_
            have hzb : z ∈ closedBall (0 : ℂ) |R| := sphere_subset_closedBall hzs
            simp only [Function.mem_support, ne_eq,
              MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ana hzb]
            have hnot_top : analyticOrderAt g z ≠ ⊤ := by
              intro htop
              have hident := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                (convex_closedBall (0 : ℂ) |R|).isPreconnected hzb (analyticOrderAt_eq_top.mp htop)
              exact hg0_ne (hident (mem_closedBall_self (abs_nonneg R)))
            have hne0 : analyticOrderAt g z ≠ 0 := by
              rw [ne_eq, (hg_ana z hzb).analyticOrderAt_eq_zero]
              exact not_not.mpr hz0
            rcases ENat.ne_top_iff_exists.mp hnot_top with ⟨k, hk⟩
            have hk0 : k ≠ 0 := fun h0 ↦ hne0 (by rw [← hk, h0]; rfl)
            rw [← hk]
            simpa using hk0
          have hcount : ({z : ℂ | z ∈ sphere (0 : ℂ) |R| ∧ g z = 0}).Countable := hfin.countable
          have hpre := (hcount.preimage_circleMap (0 : ℂ) hR_pos.ne').measure_zero volume
          refine measure_mono_null (fun θ hθ ↦ ?_) hpre
          exact ⟨by simp [abs_of_pos hR_pos], hθ⟩
        have hzeros_x : (volume : Measure ℝ) {x : ℝ | g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I))) = 0} = 0 := by
          have heq : {x : ℝ | g (Complex.exp (2 * Real.pi * Complex.I *
              ((x : ℂ) + (t : ℂ) * Complex.I))) = 0} =
              (fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' {θ : ℝ | g (circleMap 0 R θ) = 0} := by
            ext x; simp only [mem_ofPred_eq, mem_preimage, hcircle x]
          rw [heq]
          have hm := Measure.addHaar_preimage_smul (volume : Measure ℝ) (r := (2 * Real.pi : ℝ))
            Real.two_pi_pos.ne' {θ : ℝ | g (circleMap 0 R θ) = 0}
          simpa [smul_eq_mul, hzeros] using hm
        have hae : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ), g (Complex.exp (2 * Real.pi * Complex.I *
            ((x : ℂ) + (t : ℂ) * Complex.I))) ≠ 0 := ae_iff.mpr (by simpa using hzeros_x)
        filter_upwards [ae_restrict_of_ae hae] with x hgx
        set z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
        obtain ⟨θ, hθ⟩ := amoPolyProd_exp α lam (E : ℂ) n z
        have hnorm_g : ‖g (Complex.exp (2 * Real.pi * Complex.I * z))‖ ≤
            Real.exp (-2 * Real.pi * (n : ℝ) * t) *
              ‖(TransferCocycle.complexIterate α
                (almostMathieuCocycle lam (E : ℂ)) n z : Mat2ℂ)‖ := by
          calc ‖g (Complex.exp (2 * Real.pi * Complex.I * z))‖
              ≤ ‖amoPolyProd α lam (E : ℂ) n (Complex.exp (2 * Real.pi * Complex.I * z))‖ :=
                norm_entry_le_l2_opNorm _ 0 0
            _ = ‖Complex.exp ((θ : ℂ) * Complex.I) *
                  Complex.exp (2 * Real.pi * Complex.I * z) ^ n‖ *
                  ‖(TransferCocycle.complexIterate α
                    (almostMathieuCocycle lam (E : ℂ)) n z : Mat2ℂ)‖ := by
                rw [hθ, norm_smul]
            _ = Real.exp (-2 * Real.pi * (n : ℝ) * t) *
                  ‖(TransferCocycle.complexIterate α
                    (almostMathieuCocycle lam (E : ℂ)) n z : Mat2ℂ)‖ := by
                rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_exp,
                  show (2 * (Real.pi : ℂ) * Complex.I * z).re = -2 * Real.pi * t by simp [z],
                  ← Real.exp_nat_mul]
                congr 2; ring
        have hpos_g : 0 < ‖g (Complex.exp (2 * Real.pi * Complex.I * z))‖ :=
          norm_pos_iff.mpr hgx
        have hlog := Real.log_le_log hpos_g hnorm_g
        rw [Real.log_mul (Real.exp_ne_zero _) (lt_of_lt_of_le zero_lt_one
          (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne', Real.log_exp] at hlog
        have hiter : TransferCocycle.complexIterate α (almostMathieuCocycle lam (E : ℂ)) n z =
            TransferCocycle.qpIterate α
              (TransferCocycle.complexifiedSlice (almostMathieuCocycle lam (E : ℂ)) t)
              (n : ℤ) x :=
          (TransferCocycle.qpIterate_complexifiedSlice_natCast α
            (almostMathieuCocycle lam (E : ℂ)) t n x).symm
        rw [hiter, almostMathieuCocycle_def] at hlog
        dsimp only [F]; linarith
      have hint_lhs : IntegrableOn (fun x : ℝ ↦ Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) + (t : ℂ) * Complex.I)))‖) (Ioc 0 1) volume := by
        have hci : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖g (circleMap 0 R θ)‖) volume 0
            (2 * Real.pi) := hint_g
        have hsc := hci.comp_mul_left (c := 2 * Real.pi)
        simp only [zero_div, div_self Real.two_pi_pos.ne'] at hsc
        have heq : (fun x : ℝ ↦ Real.log ‖g (circleMap 0 R (2 * Real.pi * x))‖) =
            fun x : ℝ ↦ Real.log ‖g (Complex.exp (2 * Real.pi * Complex.I *
              ((x : ℂ) + (t : ℂ) * Complex.I)))‖ := funext fun x ↦ by rw [hcircle x]
        rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hsc
        exact hsc
      rw [havg_eq]
      have hmono := integral_mono_ae hint_lhs (hF_cont.intervalIntegrable 0 1).1 hsub_ae
      rw [← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one] at hmono
      refine hmono.trans_eq ?_
      simp only [F, intervalIntegral.integral_sub
        ((TransferCocycle.continuous_log_norm_qpIterate α
          (hA.continuous_complexifiedSlice ht_mem) n).intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hcomb : (n : ℝ) * (Real.log lam + 2 * Real.pi * t) ≤
        ∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice
              (qpSchrodingerCocycle (E : ℂ) (almostMathieuPotentialFun lam)) t)
            (n : ℤ) x : Mat2ℂ)‖ := by linarith
    rw [le_div_iff₀ hn_pos]; simpa [mul_comm] using hcomb
  refine max_le ?_ hnonneg
  rcases le_or_gt 0 ε with hge | hlt
  · rw [abs_of_nonneg hge]; exact hstep ε
  · rw [abs_of_neg hlt]
    have hv := isAnalyticPotential_almostMathieuPotentialFun
      (by positivity : (0 : ℝ) < |ε| + 1) lam
    have hA := isAnalyticCocycle_qpSchrodingerCocycle hv (E : ℂ)
    have hreal := hasRealSlice_qpSchrodingerCocycle hv E
    have hmem : ε ∈ Ioo (-(|ε| + 1)) (|ε| + 1) := abs_lt.mp (by linarith)
    rw [almostMathieuCocycle_def, ← hA.complexifiedLyapunov_neg α hreal hmem,
      ← almostMathieuCocycle_def]
    exact hstep (-ε)

end Dynamics
