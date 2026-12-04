module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ComplexDeriv
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Jacobi Theta Products and the Theta-Constant Modulus Formula

For a real elliptic modulus `0 < k < 1` with complementary modulus `k' = complementaryModulus k`
and elliptic nome `q = ellipticNome k = exp(-π K' / K)`, this module exposes the four normalized
Jacobi theta-product functions `jacobiQTheta1`, `jacobiQTheta2`, `jacobiQTheta3`, and
`jacobiQTheta4` constructed from `TauCeti.qTheta` (omitting the Euler product `∏ (1 - q^(2n))`
and the `q^(1/4)` factor in `ϑ₁, ϑ₂`), establishes their holomorphy, symmetries, half-period
and quarter-period transformation laws, strip nonvanishing of `jacobiQTheta4`, and proves Jacobi's
theta-constant modulus identity `√q * (jacobiQTheta2 k 0 / jacobiQTheta3 k 0)^2 = k`.

## Main declarations

* Definitions and defining identities: `JacobiElliptic.jacobiQTheta1`,
  `JacobiElliptic.jacobiQTheta2`, `JacobiElliptic.jacobiQTheta3`,
  `JacobiElliptic.jacobiQTheta4`, and their `_def` lemmas.
* Holomorphy, parities, and nonvanishing: `JacobiElliptic.differentiable_jacobiQTheta1`..`4`,
  `JacobiElliptic.jacobiQTheta1_zero`, `JacobiElliptic.jacobiQTheta2_neg`..`4_neg`,
  `JacobiElliptic.jacobiQTheta2_zero_pos_real`..`4_zero_pos_real`,
  `JacobiElliptic.jacobiQTheta4_ne_zero_of_abs_im_lt`.
* Periodicity and quarter-period shifts: `jacobiQTheta1..3_add_two_mul_legendreK`,
  `jacobiQTheta1..4_add_I_mul_legendreK_compl`,
  `jacobiQTheta1..3_add_two_mul_I_mul_legendreK_compl`.
* Quotient formulas and modulus identity: `JacobiElliptic.complexJacobiSn_eq_jacobiQTheta`,
  `JacobiElliptic.complexJacobiCn_eq_jacobiQTheta`,
  `JacobiElliptic.complexJacobiDn_eq_jacobiQTheta`,
  `JacobiElliptic.ellipticModulus_eq_sqrt_nome_mul_qTheta_sq`.

## Source correspondence

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §§21.11, 22.1–22.2 (theta-function quasi-periodicity, elliptic quotients, and
  theta-constant formula for `k`).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace JacobiElliptic

open TauCeti TauCeti.Real

/-! ### Private auxiliary argument and `qTheta` helpers -/

private def thetaU (k : ℝ) (z : ℂ) : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))

private def thetaW (k : ℝ) (z : ℂ) : ℂ := Complex.exp (2 * Complex.I * thetaU k z)

private def thetaS (k : ℝ) : ℂ := (ellipticNome k : ℂ) ^ 2

private lemma thetaU_def (k : ℝ) (z : ℂ) :
    thetaU k z = (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) := rfl

private lemma thetaW_def (k : ℝ) (z : ℂ) :
    thetaW k z = Complex.exp (2 * Complex.I * thetaU k z) := rfl

private lemma thetaS_def (k : ℝ) : thetaS k = (ellipticNome k : ℂ) ^ 2 := rfl

private lemma norm_thetaS_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : ‖thetaS k‖ < 1 := by
  have hq0 := ellipticNome_pos k
  rw [thetaS_def, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  exact pow_lt_one₀ hq0.le (ellipticNome_lt_one hk0 hk1) two_ne_zero

private lemma thetaS_ne_zero (k : ℝ) : thetaS k ≠ 0 := by
  rw [thetaS_def]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')

private lemma thetaW_ne_zero (k : ℝ) (z : ℂ) : thetaW k z ≠ 0 := by
  rw [thetaW_def]; exact Complex.exp_ne_zero _

private lemma thetaW_zero (k : ℝ) : thetaW k 0 = 1 := by simp [thetaW_def, thetaU_def]

private lemma thetaW_neg (k : ℝ) (z : ℂ) : thetaW k (-z) = (thetaW k z)⁻¹ := by
  rw [thetaW_def, thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg]; congr 1; ring

private lemma neg_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    -thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ)))) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hexp : 2 * Real.pi * Complex.I *
      ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ))) =
      2 * Complex.I * thetaU k z + Real.pi * Complex.I := by
    rw [thetaU_def]; field_simp [hK]
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, thetaW_def]; ring

private lemma nome_mul_thetaW_eq_qTheta_arg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    (ellipticNome k : ℂ) * thetaW k z =
      Complex.exp (2 * Real.pi * Complex.I *
        ((z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
          (2 * (legendreK k : ℂ)))) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  rw [hq, thetaW_def, ← Complex.exp_add]; congr 1; rw [thetaU_def]; field_simp [hK]
  calc -(legendreK (complementaryModulus k) : ℂ) + Complex.I * z
      = Complex.I * (z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) := by
        linear_combination -(legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma differentiable_exp_neg_I_thetaU (k : ℝ) :
    Differentiable ℂ fun z : ℂ ↦ Complex.exp (-Complex.I * thetaU k z) := by
  have hu : (fun z : ℂ ↦ Complex.exp (-Complex.I * thetaU k z)) =
      fun z : ℂ ↦ Complex.exp (-Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)))) :=
    funext fun z ↦ by rw [thetaU_def]
  rw [hu]; fun_prop

private lemma ofReal_tprod_eq {f : ℕ → ℝ} (hm : Multipliable f) :
    ((∏' n : ℕ, f n : ℝ) : ℂ) = ∏' n : ℕ, (f n : ℂ) :=
  (hm.hasProd.map (algebraMap ℝ ℂ) Complex.continuous_ofReal).tprod_eq.symm

private lemma qTheta_inv_arg {q w : ℂ} (hw : w ≠ 0) :
    qTheta q w⁻¹ = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def, inv_inv]
  have hprod : (∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) * (1 - q ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
    tprod_congr fun n ↦ mul_comm _ _
  rw [hprod, ← mul_assoc]; congr 1; field_simp [hw]; ring

private lemma qTheta_sq_mul_inv {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) (hnorm : ‖a ^ 2‖ < 1) :
    qTheta (a ^ 2) (a * w⁻¹) = qTheta (a ^ 2) (a * w) := by
  have haw : a * w ≠ 0 := mul_ne_zero ha hw
  have harg : a * w⁻¹ = a ^ 2 * (a * w)⁻¹ := by field_simp [ha, hw]
  rw [harg, qTheta_mul_left hnorm (pow_ne_zero 2 ha) (inv_ne_zero haw),
    qTheta_inv_arg haw, inv_inv]
  field_simp [ha, hw]

private lemma thetaU_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaU k (z + 2 * (legendreK k : ℂ)) = thetaU k z + Real.pi := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  rw [thetaU_def, thetaU_def]; field_simp [hK]

private lemma thetaW_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaW k (z + 2 * (legendreK k : ℂ)) = thetaW k z := by
  rw [thetaW_def, thetaW_def, thetaU_add_two_mul_legendreK hk0 hk1, mul_add, Complex.exp_add,
    show 2 * Complex.I * (Real.pi : ℂ) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_neg_I_mul_thetaU_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    Complex.exp (-Complex.I * thetaU k (z + 2 * (legendreK k : ℂ))) =
      -Complex.exp (-Complex.I * thetaU k z) := by
  rw [thetaU_add_two_mul_legendreK hk0 hk1, mul_add, Complex.exp_add,
    show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

private lemma sqrt_ellipticNomeC_eq (k : ℝ) :
    (√(ellipticNome k) : ℂ) = Complex.exp (-(Real.pi : ℂ) *
      (legendreK (complementaryModulus k) : ℂ) / (2 * (legendreK k : ℂ))) := by
  rw [ellipticNome_def, ← Real.exp_half, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma sqrt_ellipticNomeC_sq (k : ℝ) :
    (√(ellipticNome k) : ℂ) ^ 2 = (ellipticNome k : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (ellipticNome_pos k).le]

private lemma sqrt_ellipticNomeC_ne_zero (k : ℝ) : (√(ellipticNome k) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ellipticNome_pos k)).ne'

private lemma exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    Complex.exp (-Complex.I *
        thetaU k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ))) =
      (√(ellipticNome k) : ℂ)⁻¹ * Complex.exp (-Complex.I * thetaU k z) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  rw [sqrt_ellipticNomeC_eq, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; rw [thetaU_def, thetaU_def]; field_simp [hK]
  calc -(Complex.I * (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)))
      = (legendreK (complementaryModulus k) : ℂ) + -(Complex.I * z) := by
        linear_combination -(legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma thetaW_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    thetaW k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (ellipticNome k : ℂ) * thetaW k z := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hq : (ellipticNome k : ℂ) =
      Complex.exp (-(Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
        (legendreK k : ℂ)) := by
    rw [ellipticNome_def, Complex.ofReal_exp]; push_cast; rfl
  rw [thetaW_def, thetaW_def, hq, ← Complex.exp_add]
  congr 1; rw [thetaU_def, thetaU_def]; field_simp [hK]
  calc Complex.I * (z + Complex.I * (legendreK (complementaryModulus k) : ℂ))
      = -(legendreK (complementaryModulus k) : ℂ) + Complex.I * z := by
        linear_combination (legendreK (complementaryModulus k) : ℂ) * Complex.I_sq

private lemma exp_neg_I_thetaU_sq (k : ℝ) (z : ℂ) :
    Complex.exp (-Complex.I * thetaU k z) * Complex.exp (-Complex.I * thetaU k z) =
      Complex.exp (-2 * Complex.I * thetaU k z) := by
  rw [← Complex.exp_add]; congr 1; ring

/-! ### Normalized Jacobi theta-product definitions and defining equations -/

/-- Normalized Jacobi theta function `ϑ₁` expressed via `TauCeti.qTheta` at modulus `k`,
omitting the constant prefactor `q^(1/4) ∏ (1 - q^(2n))`. -/
def jacobiQTheta1 (k : ℝ) (z : ℂ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (thetaW k z)

/-- Normalized Jacobi theta function `ϑ₂` expressed via `TauCeti.qTheta` at modulus `k`,
omitting the constant prefactor `q^(1/4) ∏ (1 - q^(2n))`. -/
def jacobiQTheta2 (k : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (-thetaW k z)

/-- Normalized Jacobi theta function `ϑ₃` expressed via `TauCeti.qTheta` at modulus `k`,
omitting the constant Euler product `∏ (1 - q^(2n))`. -/
def jacobiQTheta3 (k : ℝ) (z : ℂ) : ℂ :=
  qTheta (thetaS k) (-(ellipticNome k : ℂ) * thetaW k z)

/-- Normalized Jacobi theta function `ϑ₄` expressed via `TauCeti.qTheta` at modulus `k`,
omitting the constant Euler product `∏ (1 - q^(2n))`. -/
def jacobiQTheta4 (k : ℝ) (z : ℂ) : ℂ :=
  qTheta (thetaS k) ((ellipticNome k : ℂ) * thetaW k z)

/-- Explicit `qTheta` representation of `jacobiQTheta1 k z`. -/
theorem jacobiQTheta1_def (k : ℝ) (z : ℂ) :
    jacobiQTheta1 k z =
      let q : ℂ := (ellipticNome k : ℂ)
      let u : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))
      Complex.I * Complex.exp (-Complex.I * u) *
        qTheta (q ^ 2) (Complex.exp (2 * Complex.I * u)) := by
  dsimp only; simp only [jacobiQTheta1, thetaS, thetaW, thetaU]

/-- Explicit `qTheta` representation of `jacobiQTheta2 k z`. -/
theorem jacobiQTheta2_def (k : ℝ) (z : ℂ) :
    jacobiQTheta2 k z =
      let q : ℂ := (ellipticNome k : ℂ)
      let u : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))
      Complex.exp (-Complex.I * u) *
        qTheta (q ^ 2) (-Complex.exp (2 * Complex.I * u)) := by
  dsimp only; simp only [jacobiQTheta2, thetaS, thetaW, thetaU]

/-- Explicit `qTheta` representation of `jacobiQTheta3 k z`. -/
theorem jacobiQTheta3_def (k : ℝ) (z : ℂ) :
    jacobiQTheta3 k z =
      let q : ℂ := (ellipticNome k : ℂ)
      let u : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))
      qTheta (q ^ 2) (-q * Complex.exp (2 * Complex.I * u)) := by
  dsimp only; simp only [jacobiQTheta3, thetaS, thetaW, thetaU]

/-- Explicit `qTheta` representation of `jacobiQTheta4 k z`. -/
theorem jacobiQTheta4_def (k : ℝ) (z : ℂ) :
    jacobiQTheta4 k z =
      let q : ℂ := (ellipticNome k : ℂ)
      let u : ℂ := (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))
      qTheta (q ^ 2) (q * Complex.exp (2 * Complex.I * u)) := by
  dsimp only; simp only [jacobiQTheta4, thetaS, thetaW, thetaU]

/-! ### Holomorphy, parity, values at `0`, and strip nonvanishing -/

/-- For `0 < k < 1`, `jacobiQTheta1 k` is entire on `ℂ`. -/
theorem differentiable_jacobiQTheta1 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (jacobiQTheta1 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have h2 : Differentiable ℂ fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z) := by
    have heq : (fun z : ℂ ↦ qTheta (thetaS k) (thetaW k z)) = fun z : ℂ ↦
        qTheta (thetaS k)
          (Complex.exp (2 * Real.pi * Complex.I * (z / (2 * (legendreK k : ℂ))))) :=
      funext fun z ↦ by rw [thetaW_def, thetaU_def]; congr 2; ring
    rw [heq]; exact (differentiable_qTheta_exp hq).comp (differentiable_id.div_const _)
  rw [show jacobiQTheta1 k = fun z : ℂ ↦
    Complex.I * Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (thetaW k z) from rfl]
  exact ((differentiable_exp_neg_I_thetaU k).const_mul Complex.I).mul h2

/-- For `0 < k < 1`, `jacobiQTheta2 k` is entire on `ℂ`. -/
theorem differentiable_jacobiQTheta2 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (jacobiQTheta2 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have h2 : Differentiable ℂ fun z : ℂ ↦ qTheta (thetaS k) (-thetaW k z) := by
    have heq : (fun z : ℂ ↦ qTheta (thetaS k) (-thetaW k z)) = fun z : ℂ ↦
        qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
          ((z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ))))) :=
      funext fun z ↦ by rw [neg_thetaW_eq_qTheta_arg hk0 hk1]
    rw [heq]
    have hlin : Differentiable ℂ fun z : ℂ ↦
        (z + (legendreK k : ℂ)) / (2 * (legendreK k : ℂ)) :=
      (differentiable_id.add_const _).div_const _
    exact (differentiable_qTheta_exp hq).comp hlin
  rw [show jacobiQTheta2 k = fun z : ℂ ↦
    Complex.exp (-Complex.I * thetaU k z) * qTheta (thetaS k) (-thetaW k z) from rfl]
  exact (differentiable_exp_neg_I_thetaU k).mul h2

/-- For `0 < k < 1`, `jacobiQTheta3 k` is entire on `ℂ`. -/
theorem differentiable_jacobiQTheta3 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (jacobiQTheta3 k) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hq := norm_thetaS_lt_one hk0 hk1
  have heq : jacobiQTheta3 k = fun z : ℂ ↦ qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
      ((z + (legendreK k : ℂ) + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
        (2 * (legendreK k : ℂ))))) := funext fun z ↦ by
    have hsplit : (z + (legendreK k : ℂ) +
        (legendreK (complementaryModulus k) : ℂ) * Complex.I) / (2 * (legendreK k : ℂ)) =
        (z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) / (2 * (legendreK k : ℂ)) +
          1 / 2 := by field_simp [hK]; ring
    rw [jacobiQTheta3, hsplit, mul_add, Complex.exp_add,
      show 2 * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, ← nome_mul_thetaW_eq_qTheta_arg hk0 hk1 z]
    congr 1; ring
  have hlin : Differentiable ℂ fun z : ℂ ↦
      (z + (legendreK k : ℂ) + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
        (2 * (legendreK k : ℂ)) :=
    ((differentiable_id.add_const _).add_const _).div_const _
  rw [heq]
  exact (differentiable_qTheta_exp hq).comp hlin

/-- For `0 < k < 1`, `jacobiQTheta4 k` is entire on `ℂ`. -/
theorem differentiable_jacobiQTheta4 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Differentiable ℂ (jacobiQTheta4 k) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  rw [show jacobiQTheta4 k = fun z : ℂ ↦
    qTheta (thetaS k) (Complex.exp (2 * Real.pi * Complex.I *
      ((z + (legendreK (complementaryModulus k) : ℂ) * Complex.I) /
        (2 * (legendreK k : ℂ))))) from funext fun z ↦ by
    rw [jacobiQTheta4, nome_mul_thetaW_eq_qTheta_arg hk0 hk1]]
  exact (differentiable_qTheta_exp hq).comp ((differentiable_id.add_const _).div_const _)

@[simp, grind =]
theorem jacobiQTheta1_zero (k : ℝ) : jacobiQTheta1 k 0 = 0 := by
  simp [jacobiQTheta1, thetaW_zero]

@[simp, grind =]
theorem jacobiQTheta2_neg (k : ℝ) (z : ℂ) : jacobiQTheta2 k (-z) = jacobiQTheta2 k z := by
  rw [jacobiQTheta2, jacobiQTheta2, thetaW_neg, neg_inv,
    qTheta_inv_arg (neg_ne_zero.2 (thetaW_ne_zero k z))]
  have hexp : Complex.exp (-Complex.I * thetaU k (-z)) * -(-thetaW k z)⁻¹ =
      Complex.exp (-Complex.I * thetaU k z) := by
    rw [neg_inv, neg_neg, thetaW_def, thetaU_def, thetaU_def, ← Complex.exp_neg,
      mul_neg, ← Complex.exp_add]
    congr 1; ring
  calc Complex.exp (-Complex.I * thetaU k (-z)) *
        (-(-thetaW k z)⁻¹ * qTheta (thetaS k) (-thetaW k z))
      = (Complex.exp (-Complex.I * thetaU k (-z)) * -(-thetaW k z)⁻¹) *
        qTheta (thetaS k) (-thetaW k z) := by ring_nf
    _ = _ := by rw [hexp]

@[simp, grind =]
theorem jacobiQTheta3_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta3 k (-z) = jacobiQTheta3 k z := by
  rw [jacobiQTheta3, jacobiQTheta3, thetaW_neg]
  have hsq : (-(ellipticNome k : ℂ)) ^ 2 = thetaS k := by simp [thetaS_def]
  rw [← hsq]
  exact qTheta_sq_mul_inv (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne'))
    (thetaW_ne_zero k z) (by rw [hsq]; exact norm_thetaS_lt_one hk0 hk1)

@[simp, grind =]
theorem jacobiQTheta4_neg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta4 k (-z) = jacobiQTheta4 k z := by
  rw [jacobiQTheta4, jacobiQTheta4, thetaW_neg]
  exact qTheta_sq_mul_inv (Complex.ofReal_ne_zero.2 (ellipticNome_pos k).ne')
    (thetaW_ne_zero k z) (norm_thetaS_lt_one hk0 hk1)

/-- For `0 < k < 1`, `jacobiQTheta2 k 0` is strictly positive real. -/
theorem jacobiQTheta2_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ jacobiQTheta2 k 0 = (r : ℂ) := by
  have hq := norm_thetaS_lt_one hk0 hk1
  have hqR : ‖ellipticNome k ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg (ellipticNome_pos k).le]
    exact pow_lt_one₀ (ellipticNome_pos k).le (ellipticNome_lt_one hk0 hk1) two_ne_zero
  have hprod : ∏' n : ℕ, (1 + thetaS k ^ (n + 1)) ≠ 0 := by
    simpa using tprod_one_sub_pow_mul_ne_zero hq (w := -1) fun n h ↦ by
      have h1 := norm_pow_lt_one hq (Nat.succ_ne_zero n)
      rw [mul_neg_one, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at h
      have hn : ‖thetaS k ^ (n + 1)‖ = 1 := by rw [← norm_neg, ← h, norm_one]
      linarith
  have hreal : (∏' n : ℕ, (1 + thetaS k ^ (n + 1))) =
      ((∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1))) : ℝ) : ℂ) := by
    have hm : Multipliable fun n : ℕ ↦ 1 + ellipticNome k ^ (2 * (n + 1)) := by
      simpa only [pow_mul] using multipliable_one_add_pow hqR
    rw [ofReal_tprod_eq hm]
    refine tprod_congr fun n ↦ ?_
    simp only [thetaS_def]; push_cast; rw [← pow_mul]
  have hr_ne : (∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1)))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  refine ⟨2 * (∏' n : ℕ, (1 + ellipticNome k ^ (2 * (n + 1)))) ^ 2,
    mul_pos two_pos (sq_pos_of_ne_zero hr_ne), ?_⟩
  rw [jacobiQTheta2, thetaU_def, thetaW_zero]
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [qTheta_neg_one hq, hreal]; push_cast; rfl

/-- For `0 < k < 1`, `jacobiQTheta3 k 0` is strictly positive real. -/
theorem jacobiQTheta3_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ jacobiQTheta3 k 0 = (r : ℂ) := by
  have hqR : ‖-ellipticNome k‖ < 1 := by
    rw [norm_neg, Real.norm_of_nonneg (ellipticNome_pos k).le]; exact ellipticNome_lt_one hk0 hk1
  have hq_norm : ‖-(ellipticNome k : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real]; simpa [norm_neg] using hqR
  have hprod : ∏' n : ℕ, (1 - (-(ellipticNome k : ℂ)) ^ (2 * n + 1)) ≠ 0 :=
    tprod_one_sub_pow_odd_ne_zero hq_norm
  have hreal : (∏' n : ℕ, (1 - (-(ellipticNome k : ℂ)) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1)) : ℝ) : ℂ) := by
    rw [ofReal_tprod_eq (multipliable_one_sub_pow_odd hqR)]
    refine tprod_congr fun n ↦ by push_cast; rfl
  have hr_ne : (∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  have hsq : (-(ellipticNome k : ℂ)) ^ 2 = thetaS k := by simp [thetaS_def]
  refine ⟨(∏' n : ℕ, (1 - (-ellipticNome k) ^ (2 * n + 1))) ^ 2, sq_pos_of_ne_zero hr_ne, ?_⟩
  rw [jacobiQTheta3, thetaW_zero, mul_one, ← hsq, qTheta_sq_self hq_norm, hreal]; push_cast; rfl

/-- For `0 < k < 1`, `jacobiQTheta4 k 0` is strictly positive real. -/
theorem jacobiQTheta4_zero_pos_real {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ r : ℝ, 0 < r ∧ jacobiQTheta4 k 0 = (r : ℂ) := by
  have hqR : ‖ellipticNome k‖ < 1 := by
    rw [Real.norm_of_nonneg (ellipticNome_pos k).le]; exact ellipticNome_lt_one hk0 hk1
  have hq_norm : ‖(ellipticNome k : ℂ)‖ < 1 := by rw [Complex.norm_real]; exact hqR
  have hprod : ∏' n : ℕ, (1 - (ellipticNome k : ℂ) ^ (2 * n + 1)) ≠ 0 :=
    tprod_one_sub_pow_odd_ne_zero hq_norm
  have hreal : (∏' n : ℕ, (1 - (ellipticNome k : ℂ) ^ (2 * n + 1))) =
      ((∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1)) : ℝ) : ℂ) := by
    rw [ofReal_tprod_eq (multipliable_one_sub_pow_odd hqR)]
    refine tprod_congr fun n ↦ by push_cast; rfl
  have hr_ne : (∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1))) ≠ 0 := by
    intro h0; rw [h0, Complex.ofReal_zero] at hreal; exact hprod hreal
  refine ⟨(∏' n : ℕ, (1 - ellipticNome k ^ (2 * n + 1))) ^ 2, sq_pos_of_ne_zero hr_ne, ?_⟩
  rw [jacobiQTheta4, thetaW_zero, mul_one]
  change qTheta ((ellipticNome k : ℂ) ^ 2) (ellipticNome k : ℂ) = _
  rw [qTheta_sq_self hq_norm, hreal]; push_cast; rfl

/-- Nonvanishing of `jacobiQTheta2 k 0` for `0 < k < 1`. -/
theorem jacobiQTheta2_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiQTheta2 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := jacobiQTheta2_zero_pos_real hk0 hk1
  rw [h]; exact Complex.ofReal_ne_zero.2 hr.ne'

/-- Nonvanishing of `jacobiQTheta3 k 0` for `0 < k < 1`. -/
theorem jacobiQTheta3_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiQTheta3 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := jacobiQTheta3_zero_pos_real hk0 hk1
  rw [h]; exact Complex.ofReal_ne_zero.2 hr.ne'

/-- Nonvanishing of `jacobiQTheta4 k 0` for `0 < k < 1`. -/
theorem jacobiQTheta4_zero_ne_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    jacobiQTheta4 k 0 ≠ 0 := by
  obtain ⟨r, hr, h⟩ := jacobiQTheta4_zero_pos_real hk0 hk1
  rw [h]; exact Complex.ofReal_ne_zero.2 hr.ne'

/-- Nonvanishing of `jacobiQTheta4 k z` on the open horizontal strip
`{z : ℂ | |z.im| < legendreK (complementaryModulus k)}` (`0 < k < 1`). -/
theorem jacobiQTheta4_ne_zero_of_abs_im_lt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {z : ℂ}
    (hz : |z.im| < legendreK (complementaryModulus k)) : jacobiQTheta4 k z ≠ 0 := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK_pos : 0 < legendreK k := legendreK_pos hk
  have hq0 : 0 < ellipticNome k := ellipticNome_pos k
  have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
  have hW_norm : ‖thetaW k z‖ = Real.exp (-Real.pi * z.im / legendreK k) := by
    have hre : (2 * Complex.I * thetaU k z).re = -Real.pi * z.im / legendreK k := by
      have h1 : 2 * Complex.I * thetaU k z =
          ((Real.pi / legendreK k : ℝ) : ℂ) * (Complex.I * z) := by
        rw [thetaU_def]; push_cast; ring
      rw [h1, Complex.re_ofReal_mul]; simp; ring
    rw [thetaW_def, Complex.norm_exp, hre]
  have harg_bounds : -Real.pi * legendreK (complementaryModulus k) / legendreK k <
      -Real.pi * z.im / legendreK k ∧
      -Real.pi * z.im / legendreK k <
      Real.pi * legendreK (complementaryModulus k) / legendreK k := by
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    constructor
    · exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hK_pos
    · exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hK_pos
  have hW_gt : ellipticNome k < ‖thetaW k z‖ := by
    rw [hW_norm, ellipticNome_def]; exact Real.exp_lt_exp.2 harg_bounds.1
  have hW_lt : ‖thetaW k z‖ < (ellipticNome k)⁻¹ := by
    rw [hW_norm, ellipticNome_def, ← Real.exp_neg]
    have hneg : -(-Real.pi * legendreK (complementaryModulus k) / legendreK k) =
        Real.pi * legendreK (complementaryModulus k) / legendreK k := by ring
    rw [hneg]; exact Real.exp_lt_exp.2 harg_bounds.2
  have harg_gt : ellipticNome k ^ 2 < ‖(ellipticNome k : ℂ) * thetaW k z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, sq]
    exact mul_lt_mul_of_pos_left hW_gt hq0
  have harg_lt : ‖(ellipticNome k : ℂ) * thetaW k z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    calc ellipticNome k * ‖thetaW k z‖ < ellipticNome k * (ellipticNome k)⁻¹ :=
          mul_lt_mul_of_pos_left hW_lt hq0
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  rw [jacobiQTheta4]
  refine qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) fun n hn ↦ ?_
  have hnorm : ‖(ellipticNome k : ℂ) * thetaW k z‖ = (ellipticNome k ^ 2) ^ n := by
    rw [hn, thetaS_def, norm_zpow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  rcases le_total n 0 with hn0 | hn1
  · rcases eq_or_lt_of_le hn0 with rfl | hneg
    · simp only [zpow_zero] at hnorm; linarith
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (by omega : n ≤ 0)
      rw [zpow_neg, zpow_natCast] at hnorm
      have hle : (ellipticNome k ^ 2) ^ m ≤ 1 :=
        pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hq0.le hq1.le)
      have hge : 1 ≤ ((ellipticNome k ^ 2) ^ m)⁻¹ :=
        (one_le_inv₀ (pow_pos (sq_pos_of_pos hq0) m)).2 hle
      linarith
  · rcases eq_or_lt_of_le hn1 with rfl | hpos
    · simp only [zpow_zero] at hnorm; linarith
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      have hm1 : 1 ≤ m := by omega
      rw [zpow_natCast] at hnorm
      have hsq1 : ellipticNome k ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
      have hle : (ellipticNome k ^ 2) ^ m ≤ ellipticNome k ^ 2 :=
        (pow_le_pow_of_le_one (sq_nonneg _) hsq1.le hm1).trans_eq (pow_one _)
      linarith

/-! ### Quarter-period and half-period transformation laws -/

/-- Shifting `z` by `2 K(k)` negates `jacobiQTheta1 k`. -/
theorem jacobiQTheta1_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta1 k (z + 2 * (legendreK k : ℂ)) = -jacobiQTheta1 k z := by
  rw [jacobiQTheta1, jacobiQTheta1, exp_neg_I_mul_thetaU_add_two_mul_legendreK hk0 hk1,
    thetaW_add_two_mul_legendreK hk0 hk1]
  ring

/-- Shifting `z` by `2 K(k)` negates `jacobiQTheta2 k`. -/
theorem jacobiQTheta2_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta2 k (z + 2 * (legendreK k : ℂ)) = -jacobiQTheta2 k z := by
  rw [jacobiQTheta2, jacobiQTheta2, exp_neg_I_mul_thetaU_add_two_mul_legendreK hk0 hk1,
    thetaW_add_two_mul_legendreK hk0 hk1]
  ring

/-- Shifting `z` by `2 K(k)` preserves `jacobiQTheta3 k`. -/
theorem jacobiQTheta3_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta3 k (z + 2 * (legendreK k : ℂ)) = jacobiQTheta3 k z := by
  rw [jacobiQTheta3, jacobiQTheta3, thetaW_add_two_mul_legendreK hk0 hk1]

/-- Shifting `z` by `2 K(k)` preserves `jacobiQTheta4 k`. -/
theorem jacobiQTheta4_add_two_mul_legendreK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta4 k (z + 2 * (legendreK k : ℂ)) = jacobiQTheta4 k z := by
  rw [jacobiQTheta4, jacobiQTheta4, thetaW_add_two_mul_legendreK hk0 hk1]

/-- Shifting `z` by `i K'(k)` maps `jacobiQTheta1 k` to a multiple of `jacobiQTheta4 k`. -/
theorem jacobiQTheta1_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta1 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.I * (√(ellipticNome k) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) *
        jacobiQTheta4 k z := by
  rw [jacobiQTheta1, jacobiQTheta4, exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1,
    thetaW_add_I_mul_legendreK_compl hk0 hk1, thetaU_def,
    show -Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
      -Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) by ring]
  ring

/-- Shifting `z` by `i K'(k)` maps `jacobiQTheta2 k` to a multiple of `jacobiQTheta3 k`. -/
theorem jacobiQTheta2_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta2 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (√(ellipticNome k) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) *
        jacobiQTheta3 k z := by
  rw [jacobiQTheta2, jacobiQTheta3, exp_neg_I_mul_thetaU_add_I_mul_legendreK_compl hk0 hk1,
    thetaW_add_I_mul_legendreK_compl hk0 hk1, thetaU_def,
    show -Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
      -Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) by ring,
    show -((ellipticNome k : ℂ) * thetaW k z) = -(ellipticNome k : ℂ) * thetaW k z by ring]

/-- Shifting `z` by `i K'(k)` maps `jacobiQTheta3 k` to a multiple of `jacobiQTheta2 k`. -/
theorem jacobiQTheta3_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta3 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) *
        jacobiQTheta2 k z := by
  rw [jacobiQTheta3, jacobiQTheta2, thetaW_add_I_mul_legendreK_compl hk0 hk1]
  have harg : -(ellipticNome k : ℂ) * ((ellipticNome k : ℂ) * thetaW k z) =
      thetaS k * (-thetaW k z) := by rw [thetaS_def]; ring
  rw [harg, qTheta_mul_left (norm_thetaS_lt_one hk0 hk1) (thetaS_ne_zero k)
    (neg_ne_zero.2 (thetaW_ne_zero k z)), thetaW_def, inv_neg, ← Complex.exp_neg,
    show -(2 * Complex.I * thetaU k z) =
      (-Complex.I * thetaU k z) + (-Complex.I * thetaU k z) by ring,
    Complex.exp_add, thetaU_def,
    show -Complex.I * ((Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
      -Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ)) by ring]
  ring

/-- Shifting `z` by `i K'(k)` maps `jacobiQTheta4 k` to a multiple of `jacobiQTheta1 k`. -/
theorem jacobiQTheta4_add_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    jacobiQTheta4 k (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) *
        jacobiQTheta1 k z := by
  rw [jacobiQTheta4, jacobiQTheta1, thetaW_add_I_mul_legendreK_compl hk0 hk1]
  have harg : (ellipticNome k : ℂ) * ((ellipticNome k : ℂ) * thetaW k z) =
      thetaS k * thetaW k z := by rw [thetaS_def]; ring
  rw [harg, qTheta_mul_left (norm_thetaS_lt_one hk0 hk1) (thetaS_ne_zero k) (thetaW_ne_zero k z),
    thetaW_def, ← Complex.exp_neg,
    show -(2 * Complex.I * thetaU k z) =
      (-Complex.I * thetaU k z) + (-Complex.I * thetaU k z) by ring,
    Complex.exp_add, thetaU_def]
  ring_nf; rw [Complex.I_sq]; ring

private lemma exp_shift_I_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    Complex.exp (-Complex.I * (Real.pi : ℂ) *
        (z + Complex.I * (legendreK (complementaryModulus k) : ℂ)) / (2 * (legendreK k : ℂ))) *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (2 * (legendreK k : ℂ))) =
      (√(ellipticNome k) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  rw [sqrt_ellipticNomeC_eq, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp [hK]; ring_nf; rw [Complex.I_sq]; ring

/-- Quasi-periodicity of `jacobiQTheta1 k` under `+ 2 i K'(k)`. -/
theorem jacobiQTheta1_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    jacobiQTheta1 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      -(ellipticNome k : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) *
        jacobiQTheta1 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    jacobiQTheta1_add_I_mul_legendreK_compl hk0 hk1,
    jacobiQTheta4_add_I_mul_legendreK_compl hk0 hk1]
  have hexp := exp_shift_I_legendreK_compl hk0 hk1 z
  have hr_sq : (√(ellipticNome k) : ℂ)⁻¹ * (√(ellipticNome k) : ℂ)⁻¹ =
      (ellipticNome k : ℂ)⁻¹ := by rw [← mul_inv, ← sq, sqrt_ellipticNomeC_sq]
  linear_combination (Complex.I ^ 2 * (√(ellipticNome k) : ℂ)⁻¹ * jacobiQTheta1 k z) * hexp +
    ((√(ellipticNome k) : ℂ)⁻¹ * (√(ellipticNome k) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) *
      jacobiQTheta1 k z) * Complex.I_sq -
    (Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) * jacobiQTheta1 k z) *
      hr_sq

/-- Quasi-periodicity of `jacobiQTheta2 k` under `+ 2 i K'(k)`. -/
theorem jacobiQTheta2_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    jacobiQTheta2 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (ellipticNome k : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) *
        jacobiQTheta2 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    jacobiQTheta2_add_I_mul_legendreK_compl hk0 hk1,
    jacobiQTheta3_add_I_mul_legendreK_compl hk0 hk1]
  have hexp := exp_shift_I_legendreK_compl hk0 hk1 z
  have hr_sq : (√(ellipticNome k) : ℂ)⁻¹ * (√(ellipticNome k) : ℂ)⁻¹ =
      (ellipticNome k : ℂ)⁻¹ := by rw [← mul_inv, ← sq, sqrt_ellipticNomeC_sq]
  linear_combination ((√(ellipticNome k) : ℂ)⁻¹ * jacobiQTheta2 k z) * hexp +
    (Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) * jacobiQTheta2 k z) * hr_sq

/-- Quasi-periodicity of `jacobiQTheta3 k` under `+ 2 i K'(k)`. -/
theorem jacobiQTheta3_add_two_mul_I_mul_legendreK_compl {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (z : ℂ) :
    jacobiQTheta3 k (z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
      (ellipticNome k : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) *
        jacobiQTheta3 k z := by
  rw [show z + 2 * Complex.I * (legendreK (complementaryModulus k) : ℂ) =
      z + Complex.I * (legendreK (complementaryModulus k) : ℂ) +
        Complex.I * (legendreK (complementaryModulus k) : ℂ) by ring,
    jacobiQTheta3_add_I_mul_legendreK_compl hk0 hk1,
    jacobiQTheta2_add_I_mul_legendreK_compl hk0 hk1]
  have hexp := exp_shift_I_legendreK_compl hk0 hk1 z
  have hr_sq : (√(ellipticNome k) : ℂ)⁻¹ * (√(ellipticNome k) : ℂ)⁻¹ =
      (ellipticNome k : ℂ)⁻¹ := by rw [← mul_inv, ← sq, sqrt_ellipticNomeC_sq]
  linear_combination ((√(ellipticNome k) : ℂ)⁻¹ * jacobiQTheta3 k z) * hexp +
    (Complex.exp (-Complex.I * (Real.pi : ℂ) * z / (legendreK k : ℂ)) * jacobiQTheta3 k z) * hr_sq


/-! ### Theta-quotient representation of complex Jacobi elliptic functions and `k` -/

/-- Expression of `complexJacobiSn k z` as a quotient of `jacobiQTheta` functions (`0 < k < 1`). -/
theorem complexJacobiSn_eq_jacobiQTheta {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    complexJacobiSn k z =
      (jacobiQTheta3 k 0 / jacobiQTheta2 k 0) * (jacobiQTheta1 k z / jacobiQTheta4 k z) := by
  have hk : k ^ 2 < 1 := by nlinarith
  rw [complexJacobiSn_def hk hk0.ne', abs_of_pos hk0]; dsimp only
  simp only [jacobiQTheta1, jacobiQTheta2, jacobiQTheta3, jacobiQTheta4,
    thetaS_def, thetaW_def, thetaU_def, mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

/-- Expression of `complexJacobiCn k z` as a quotient of `jacobiQTheta` functions (`0 < k < 1`). -/
theorem complexJacobiCn_eq_jacobiQTheta {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    complexJacobiCn k z =
      (jacobiQTheta4 k 0 / jacobiQTheta2 k 0) * (jacobiQTheta2 k z / jacobiQTheta4 k z) := by
  have hk : k ^ 2 < 1 := by nlinarith
  rw [complexJacobiCn_def hk hk0.ne', abs_of_pos hk0]; dsimp only
  simp only [jacobiQTheta2, jacobiQTheta4, thetaS_def, thetaW_def, thetaU_def,
    mul_zero, zero_div, Complex.exp_zero, one_mul, mul_one]
  congr 2 <;> ring_nf

/-- Expression of `complexJacobiDn k z` as a quotient of `jacobiQTheta` functions (`0 < k < 1`). -/
theorem complexJacobiDn_eq_jacobiQTheta {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : ℂ) :
    complexJacobiDn k z =
      (jacobiQTheta4 k 0 / jacobiQTheta3 k 0) * (jacobiQTheta3 k z / jacobiQTheta4 k z) := by
  have hk : k ^ 2 < 1 := by nlinarith
  rw [complexJacobiDn_def hk hk0.ne', abs_of_pos hk0]; dsimp only
  simp only [jacobiQTheta3, jacobiQTheta4, thetaS_def, thetaW_def, thetaU_def,
    mul_zero, zero_div, Complex.exp_zero, mul_one]
  congr 2 <;> ring_nf

/-- **Jacobi's theta-constant formula for the elliptic modulus**: for `0 < k < 1`,
`(k : ℂ) = √(ellipticNome k) * (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2`. -/
theorem ellipticModulus_eq_sqrt_nome_mul_qTheta_sq {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (k : ℂ) =
      (√(ellipticNome k) : ℂ) * (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2 := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hK : (legendreK k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (legendreK_pos hk).ne'
  have hK' : 0 < legendreK (complementaryModulus k) :=
    legendreK_pos (complementaryModulus_sq_lt_one hk0.ne')
  set κ : ℂ := (√(ellipticNome k) : ℂ) * (jacobiQTheta2 k 0 / jacobiQTheta3 k 0) ^ 2
  have hκ_pos : 0 < κ.re ∧ κ.im = 0 := by
    obtain ⟨r2, hr2_pos, hr2⟩ := jacobiQTheta2_zero_pos_real hk0 hk1
    obtain ⟨r3, hr3_pos, hr3⟩ := jacobiQTheta3_zero_pos_real hk0 hk1
    simp only [κ, hr2, hr3]
    norm_cast
    exact ⟨mul_pos (Real.sqrt_pos.2 (ellipticNome_pos k)) (sq_pos_of_pos (div_pos hr2_pos hr3_pos)),
      rfl⟩
  have hκ_ne : κ ≠ 0 := fun h0 ↦ lt_irrefl 0 (by simpa [h0] using hκ_pos.1)
  set z₀ : ℂ := -Complex.I * (legendreK (complementaryModulus k) : ℂ) / 2
  have hz₀_im : |z₀.im| < legendreK (complementaryModulus k) := by
    have him : z₀.im = -legendreK (complementaryModulus k) / 2 := by simp [z₀]
    rw [him, abs_div, abs_neg, abs_of_pos hK', abs_of_pos two_pos]
    linarith
  have hz₀_shift_im : |(z₀ + Complex.I * (legendreK (complementaryModulus k) : ℂ)).im| <
      legendreK (complementaryModulus k) := by
    have him : (z₀ + Complex.I * (legendreK (complementaryModulus k) : ℂ)).im =
        legendreK (complementaryModulus k) / 2 := by simp [z₀]; ring
    rw [him, abs_div, abs_of_pos hK', abs_of_pos two_pos]
    linarith
  have h4z₀ : jacobiQTheta4 k z₀ ≠ 0 := jacobiQTheta4_ne_zero_of_abs_im_lt hk0 hk1 hz₀_im
  have h1z₀ : jacobiQTheta1 k z₀ ≠ 0 := by
    have hI : Complex.I * (Real.pi : ℂ) * z₀ / (legendreK k : ℂ) =
        ((Real.pi * legendreK (complementaryModulus k) / (2 * legendreK k) : ℝ) : ℂ) := by
      simp only [z₀]; push_cast
      calc Complex.I * (Real.pi : ℂ) *
            (-Complex.I * (legendreK (complementaryModulus k) : ℂ) / 2) / (legendreK k : ℂ)
          = -(Complex.I ^ 2) * (Real.pi : ℂ) * (legendreK (complementaryModulus k) : ℂ) /
              (2 * (legendreK k : ℂ)) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    have hW_norm : ‖thetaW k z₀‖ = (√(ellipticNome k))⁻¹ := by
      rw [thetaW_def, show 2 * Complex.I * thetaU k z₀ =
          Complex.I * (Real.pi : ℂ) * z₀ / (legendreK k : ℂ) by rw [thetaU_def]; ring,
        hI, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ellipticNome_def, ← Real.exp_half, ← Real.exp_neg]
      congr 1; ring
    have hq0 : 0 < ellipticNome k := ellipticNome_pos k
    have hq1 : ellipticNome k < 1 := ellipticNome_lt_one hk0 hk1
    have hsqrt_lt : √(ellipticNome k) < 1 := Real.sqrt_lt' one_pos |>.2 (by simpa using hq1)
    have hsqrt_pos : 0 < √(ellipticNome k) := Real.sqrt_pos.2 hq0
    have hinv_gt_one : 1 < (√(ellipticNome k))⁻¹ := (one_lt_inv₀ hsqrt_pos).2 hsqrt_lt
    have hinv_lt_q : (√(ellipticNome k))⁻¹ < (ellipticNome k)⁻¹ := by
      rw [inv_lt_inv₀ hsqrt_pos hq0]
      calc ellipticNome k = √(ellipticNome k) * √(ellipticNome k) :=
            (Real.mul_self_sqrt hq0.le).symm
        _ < √(ellipticNome k) * 1 := mul_lt_mul_of_pos_left hsqrt_lt hsqrt_pos
        _ = √(ellipticNome k) := mul_one _
    have hq_lt_q2 : (ellipticNome k)⁻¹ < (ellipticNome k ^ 2)⁻¹ :=
      (inv_lt_inv₀ hq0 (sq_pos_of_pos hq0)).2 (by nlinarith)
    rw [jacobiQTheta1]
    refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
      (qTheta_ne_zero (norm_thetaS_lt_one hk0 hk1) fun n hn ↦ ?_)
    have hnorm := congr_arg norm hn
    rw [hW_norm, thetaS_def, norm_zpow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq0.le] at hnorm
    rcases le_total n 0 with hn0 | hn1
    · rcases eq_or_lt_of_le hn0 with rfl | hneg
      · simp at hnorm; linarith
      · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat (by omega : n ≤ 0)
        have hm1 : 1 ≤ m := by omega
        rw [zpow_neg, zpow_natCast, ← pow_mul] at hnorm
        have hle : ellipticNome k ^ (2 * m) ≤ ellipticNome k ^ 2 :=
          pow_le_pow_of_le_one hq0.le hq1.le (by omega : 2 ≤ 2 * m)
        have hinv_le : (ellipticNome k ^ 2)⁻¹ ≤ (ellipticNome k ^ (2 * m))⁻¹ :=
          inv_anti₀ (pow_pos hq0 (2 * m)) hle
        linarith
    · rcases eq_or_lt_of_le hn1 with rfl | hpos
      · simp at hnorm; linarith
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
        rw [zpow_natCast] at hnorm
        have hle : (ellipticNome k ^ 2) ^ m ≤ 1 :=
          pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hq0.le hq1.le)
        linarith
  have hsn_z₀_ne : complexJacobiSn k z₀ ≠ 0 := by
    rw [complexJacobiSn_eq_jacobiQTheta hk0 hk1]
    exact mul_ne_zero
      (div_ne_zero (jacobiQTheta3_zero_ne_zero hk0 hk1) (jacobiQTheta2_zero_ne_zero hk0 hk1))
      (div_ne_zero h1z₀ h4z₀)
  have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ) * z₀ / (2 * (legendreK k : ℂ))) ≠ 0 :=
    Complex.exp_ne_zero _
  have hsn_shift :
      complexJacobiSn k (z₀ + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
        (κ * complexJacobiSn k z₀)⁻¹ := by
    rw [complexJacobiSn_eq_jacobiQTheta hk0 hk1, complexJacobiSn_eq_jacobiQTheta hk0 hk1,
      jacobiQTheta1_add_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta4_add_I_mul_legendreK_compl hk0 hk1]
    dsimp only [κ]
    field_simp [h1z₀, hexp, jacobiQTheta2_zero_ne_zero hk0 hk1,
      jacobiQTheta3_zero_ne_zero hk0 hk1, jacobiQTheta4_zero_ne_zero hk0 hk1,
      sqrt_ellipticNomeC_ne_zero k]
  have hcn_shift :
      complexJacobiCn k (z₀ + Complex.I * (legendreK (complementaryModulus k) : ℂ)) =
        -Complex.I * complexJacobiDn k z₀ / (κ * complexJacobiSn k z₀) := by
    rw [complexJacobiCn_eq_jacobiQTheta hk0 hk1, complexJacobiDn_eq_jacobiQTheta hk0 hk1,
      complexJacobiSn_eq_jacobiQTheta hk0 hk1,
      jacobiQTheta2_add_I_mul_legendreK_compl hk0 hk1,
      jacobiQTheta4_add_I_mul_legendreK_compl hk0 hk1]
    dsimp only [κ]
    field_simp [h1z₀, h4z₀, hexp, jacobiQTheta2_zero_ne_zero hk0 hk1,
      jacobiQTheta3_zero_ne_zero hk0 hk1, jacobiQTheta4_zero_ne_zero hk0 hk1,
      sqrt_ellipticNomeC_ne_zero k]
    ring_nf; rw [Complex.I_sq]; ring
  have hpyth := complexJacobiSn_sq_add_complexJacobiCn_sq hk hz₀_shift_im
  rw [hsn_shift, hcn_shift] at hpyth
  have h2 := complexJacobiDn_sq_add_sq_mul_complexJacobiSn_sq hk hz₀_im
  have hdn_sq : 1 - complexJacobiDn k z₀ ^ 2 = (k : ℂ) ^ 2 * complexJacobiSn k z₀ ^ 2 := by
    linear_combination -h2
  have hdiv_eq : (1 - complexJacobiDn k z₀ ^ 2) / (κ * complexJacobiSn k z₀) ^ 2 = 1 := by
    calc (1 - complexJacobiDn k z₀ ^ 2) / (κ * complexJacobiSn k z₀) ^ 2
        = (κ * complexJacobiSn k z₀)⁻¹ ^ 2 +
            (-Complex.I * complexJacobiDn k z₀ / (κ * complexJacobiSn k z₀)) ^ 2 := by
          field_simp [hκ_ne, hsn_z₀_ne]
          linear_combination -(complexJacobiDn k z₀ ^ 2) * Complex.I_sq
      _ = 1 := hpyth
  rw [hdn_sq] at hdiv_eq
  have hk_sn_ne : (κ * complexJacobiSn k z₀) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hκ_ne hsn_z₀_ne)
  have hmul : (k : ℂ) ^ 2 * complexJacobiSn k z₀ ^ 2 = (κ * complexJacobiSn k z₀) ^ 2 :=
    (div_eq_one_iff_eq hk_sn_ne).1 hdiv_eq
  have hsq_eq : κ ^ 2 = (k : ℂ) ^ 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 hsn_z₀_ne) (by linear_combination hmul.symm)
  have hfactor : (κ - (k : ℂ)) * (κ + (k : ℂ)) = 0 := by linear_combination hsq_eq
  have hplus_ne : κ + (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hκ_pos.1]
  exact (sub_eq_zero.1 ((mul_eq_zero.1 hfactor).resolve_right hplus_ne)).symm

end JacobiElliptic

end
