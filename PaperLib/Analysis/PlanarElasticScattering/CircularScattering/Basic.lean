module

public import PaperLib.Analysis.PlanarElasticScattering.BettiKupradze
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition

/-!
# Polar Modal Boundary Matrices and Multipole Evaluation on Circles

Polar orthonormal frame `(r̂(θ), θ̂(θ))`, diagonal parity involution `Σ_3 = diag(1, -1)`, `2 × 2`
modal radial–tangential boundary displacement and traction matrices `D_n` and `T_n` (regular `J_n`,
outgoing `H_n^{(1)}`, and incoming `H_n^{(2)}`), rigid and cavity modal scattering and transition
matrices on a circle of radius `a > 0`, and exact polar multipole displacement and conormal
traction evaluations at `x = a • r̂(θ)`.

## Main declarations

- `Elasticity.polarRadialVec`, `Elasticity.polarTangentialVec`, `Elasticity.parityDiagMat`: polar
  orthonormal frame on `EuclideanSpace ℝ (Fin 2)` and parity involution `Σ_3 = diag(1, -1)`.
- `Elasticity.modalDispMatrix`, `Elasticity.modalDispReg`, `Elasticity.modalDispOut`,
  `Elasticity.modalDispIn`, `Elasticity.modalTractionMatrix`, `Elasticity.modalTractionReg`,
  `Elasticity.modalTractionOut`, `Elasticity.modalTractionIn`: `2 × 2` modal displacement and
  traction matrices on `|x| = a`.
- `Elasticity.rigidModalSMatrix`, `Elasticity.rigidModalTransitionMatrix`,
  `Elasticity.cavityModalSMatrix`, `Elasticity.cavityModalTransitionMatrix`: `2 × 2` modal elastic
  scattering and transition matrices.
- `Elasticity.planarBilinDot_polarRadialVec_helmholtzClebsch_multipole`,
  `Elasticity.planarBilinDot_polarTangentialVec_helmholtzClebsch_multipole`,
  `Elasticity.planarBilinDot_polarRadialVec_conormalTraction_multipole`,
  `Elasticity.planarBilinDot_polarTangentialVec_conormalTraction_multipole`: exact polar multipole
  displacement and conormal traction evaluations at `x = a • polarRadialVec θ`.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix
open scoped ContDiff Real Topology

/-! ### Polar Orthonormal Frame, Parity Involution, and Modal Boundary/Scattering Matrices -/

section CircularModalDefs

/-- Polar unit radial vector `r̂(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarRadialVec (theta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (Real.cos theta) (Real.sin theta)

/-- Definitional unfolding of `polarRadialVec`. -/
lemma polarRadialVec_def (theta : ℝ) :
    polarRadialVec theta = planarRealVecMk (Real.cos theta) (Real.sin theta) := rfl

/-- First coordinate `(polarRadialVec θ) 0 = cos θ`. -/
@[simp, grind =] lemma polarRadialVec_zero_apply (theta : ℝ) :
    polarRadialVec theta 0 = Real.cos theta := rfl

/-- Second coordinate `(polarRadialVec θ) 1 = sin θ`. -/
@[simp, grind =] lemma polarRadialVec_one_apply (theta : ℝ) :
    polarRadialVec theta 1 = Real.sin theta := rfl

/-- Polar unit tangential vector `θ̂(θ) = (-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarTangentialVec (theta : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (-Real.sin theta) (Real.cos theta)

/-- Definitional unfolding of `polarTangentialVec`. -/
lemma polarTangentialVec_def (theta : ℝ) :
    polarTangentialVec theta = planarRealVecMk (-Real.sin theta) (Real.cos theta) := rfl

/-- First coordinate `(polarTangentialVec θ) 0 = -sin θ`. -/
@[simp, grind =] lemma polarTangentialVec_zero_apply (theta : ℝ) :
    polarTangentialVec theta 0 = -Real.sin theta := rfl

/-- Second coordinate `(polarTangentialVec θ) 1 = cos θ`. -/
@[simp, grind =] lemma polarTangentialVec_one_apply (theta : ℝ) :
    polarTangentialVec theta 1 = Real.cos theta := rfl

/-- Identification `polarTangentialVec θ = orthogVec (polarRadialVec θ)`. -/
@[simp, grind =] theorem orthogVec_polarRadialVec (theta : ℝ) :
    orthogVec (polarRadialVec theta) = polarTangentialVec theta :=
  euclideanRealFinTwo_ext rfl rfl

/-- Unit Euclidean norm `‖polarRadialVec θ‖ = 1` for every angle `θ ∈ ℝ`. -/
@[simp, grind =] theorem norm_polarRadialVec (theta : ℝ) : ‖polarRadialVec theta‖ = 1 := by
  have hsq : ‖polarRadialVec theta‖ ^ 2 = 1 := by
    rw [polarRadialVec_def, norm_sq_planarRealVecMk, Real.cos_sq_add_sin_sq]
  nlinarith [hsq, norm_nonneg (polarRadialVec theta)]

/-- Unit Euclidean norm `‖polarTangentialVec θ‖ = 1` for every angle `θ ∈ ℝ`. -/
@[simp, grind =] theorem norm_polarTangentialVec (theta : ℝ) : ‖polarTangentialVec theta‖ = 1 := by
  rw [← orthogVec_polarRadialVec, norm_orthogVec, norm_polarRadialVec]

/-- Euclidean orthogonality `⟪polarRadialVec θ, polarTangentialVec θ⟫_ℝ = 0`. -/
@[simp, grind =] theorem inner_polarRadialVec_polarTangentialVec (theta : ℝ) :
    ⟪polarRadialVec theta, polarTangentialVec theta⟫_ℝ = 0 := by
  rw [← orthogVec_polarRadialVec, inner_self_orthogVec]

/-- Evaluating `polarPhasor` on `a • polarRadialVec θ` (`0 < a`) recovers `exp(i θ)`. -/
theorem polarPhasor_smul_polarRadialVec {a : ℝ} (ha : 0 < a) (theta : ℝ) :
    polarPhasor (a • polarRadialVec theta) = Complex.exp (Complex.I * (theta : ℂ)) := by
  have hx_norm : ‖a • polarRadialVec theta‖ = a := by
    rw [norm_smul, norm_polarRadialVec, Real.norm_of_nonneg ha.le, mul_one]
  rw [polarPhasor_of_ne_zero (norm_ne_zero_iff.mp (hx_norm.symm ▸ ha.ne')), hx_norm,
    mul_comm Complex.I (theta : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [PiLp.smul_apply, polarRadialVec_zero_apply, polarRadialVec_one_apply, smul_eq_mul,
    Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

/-- Evaluating `(polarPhasor (a • polarRadialVec θ)) ^ n` (`0 < a`, `n : ℤ`) gives `exp(i n θ)`. -/
theorem polarPhasor_smul_polarRadialVec_zpow {a : ℝ} (ha : 0 < a) (n : ℤ) (theta : ℝ) :
    (polarPhasor (a • polarRadialVec theta)) ^ n =
      Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) := by
  rw [polarPhasor_smul_polarRadialVec ha theta, ← Complex.exp_int_mul]; congr 1; ring

/-- Diagonal `2 × 2` parity involution `Σ_3 = diag(1, -1)` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def parityDiagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional unfolding of `parityDiagMat`. -/
lemma parityDiagMat_def :
    parityDiagMat = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

/-- Entrywise evaluation of `parityDiagMat`. -/
@[simp, grind =] lemma parityDiagMat_apply (i j : Fin 2) :
    parityDiagMat i j = if i = j then (if i = 0 then 1 else -1) else 0 := rfl

/-- Involution property `Σ_3 * Σ_3 = 1` of `parityDiagMat`. -/
@[simp, grind =] theorem parityDiagMat_mul_self : parityDiagMat * parityDiagMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Hermitian self-adjointness `Σ_3ᴴ = Σ_3` of `parityDiagMat`. -/
@[simp, grind =] theorem conjTranspose_parityDiagMat :
    parityDiagMat.conjTranspose = parityDiagMat := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transpose symmetry `Σ_3ᵀ = Σ_3` of `parityDiagMat`. -/
@[simp, grind =] theorem transpose_parityDiagMat : parityDiagMat.transpose = parityDiagMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise complex-conjugation invariance of `parityDiagMat`. -/
@[simp, grind =] theorem map_conj_parityDiagMat :
    parityDiagMat.map ⇑(starRingEnd ℂ) = parityDiagMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise `star`-invariance of `parityDiagMat`. -/
theorem map_star_parityDiagMat : parityDiagMat.map star = parityDiagMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `2 × 2` modal radial–tangential boundary displacement matrix `D_n(Z^p_n, Z^s_n; a)` on `|x| = a`
factored by `e^{i n θ}`. -/
noncomputable def modalDispMatrix (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (a : ℂ)⁻¹ * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
          deriv Zp (pWaveNumber lam mu rho omega * a)
      else (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zs (sWaveNumber mu rho omega * a))
    else
      if j = 0 then (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zp (pWaveNumber lam mu rho omega * a))
      else -(a : ℂ)⁻¹ * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
          deriv Zs (sWaveNumber mu rho omega * a)

/-- Definitional unfolding of `modalDispMatrix`. -/
lemma modalDispMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalDispMatrix lam mu rho omega a n Zp Zs = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then (a : ℂ)⁻¹ * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
            deriv Zp (pWaveNumber lam mu rho omega * a)
        else (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zs (sWaveNumber mu rho omega * a))
      else
        if j = 0 then (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zp (pWaveNumber lam mu rho omega * a))
        else -(a : ℂ)⁻¹ * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
            deriv Zs (sWaveNumber mu rho omega * a) := rfl

/-- `(0, 0)` (radial–compressional) entry of `modalDispMatrix`. -/
@[simp, grind =] lemma modalDispMatrix_zero_zero (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalDispMatrix lam mu rho omega a n Zp Zs 0 0 =
      (a : ℂ)⁻¹ * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
        deriv Zp (pWaveNumber lam mu rho omega * a) := rfl

/-- `(0, 1)` (radial–shear) entry of `modalDispMatrix`. -/
@[simp, grind =] lemma modalDispMatrix_zero_one (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalDispMatrix lam mu rho omega a n Zp Zs 0 1 =
      (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zs (sWaveNumber mu rho omega * a)) := rfl

/-- `(1, 0)` (tangential–compressional) entry of `modalDispMatrix`. -/
@[simp, grind =] lemma modalDispMatrix_one_zero (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalDispMatrix lam mu rho omega a n Zp Zs 1 0 =
      (a : ℂ)⁻¹ * (Complex.I * (n : ℂ) * Zp (pWaveNumber lam mu rho omega * a)) := rfl

/-- `(1, 1)` (tangential–shear) entry of `modalDispMatrix`. -/
@[simp, grind =] lemma modalDispMatrix_one_one (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalDispMatrix lam mu rho omega a n Zp Zs 1 1 =
      -(a : ℂ)⁻¹ * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
        deriv Zs (sWaveNumber mu rho omega * a) := rfl

/-- Regular (`J_n`) `2 × 2` modal boundary displacement matrix `D_n^{reg}`. -/
noncomputable def modalDispReg (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalDispMatrix lam mu rho omega a n
    (fun r ↦ (Real.besselJ n r : ℂ)) (fun r ↦ (Real.besselJ n r : ℂ))

/-- Definitional unfolding of `modalDispReg`. -/
lemma modalDispReg_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalDispReg lam mu rho omega a n = modalDispMatrix lam mu rho omega a n
      (fun r ↦ (Real.besselJ n r : ℂ)) (fun r ↦ (Real.besselJ n r : ℂ)) := rfl

/-- Outgoing (`H_n^{(1)}`) `2 × 2` modal boundary displacement matrix `D_n^{out}`. -/
noncomputable def modalDispOut (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalDispMatrix lam mu rho omega a n (Complex.hankelH1Int n) (Complex.hankelH1Int n)

/-- Definitional unfolding of `modalDispOut`. -/
lemma modalDispOut_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalDispOut lam mu rho omega a n =
      modalDispMatrix lam mu rho omega a n (Complex.hankelH1Int n) (Complex.hankelH1Int n) := rfl

/-- Incoming (`H_n^{(2)}`) `2 × 2` modal boundary displacement matrix `D_n^{in}`. -/
noncomputable def modalDispIn (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalDispMatrix lam mu rho omega a n (Complex.hankelH2Int n) (Complex.hankelH2Int n)

/-- Definitional unfolding of `modalDispIn`. -/
lemma modalDispIn_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalDispIn lam mu rho omega a n =
      modalDispMatrix lam mu rho omega a n (Complex.hankelH2Int n) (Complex.hankelH2Int n) := rfl

/-- `2 × 2` modal radial–tangential boundary traction matrix `T_n(Z^p_n, Z^s_n; a)` on `|x| = a`. -/
noncomputable def modalTractionMatrix (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then ((mu / a ^ 2 : ℝ) : ℂ) *
          (((2 * (n : ℝ) ^ 2 - (sWaveNumber mu rho omega * a) ^ 2 : ℝ) : ℂ) *
            Zp (pWaveNumber lam mu rho omega * a) -
            2 * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
              deriv Zp (pWaveNumber lam mu rho omega * a))
      else ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
          (((sWaveNumber mu rho omega * a : ℝ) : ℂ) * deriv Zs (sWaveNumber mu rho omega * a) -
            Zs (sWaveNumber mu rho omega * a)))
    else
      if j = 0 then ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
          (((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
            deriv Zp (pWaveNumber lam mu rho omega * a) - Zp (pWaveNumber lam mu rho omega * a)))
      else ((mu / a ^ 2 : ℝ) : ℂ) *
          ((((sWaveNumber mu rho omega * a) ^ 2 - 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) *
            Zs (sWaveNumber mu rho omega * a) +
            2 * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
              deriv Zs (sWaveNumber mu rho omega * a))

/-- Definitional unfolding of `modalTractionMatrix`. -/
lemma modalTractionMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) (Zp Zs : ℝ → ℂ) :
    modalTractionMatrix lam mu rho omega a n Zp Zs = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then ((mu / a ^ 2 : ℝ) : ℂ) *
            (((2 * (n : ℝ) ^ 2 - (sWaveNumber mu rho omega * a) ^ 2 : ℝ) : ℂ) *
              Zp (pWaveNumber lam mu rho omega * a) -
              2 * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
                deriv Zp (pWaveNumber lam mu rho omega * a))
        else ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
            (((sWaveNumber mu rho omega * a : ℝ) : ℂ) * deriv Zs (sWaveNumber mu rho omega * a) -
              Zs (sWaveNumber mu rho omega * a)))
      else
        if j = 0 then ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
            (((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
              deriv Zp (pWaveNumber lam mu rho omega * a) - Zp (pWaveNumber lam mu rho omega * a)))
        else ((mu / a ^ 2 : ℝ) : ℂ) *
            ((((sWaveNumber mu rho omega * a) ^ 2 - 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) *
              Zs (sWaveNumber mu rho omega * a) +
              2 * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
                deriv Zs (sWaveNumber mu rho omega * a)) := rfl

/-- `(0, 0)` (normal-traction–compressional) entry of `modalTractionMatrix`. -/
@[simp, grind =] lemma modalTractionMatrix_zero_zero (lam mu rho omega a : ℝ) (n : ℤ)
    (Zp Zs : ℝ → ℂ) : modalTractionMatrix lam mu rho omega a n Zp Zs 0 0 =
      ((mu / a ^ 2 : ℝ) : ℂ) * (((2 * (n : ℝ) ^ 2 - (sWaveNumber mu rho omega * a) ^ 2 : ℝ) : ℂ) *
        Zp (pWaveNumber lam mu rho omega * a) -
        2 * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
          deriv Zp (pWaveNumber lam mu rho omega * a)) := rfl

/-- `(0, 1)` (normal-traction–shear) entry of `modalTractionMatrix`. -/
@[simp, grind =] lemma modalTractionMatrix_zero_one (lam mu rho omega a : ℝ) (n : ℤ)
    (Zp Zs : ℝ → ℂ) : modalTractionMatrix lam mu rho omega a n Zp Zs 0 1 =
      ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
        (((sWaveNumber mu rho omega * a : ℝ) : ℂ) * deriv Zs (sWaveNumber mu rho omega * a) -
          Zs (sWaveNumber mu rho omega * a))) := rfl

/-- `(1, 0)` (shear-traction–compressional) entry of `modalTractionMatrix`. -/
@[simp, grind =] lemma modalTractionMatrix_one_zero (lam mu rho omega a : ℝ) (n : ℤ)
    (Zp Zs : ℝ → ℂ) : modalTractionMatrix lam mu rho omega a n Zp Zs 1 0 =
      ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ) *
        (((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
          deriv Zp (pWaveNumber lam mu rho omega * a) - Zp (pWaveNumber lam mu rho omega * a))) :=
  rfl

/-- `(1, 1)` (shear-traction–shear) entry of `modalTractionMatrix`. -/
@[simp, grind =] lemma modalTractionMatrix_one_one (lam mu rho omega a : ℝ) (n : ℤ)
    (Zp Zs : ℝ → ℂ) : modalTractionMatrix lam mu rho omega a n Zp Zs 1 1 =
      ((mu / a ^ 2 : ℝ) : ℂ) *
        ((((sWaveNumber mu rho omega * a) ^ 2 - 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) *
          Zs (sWaveNumber mu rho omega * a) +
          2 * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) * deriv Zs (sWaveNumber mu rho omega * a)) :=
  rfl

/-- Regular (`J_n`) `2 × 2` modal boundary traction matrix `T_n^{reg}`. -/
noncomputable def modalTractionReg (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalTractionMatrix lam mu rho omega a n
    (fun r ↦ (Real.besselJ n r : ℂ)) (fun r ↦ (Real.besselJ n r : ℂ))

/-- Definitional unfolding of `modalTractionReg`. -/
lemma modalTractionReg_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalTractionReg lam mu rho omega a n = modalTractionMatrix lam mu rho omega a n
      (fun r ↦ (Real.besselJ n r : ℂ)) (fun r ↦ (Real.besselJ n r : ℂ)) := rfl

/-- Outgoing (`H_n^{(1)}`) `2 × 2` modal boundary traction matrix `T_n^{out}`. -/
noncomputable def modalTractionOut (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalTractionMatrix lam mu rho omega a n (Complex.hankelH1Int n) (Complex.hankelH1Int n)

/-- Definitional unfolding of `modalTractionOut`. -/
lemma modalTractionOut_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalTractionOut lam mu rho omega a n =
      modalTractionMatrix lam mu rho omega a n (Complex.hankelH1Int n) (Complex.hankelH1Int n) :=
  rfl

/-- Incoming (`H_n^{(2)}`) `2 × 2` modal boundary traction matrix `T_n^{in}`. -/
noncomputable def modalTractionIn (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalTractionMatrix lam mu rho omega a n (Complex.hankelH2Int n) (Complex.hankelH2Int n)

/-- Definitional unfolding of `modalTractionIn`. -/
lemma modalTractionIn_def (lam mu rho omega a : ℝ) (n : ℤ) :
    modalTractionIn lam mu rho omega a n =
      modalTractionMatrix lam mu rho omega a n (Complex.hankelH2Int n) (Complex.hankelH2Int n) :=
  rfl

/-- Rigid `2 × 2` modal elastic scattering matrix `S_n^{rig} = -(D_n^{out})⁻¹ D_n^{in}`. -/
noncomputable def rigidModalSMatrix (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(modalDispOut lam mu rho omega a n)⁻¹ * modalDispIn lam mu rho omega a n

/-- Definitional unfolding of `rigidModalSMatrix`. -/
lemma rigidModalSMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) :
    rigidModalSMatrix lam mu rho omega a n =
      -(modalDispOut lam mu rho omega a n)⁻¹ * modalDispIn lam mu rho omega a n := rfl

/-- Rigid `2 × 2` modal transition matrix `M_n^{rig} = -(D_n^{out})⁻¹ D_n^{reg}`. -/
noncomputable def rigidModalTransitionMatrix (lam mu rho omega a : ℝ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(modalDispOut lam mu rho omega a n)⁻¹ * modalDispReg lam mu rho omega a n

/-- Definitional unfolding of `rigidModalTransitionMatrix`. -/
lemma rigidModalTransitionMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) :
    rigidModalTransitionMatrix lam mu rho omega a n =
      -(modalDispOut lam mu rho omega a n)⁻¹ * modalDispReg lam mu rho omega a n := rfl

/-- Cavity `2 × 2` modal elastic scattering matrix `S_n^{cav} = -(T_n^{out})⁻¹ T_n^{in}`. -/
noncomputable def cavityModalSMatrix (lam mu rho omega a : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(modalTractionOut lam mu rho omega a n)⁻¹ * modalTractionIn lam mu rho omega a n

/-- Definitional unfolding of `cavityModalSMatrix`. -/
lemma cavityModalSMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) :
    cavityModalSMatrix lam mu rho omega a n =
      -(modalTractionOut lam mu rho omega a n)⁻¹ * modalTractionIn lam mu rho omega a n := rfl

/-- Cavity `2 × 2` modal transition matrix `M_n^{cav} = -(T_n^{out})⁻¹ T_n^{reg}`. -/
noncomputable def cavityModalTransitionMatrix (lam mu rho omega a : ℝ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(modalTractionOut lam mu rho omega a n)⁻¹ * modalTractionReg lam mu rho omega a n

/-- Definitional unfolding of `cavityModalTransitionMatrix`. -/
lemma cavityModalTransitionMatrix_def (lam mu rho omega a : ℝ) (n : ℤ) :
    cavityModalTransitionMatrix lam mu rho omega a n =
      -(modalTractionOut lam mu rho omega a n)⁻¹ * modalTractionReg lam mu rho omega a n := rfl

end CircularModalDefs

/-! ### Exact Polar Multipole Displacement and Traction Evaluation on `|x| = a` -/

section PolarMultipoleEvaluation

private lemma deriv_comp_const_mul {Z : ℝ → ℂ} (k r : ℝ) (hZ : DifferentiableAt ℝ Z (k * r)) :
    deriv (fun s : ℝ ↦ Z (k * s)) r = (k : ℂ) * deriv Z (k * r) :=
  ((((hZ.hasDerivAt).scomp r ((hasDerivAt_id' r).const_mul k)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv).trans (by simp [Complex.real_smul])

private lemma deriv_deriv_comp_const_mul {Z : ℝ → ℂ} (k r : ℝ) (hZ : ContDiffAt ℝ 2 Z (k * r)) :
    deriv (deriv (fun s : ℝ ↦ Z (k * s))) r = (k : ℂ) ^ 2 * deriv (deriv Z) (k * r) := by
  have hev : deriv (fun s : ℝ ↦ Z (k * s)) =ᶠ[𝓝 r] fun s ↦ (k : ℂ) * deriv Z (k * s) := by
    filter_upwards [((continuous_const.mul continuous_id).continuousAt (x := r)).eventually
      (hZ.eventually (by simp))] with s hs using
      deriv_comp_const_mul k s (hs.differentiableAt (by norm_num))
  have hd2 := ((hZ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  exact (((hd2.scomp r ((hasDerivAt_id' r).const_mul k)).const_mul (k : ℂ)).congr_of_eventuallyEq
    hev).deriv.trans (by simp [Complex.real_smul, sq, mul_assoc])

private lemma planarPartial_cylindricalMultipole {Z : ℝ → ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : DifferentiableAt ℝ Z ‖x‖) (j : Fin 2) :
    planarPartial j (cylindricalMultipole Z n) x =
      (deriv Z ‖x‖ / (‖x‖ : ℂ) * (x j : ℂ) + Complex.I * (n : ℂ) * Z ‖x‖ / (‖x‖ ^ 2 : ℂ) *
        (if j = 0 then -(x 1 : ℂ) else (x 0 : ℂ))) * (polarPhasor x) ^ n := by
  rw [planarPartial_def, fderiv_cylindricalMultipole_apply n hx hZ (planarBasis j),
    cylindricalMultipole_apply]
  fin_cases j <;> simp <;> ring

private lemma second_planarPartial_cylindricalMultipole {Z : ℝ → ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : ContDiffAt ℝ 2 Z ‖x‖) (i j : Fin 2) :
    planarPartial i (planarPartial j (cylindricalMultipole Z n)) x =
      (((deriv (deriv Z) ‖x‖ / (‖x‖ ^ 2 : ℂ) - deriv Z ‖x‖ / (‖x‖ ^ 3 : ℂ)) *
          (x i : ℂ) * (x j : ℂ) + deriv Z ‖x‖ / (‖x‖ : ℂ) * (if i = j then 1 else 0) +
        Complex.I * (n : ℂ) * deriv Z ‖x‖ / (‖x‖ ^ 3 : ℂ) *
          ((x i : ℂ) * (if j = 0 then -(x 1 : ℂ) else (x 0 : ℂ)) +
            (x j : ℂ) * (if i = 0 then -(x 1 : ℂ) else (x 0 : ℂ))) -
        2 * Complex.I * (n : ℂ) * Z ‖x‖ / (‖x‖ ^ 4 : ℂ) *
          (x i : ℂ) * (if j = 0 then -(x 1 : ℂ) else (x 0 : ℂ)) +
        Complex.I * (n : ℂ) * Z ‖x‖ / (‖x‖ ^ 2 : ℂ) *
          (if j = 0 then (if i = 1 then -1 else 0) else (if i = 0 then 1 else 0)) -
        (n : ℂ) ^ 2 * Z ‖x‖ / (‖x‖ ^ 4 : ℂ) *
          (if i = 0 then -(x 1 : ℂ) else (x 0 : ℂ)) *
          (if j = 0 then -(x 1 : ℂ) else (x 0 : ℂ)))) * (polarPhasor x) ^ n := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let G1 : ℝ → ℂ := fun r ↦ deriv Z r * ((r⁻¹ : ℝ) : ℂ)
  let G2 : ℝ → ℂ := fun r ↦ Complex.I * (n : ℂ) * Z r * (((r ^ 2)⁻¹ : ℝ) : ℂ)
  have hdZ1 := (hZ.differentiableAt (by norm_num)).hasDerivAt
  have hdZ2 := ((hZ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hr1 : HasDerivAt (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) (((-(‖x‖ ^ 2)⁻¹ : ℝ) : ℂ)) ‖x‖ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x‖ (hasDerivAt_inv hpos.ne')).congr_deriv rfl
  have hr2 : HasDerivAt (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ))
      (((-(2 * ‖x‖) / (‖x‖ ^ 2) ^ 2 : ℝ) : ℂ)) ‖x‖ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x‖
      (((by simpa using hasDerivAt_pow 2 ‖x‖ : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖x‖) ‖x‖).inv
        (pow_ne_zero 2 hpos.ne')).congr_deriv rfl)).congr_deriv rfl
  have hG1 : HasDerivAt G1 (deriv (deriv Z) ‖x‖ / (‖x‖ : ℂ) - deriv Z ‖x‖ / (‖x‖ : ℂ) ^ 2) ‖x‖ :=
    (hdZ2.mul hr1).congr_deriv (by push_cast; field_simp [hnorm_c]; ring)
  have hG2 : HasDerivAt G2 (Complex.I * (n : ℂ) * deriv Z ‖x‖ / (‖x‖ : ℂ) ^ 2 -
      2 * Complex.I * (n : ℂ) * Z ‖x‖ / (‖x‖ : ℂ) ^ 3) ‖x‖ :=
    ((hdZ1.const_mul (Complex.I * (n : ℂ))).mul hr2).congr_deriv
      (by push_cast; field_simp [hnorm_c]; ring)
  let v := planarBasis j
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((v 0) • EuclideanSpace.proj (0 : Fin 2) +
      (v 1) • EuclideanSpace.proj (1 : Fin 2))
  let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (-(v 0) • EuclideanSpace.proj (1 : Fin 2) +
      (v 1) • EuclideanSpace.proj (0 : Fin 2))
  have hev_pj : planarPartial j (cylindricalMultipole Z n) =ᶠ[𝓝 x]
      (fun y ↦ cylindricalMultipole G1 n y * L1 y + cylindricalMultipole G2 n y * L2 y) := by
    filter_upwards [eventually_ne_nhds hx,
      (continuous_norm.continuousAt (x := x)).eventually (hZ.eventually (by simp))] with y hy hZy
    rw [planarPartial_def, fderiv_cylindricalMultipole_apply n hy (hZy.differentiableAt
      (by norm_num)) v]
    simp only [cylindricalMultipole_apply, G1, G2, L1, L2, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring
  rw [(((hasFDerivAt_cylindricalMultipole n hx hG1).mul L1.hasFDerivAt).add
    ((hasFDerivAt_cylindricalMultipole n hx hG2).mul L2.hasFDerivAt) |>.congr_of_eventuallyEq
      hev_pj).planarPartial i]
  have hin_x : ⟪x, planarBasis i⟫_ℝ = x i := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp
  have hin_p : ⟪EuclideanSpace.single 1 (x 0) - EuclideanSpace.single 0 (x 1), planarBasis i⟫_ℝ =
      if i = 0 then -(x 1) else x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp
  simp only [cylindricalMultipole_apply, G1, G2, L1, L2, v, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, hin_x, hin_p, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [planarBasis_apply, ↓reduceIte, Fin.isValue] <;>
    push_cast <;> field_simp [hnorm_c]
  · linear_combination (polarPhasor x ^ n * (n : ℂ) ^ 2 * Z ‖x‖ * (x 1 : ℂ) ^ 2) * Complex.I_sq
  · linear_combination -(polarPhasor x ^ n * (n : ℂ) ^ 2 * Z ‖x‖ * (x 0 : ℂ) * (x 1 : ℂ)) *
      Complex.I_sq
  · linear_combination -(polarPhasor x ^ n * (n : ℂ) ^ 2 * Z ‖x‖ * (x 0 : ℂ) * (x 1 : ℂ)) *
      Complex.I_sq
  · linear_combination (polarPhasor x ^ n * (n : ℂ) ^ 2 * Z ‖x‖ * (x 0 : ℂ) ^ 2) * Complex.I_sq

private lemma norm_smul_polarRadialVec {a : ℝ} (ha : 0 < a) (theta : ℝ) :
    ‖a • polarRadialVec theta‖ = a := by
  rw [norm_smul, norm_polarRadialVec, Real.norm_of_nonneg ha.le, mul_one]

private lemma smul_polarRadialVec_ne_zero {a : ℝ} (ha : 0 < a) (theta : ℝ) :
    a • polarRadialVec theta ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_smul_polarRadialVec ha theta).symm ▸ ha.ne')

private lemma sin_sq_eq_one_sub_cos_sq (theta : ℝ) :
    (Real.sin theta : ℂ) ^ 2 = 1 - (Real.cos theta : ℂ) ^ 2 := by
  have ht : (Real.cos theta : ℂ) ^ 2 + (Real.sin theta : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq theta
  linear_combination ht

private lemma bessel_second_deriv_eq {Z : ℝ → ℂ} {k a : ℝ} {n : ℤ}
    (hode : ((k * a : ℝ) : ℂ) ^ 2 * deriv (deriv Z) (k * a) +
      ((k * a : ℝ) : ℂ) * deriv Z (k * a) + (((k * a : ℝ) : ℂ) ^ 2 - (n : ℂ) ^ 2) * Z (k * a) = 0) :
    (k : ℂ) ^ 2 * (a : ℂ) ^ 2 * deriv (deriv Z) (k * a) =
      -(k : ℂ) * (a : ℂ) * deriv Z (k * a) -
        ((k : ℂ) ^ 2 * (a : ℂ) ^ 2 - (n : ℂ) ^ 2) * Z (k * a) := by
  rw [Complex.ofReal_mul] at hode; linear_combination hode

private lemma helmholtzClebsch_multipole_coord_eval
    {a : ℝ} (ha : 0 < a) (n : ℤ) (kp ks : ℝ) {Zp Zs : ℝ → ℂ}
    (hZp : DifferentiableAt ℝ Zp (kp * a)) (hZs : DifferentiableAt ℝ Zs (ks * a))
    (An Bn : ℂ) (theta : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarBilinDot (realToComplexVec v)
      (helmholtzClebschField
        (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n y)
        (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n y)
        (a • polarRadialVec theta)) =
      ((v 0 : ℂ) * (An * ((kp : ℂ) * deriv Zp (kp * a) * (Real.cos theta : ℂ) -
          Complex.I * (n : ℂ) * Zp (kp * a) * (a : ℂ)⁻¹ * (Real.sin theta : ℂ)) +
        Bn * ((ks : ℂ) * deriv Zs (ks * a) * (Real.sin theta : ℂ) +
          Complex.I * (n : ℂ) * Zs (ks * a) * (a : ℂ)⁻¹ * (Real.cos theta : ℂ))) +
      (v 1 : ℂ) * (An * ((kp : ℂ) * deriv Zp (kp * a) * (Real.sin theta : ℂ) +
          Complex.I * (n : ℂ) * Zp (kp * a) * (a : ℂ)⁻¹ * (Real.cos theta : ℂ)) -
        Bn * ((ks : ℂ) * deriv Zs (ks * a) * (Real.cos theta : ℂ) -
          Complex.I * (n : ℂ) * Zs (ks * a) * (a : ℂ)⁻¹ * (Real.sin theta : ℂ)))) *
        Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) := by
  have hx_ne := smul_polarRadialVec_ne_zero ha theta
  have hx_norm := norm_smul_polarRadialVec ha theta
  have hFp : DifferentiableAt ℝ (fun r ↦ Zp (kp * r)) ‖a • polarRadialVec theta‖ := by
    rw [hx_norm]; exact hZp.comp a (differentiableAt_id.const_mul _)
  have hFs : DifferentiableAt ℝ (fun r ↦ Zs (ks * r)) ‖a • polarRadialVec theta‖ := by
    rw [hx_norm]; exact hZs.comp a (differentiableAt_id.const_mul _)
  rw [planarBilinDot_def]
  simp only [realToComplexVec_apply, helmholtzClebschField_zero_apply,
    helmholtzClebschField_one_apply, planarPartial_const_mul,
    planarPartial_cylindricalMultipole n hx_ne hFp, planarPartial_cylindricalMultipole n hx_ne hFs,
    hx_norm, deriv_comp_const_mul kp a hZp, deriv_comp_const_mul ks a hZs,
    polarPhasor_smul_polarRadialVec_zpow ha n theta, PiLp.smul_apply, polarRadialVec_zero_apply,
    polarRadialVec_one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring

/-- Exact polar radial displacement evaluation on the circle `x = a • polarRadialVec θ`:
`r̂(θ) • u(x) = e^{i n θ} (D_n(0, 0) A_n + D_n(0, 1) B_n)`. -/
theorem planarBilinDot_polarRadialVec_helmholtzClebsch_multipole
    {lam mu rho omega a : ℝ} (ha : 0 < a) (n : ℤ) {Zp Zs : ℝ → ℂ}
    (hZp : DifferentiableAt ℝ Zp (pWaveNumber lam mu rho omega * a))
    (hZs : DifferentiableAt ℝ Zs (sWaveNumber mu rho omega * a)) (An Bn : ℂ) (theta : ℝ) :
    planarBilinDot (realToComplexVec (polarRadialVec theta))
      (helmholtzClebschField
        (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (pWaveNumber lam mu rho omega * r)) n y)
        (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (sWaveNumber mu rho omega * r)) n y)
        (a • polarRadialVec theta)) =
      Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) *
        (modalDispMatrix lam mu rho omega a n Zp Zs 0 0 * An +
          modalDispMatrix lam mu rho omega a n Zp Zs 0 1 * Bn) := by
  rw [helmholtzClebsch_multipole_coord_eval ha n _ _ hZp hZs An Bn theta]
  simp only [polarRadialVec_zero_apply, polarRadialVec_one_apply, modalDispMatrix_zero_zero,
    modalDispMatrix_zero_one, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf; rw [sin_sq_eq_one_sub_cos_sq]; ring

/-- Exact polar tangential displacement evaluation on the circle `x = a • polarRadialVec θ`:
`θ̂(θ) • u(x) = e^{i n θ} (D_n(1, 0) A_n + D_n(1, 1) B_n)`. -/
theorem planarBilinDot_polarTangentialVec_helmholtzClebsch_multipole
    {lam mu rho omega a : ℝ} (ha : 0 < a) (n : ℤ) {Zp Zs : ℝ → ℂ}
    (hZp : DifferentiableAt ℝ Zp (pWaveNumber lam mu rho omega * a))
    (hZs : DifferentiableAt ℝ Zs (sWaveNumber mu rho omega * a)) (An Bn : ℂ) (theta : ℝ) :
    planarBilinDot (realToComplexVec (polarTangentialVec theta))
      (helmholtzClebschField
        (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (pWaveNumber lam mu rho omega * r)) n y)
        (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (sWaveNumber mu rho omega * r)) n y)
        (a • polarRadialVec theta)) =
      Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) *
        (modalDispMatrix lam mu rho omega a n Zp Zs 1 0 * An +
          modalDispMatrix lam mu rho omega a n Zp Zs 1 1 * Bn) := by
  rw [helmholtzClebsch_multipole_coord_eval ha n _ _ hZp hZs An Bn theta]
  simp only [polarTangentialVec_zero_apply, polarTangentialVec_one_apply, modalDispMatrix_one_zero,
    modalDispMatrix_one_one, Complex.ofReal_mul, Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf; rw [sin_sq_eq_one_sub_cos_sq]; ring

private lemma conormalTraction_multipole_coord_eval
    (lam mu : ℝ) {a : ℝ} (ha : 0 < a) (n : ℤ) (kp ks : ℝ) {Zp Zs : ℝ → ℂ}
    (hZp : ContDiffAt ℝ 2 Zp (kp * a)) (hZs : ContDiffAt ℝ 2 Zs (ks * a))
    (An Bn : ℂ) (theta : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarBilinDot (realToComplexVec v)
      (conormalTraction lam mu
        (helmholtzClebschField
          (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n y)
          (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n y))
        (polarRadialVec theta) (a • polarRadialVec theta)) =
      (a : ℂ)⁻¹ ^ 2 * Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) *
        (((v 0 : ℂ) * (Real.cos theta : ℂ) + (v 1 : ℂ) * (Real.sin theta : ℂ)) *
          (An * (((lam : ℂ) + 2 * (mu : ℂ)) * (kp : ℂ) ^ 2 * (a : ℂ) ^ 2 *
              deriv (deriv Zp) (kp * a) +
              (lam : ℂ) * ((kp : ℂ) * (a : ℂ) * deriv Zp (kp * a) - (n : ℂ) ^ 2 * Zp (kp * a))) +
            Bn * ((mu : ℂ) * (2 * Complex.I * (n : ℂ) *
              ((ks : ℂ) * (a : ℂ) * deriv Zs (ks * a) - Zs (ks * a))))) +
        (-(v 0 : ℂ) * (Real.sin theta : ℂ) + (v 1 : ℂ) * (Real.cos theta : ℂ)) *
          (An * ((mu : ℂ) * (2 * Complex.I * (n : ℂ) *
              ((kp : ℂ) * (a : ℂ) * deriv Zp (kp * a) - Zp (kp * a)))) +
            Bn * ((mu : ℂ) * (-(ks : ℂ) ^ 2 * (a : ℂ) ^ 2 * deriv (deriv Zs) (ks * a) +
              (ks : ℂ) * (a : ℂ) * deriv Zs (ks * a) - (n : ℂ) ^ 2 * Zs (ks * a))))) := by
  have hx_ne := smul_polarRadialVec_ne_zero ha theta
  have hx_norm := norm_smul_polarRadialVec ha theta
  have hFp : ContDiffAt ℝ 2 (fun r ↦ Zp (kp * r)) ‖a • polarRadialVec theta‖ := by
    rw [hx_norm]; exact hZp.comp a (contDiffAt_const.mul contDiffAt_id)
  have hFs : ContDiffAt ℝ 2 (fun r ↦ Zs (ks * r)) ‖a • polarRadialVec theta‖ := by
    rw [hx_norm]; exact hZs.comp a (contDiffAt_const.mul contDiffAt_id)
  have hcp := contDiffAt_cylindricalMultipole n hx_ne hFp
  have hcs := contDiffAt_cylindricalMultipole n hx_ne hFs
  have hp0 : ∀ j : Fin 2, planarPartial j (fun y ↦ helmholtzClebschField
      (fun z ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n z)
      (fun z ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n z) y 0)
      (a • polarRadialVec theta) =
      An * planarPartial j (planarPartial 0 (cylindricalMultipole (fun r ↦ Zp (kp * r)) n))
        (a • polarRadialVec theta) +
      Bn * planarPartial j (planarPartial 1 (cylindricalMultipole (fun r ↦ Zs (ks * r)) n))
        (a • polarRadialVec theta) := fun j ↦ by
    rw [show (fun y ↦ helmholtzClebschField
        (fun z ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n z)
        (fun z ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n z) y 0) =
        fun y ↦ An * planarPartial 0 (cylindricalMultipole (fun r ↦ Zp (kp * r)) n) y +
          Bn * planarPartial 1 (cylindricalMultipole (fun r ↦ Zs (ks * r)) n) y by
        ext y; simp only [helmholtzClebschField_zero_apply, planarPartial_const_mul],
      planarPartial_add j ((hcp.differentiableAt_planarPartial 0).const_mul An)
        ((hcs.differentiableAt_planarPartial 1).const_mul Bn),
      planarPartial_const_mul, planarPartial_const_mul]
  have hp1 : ∀ j : Fin 2, planarPartial j (fun y ↦ helmholtzClebschField
      (fun z ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n z)
      (fun z ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n z) y 1)
      (a • polarRadialVec theta) =
      An * planarPartial j (planarPartial 1 (cylindricalMultipole (fun r ↦ Zp (kp * r)) n))
        (a • polarRadialVec theta) -
      Bn * planarPartial j (planarPartial 0 (cylindricalMultipole (fun r ↦ Zs (ks * r)) n))
        (a • polarRadialVec theta) := fun j ↦ by
    rw [show (fun y ↦ helmholtzClebschField
        (fun z ↦ An * cylindricalMultipole (fun r ↦ Zp (kp * r)) n z)
        (fun z ↦ Bn * cylindricalMultipole (fun r ↦ Zs (ks * r)) n z) y 1) =
        fun y ↦ An * planarPartial 1 (cylindricalMultipole (fun r ↦ Zp (kp * r)) n) y -
          Bn * planarPartial 0 (cylindricalMultipole (fun r ↦ Zs (ks * r)) n) y by
        ext y; simp only [helmholtzClebschField_one_apply, planarPartial_const_mul],
      planarPartial_sub j ((hcp.differentiableAt_planarPartial 1).const_mul An)
        ((hcs.differentiableAt_planarPartial 0).const_mul Bn),
      planarPartial_const_mul, planarPartial_const_mul]
  rw [planarBilinDot_def, conormalTraction_apply_eq_div_add_strain,
    conormalTraction_apply_eq_div_add_strain, planarDiv_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [realToComplexVec_apply, hp0, hp1,
    second_planarPartial_cylindricalMultipole n hx_ne hFp,
    second_planarPartial_cylindricalMultipole n hx_ne hFs, hx_norm,
    deriv_comp_const_mul _ a (hZp.differentiableAt (by norm_num)),
    deriv_comp_const_mul _ a (hZs.differentiableAt (by norm_num)),
    deriv_deriv_comp_const_mul _ a hZp, deriv_deriv_comp_const_mul _ a hZs,
    polarPhasor_smul_polarRadialVec_zpow ha n theta, PiLp.smul_apply, polarRadialVec_zero_apply,
    polarRadialVec_one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    Complex.ofReal_mul]
  have hsin3 : (Real.sin theta : ℂ) ^ 3 =
      (Real.sin theta : ℂ) * (1 - (Real.cos theta : ℂ) ^ 2) := by
    calc (Real.sin theta : ℂ) ^ 3 = (Real.sin theta : ℂ) * (Real.sin theta : ℂ) ^ 2 := by ring
      _ = (Real.sin theta : ℂ) * (1 - (Real.cos theta : ℂ) ^ 2) := by rw [sin_sq_eq_one_sub_cos_sq]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf
  rw [hsin3, sin_sq_eq_one_sub_cos_sq]; ring

/-- Exact polar radial boundary traction evaluation on `x = a • polarRadialVec θ`:
`r̂(θ) • T_{λ,μ}(u, r̂(θ))(x) = e^{i n θ} (T_n(0, 0) A_n + T_n(0, 1) B_n)`. -/
theorem planarBilinDot_polarRadialVec_conormalTraction_multipole
    {lam mu rho : ℝ} (omega : ℝ) {a : ℝ} (hrho : 0 ≤ rho)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) {Zp Zs : ℝ → ℂ}
    (hZp : ContDiffAt ℝ 2 Zp (pWaveNumber lam mu rho omega * a))
    (hZs : ContDiffAt ℝ 2 Zs (sWaveNumber mu rho omega * a))
    (hode_p : ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) ^ 2 *
        deriv (deriv Zp) (pWaveNumber lam mu rho omega * a) +
      ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) *
        deriv Zp (pWaveNumber lam mu rho omega * a) +
      (((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) ^ 2 - (n : ℂ) ^ 2) *
        Zp (pWaveNumber lam mu rho omega * a) = 0)
    (An Bn : ℂ) (theta : ℝ) :
    planarBilinDot (realToComplexVec (polarRadialVec theta))
      (conormalTraction lam mu
        (helmholtzClebschField
          (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (pWaveNumber lam mu rho omega * r)) n y)
          (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (sWaveNumber mu rho omega * r)) n y))
        (polarRadialVec theta) (a • polarRadialVec theta)) =
      Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) *
        (modalTractionMatrix lam mu rho omega a n Zp Zs 0 0 * An +
          modalTractionMatrix lam mu rho omega a n Zp Zs 0 1 * Bn) := by
  have hdisp : ((lam : ℂ) + 2 * (mu : ℂ)) * (pWaveNumber lam mu rho omega : ℂ) ^ 2 =
      (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 := by
    exact_mod_cast (mul_pWaveNumber_sq hrho hell.2 omega).trans
      (mul_sWaveNumber_sq hrho hell.1 omega).symm
  have hp_dd := bessel_second_deriv_eq hode_p
  rw [conormalTraction_multipole_coord_eval lam mu ha n _ _ hZp hZs An Bn theta]
  simp only [polarRadialVec_zero_apply, polarRadialVec_one_apply, modalTractionMatrix_zero_zero,
    modalTractionMatrix_zero_one, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf; rw [sin_sq_eq_one_sub_cos_sq]
  linear_combination An * ((lam : ℂ) + 2 * (mu : ℂ)) * hp_dd -
    An * (a : ℂ) ^ 2 * Zp (pWaveNumber lam mu rho omega * a) * hdisp

/-- Exact polar tangential boundary traction evaluation on `x = a • polarRadialVec θ`:
`θ̂(θ) • T_{λ,μ}(u, r̂(θ))(x) = e^{i n θ} (T_n(1, 0) A_n + T_n(1, 1) B_n)`. -/
theorem planarBilinDot_polarTangentialVec_conormalTraction_multipole
    {lam mu rho omega a : ℝ} (ha : 0 < a) (n : ℤ) {Zp Zs : ℝ → ℂ}
    (hZp : ContDiffAt ℝ 2 Zp (pWaveNumber lam mu rho omega * a))
    (hZs : ContDiffAt ℝ 2 Zs (sWaveNumber mu rho omega * a))
    (hode_s : ((sWaveNumber mu rho omega * a : ℝ) : ℂ) ^ 2 *
        deriv (deriv Zs) (sWaveNumber mu rho omega * a) +
      ((sWaveNumber mu rho omega * a : ℝ) : ℂ) *
        deriv Zs (sWaveNumber mu rho omega * a) +
      (((sWaveNumber mu rho omega * a : ℝ) : ℂ) ^ 2 - (n : ℂ) ^ 2) *
        Zs (sWaveNumber mu rho omega * a) = 0)
    (An Bn : ℂ) (theta : ℝ) :
    planarBilinDot (realToComplexVec (polarTangentialVec theta))
      (conormalTraction lam mu
        (helmholtzClebschField
          (fun y ↦ An * cylindricalMultipole (fun r ↦ Zp (pWaveNumber lam mu rho omega * r)) n y)
          (fun y ↦ Bn * cylindricalMultipole (fun r ↦ Zs (sWaveNumber mu rho omega * r)) n y))
        (polarRadialVec theta) (a • polarRadialVec theta)) =
      Complex.exp (Complex.I * (n : ℂ) * (theta : ℂ)) *
        (modalTractionMatrix lam mu rho omega a n Zp Zs 1 0 * An +
          modalTractionMatrix lam mu rho omega a n Zp Zs 1 1 * Bn) := by
  have hs_dd := bessel_second_deriv_eq hode_s
  rw [conormalTraction_multipole_coord_eval lam mu ha n _ _ hZp hZs An Bn theta]
  simp only [polarTangentialVec_zero_apply, polarTangentialVec_one_apply,
    modalTractionMatrix_one_zero, modalTractionMatrix_one_one, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']; ring_nf
  rw [show a * sWaveNumber mu rho omega = sWaveNumber mu rho omega * a by ring,
    sin_sq_eq_one_sub_cos_sq]
  linear_combination -(Bn * (mu : ℂ) * hs_dd)

end PolarMultipoleEvaluation

end Elasticity
