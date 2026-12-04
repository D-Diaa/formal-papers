module

public import PaperLib.Analysis.Matrix.BlochMessiah
public import PaperLib.InformationTheory.QuantumChannel.GaussianState
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Symplectic Phase Space, Passive Unitary Isomorphism, and Pure Gaussian States

This module develops general continuous-variable phase-space algebra on arbitrary finite mode sets
`μ` (`μ × Fin 2`), bridging interleaved mode coordinates with block $xp$-ordered coordinates
(`Fin n ⊕ Fin n`), characterizing symplectic and passive (orthosymplectic) transformations,
establishing the group correspondence $\mathrm{Sp}(\mu, \mathbb{R}) \cap \mathrm{O}(\mu, \mathbb{R})
\cong \mathrm{U}(\mu)$, proving characteristic-function injectivity and pure-state characterizations
for `QuantumInformation.GaussianState`, and establishing noncommutative polynomial trace
conservation laws under symmetry-commuting symplectic congruences.

## Main declarations

* `QuantumInformation.gaussianCharFun_inj`, `QuantumInformation.GaussianState.ext_charFun`:
  uniqueness of symmetric covariance matrices and mean displacement vectors from their phase-space
  characteristic function.
* `QuantumInformation.phaseOrderEquiv`, `QuantumInformation.sympForm_submatrix_phaseOrderEquiv`,
  `QuantumInformation.modeDiag`, `QuantumInformation.modeSqueezingDiag`: coordinate equivalence
  `Fin n × Fin 2 ≃ Fin n ⊕ Fin n` connecting `sympForm (Fin n)` with `Matrix.symplecticJ n`,
  `Matrix.williamsonDiag`, and `Matrix.squeezingDiag`.
* `QuantumInformation.IsSymplecticMat`, `QuantumInformation.IsPassiveSymplecticMat`,
  `QuantumInformation.passiveOfUnitary`, `QuantumInformation.unitaryOfPassive`: symplectic and
  passive (orthosymplectic) matrices on `μ × Fin 2`, two-out-of-three characterizations, and the
  multiplicative correspondence between $\mathrm{U}(\mu)$ and passive symplectic matrices.
* `QuantumInformation.exists_modeWilliamsonDiag`,
  `QuantumInformation.GaussianState.exists_modeWilliamsonDiag_ge_one`,
  `QuantumInformation.exists_modeBlochMessiah`: mode-indexed Williamson normal form (with physical
  symplectic eigenvalue bound $\nu_i \ge 1$) and Bloch–Messiah Euler decomposition.
* `QuantumInformation.GaussianState.symplecticMap`, `QuantumInformation.GaussianState.IsPure`,
  `QuantumInformation.GaussianState.isPure_iff_isSymplecticMat`: affine symplectic action on
  Gaussian states and equivalence between purity $-\Gamma\Omega\Gamma\Omega = I$ and symplecticity
  of $\Gamma$.
* `QuantumInformation.phaseShiftBlock`, `QuantumInformation.u1PhaseRep`,
  `QuantumInformation.oneModeSqueezer`,
  `QuantumInformation.no_posDef_invariant_of_oneModeSqueezer`: single-mode phase rotations,
  multi-mode $\mathrm{U}(1)$ charge rotations, single-mode squeezers, and non-existence of
  squeezer-invariant positive-definite covariance matrices for $r \ne 0$.
* `QuantumInformation.trace_freeAlgebra_symplectic_congr`,
  `QuantumInformation.trace_pow_mul_symplectic_congr`,
  `QuantumInformation.trace_pow_mul_sympForm_mul_symplectic_congr`: noncommutative polynomial and
  power-trace conservation laws under symmetry-commuting symplectic congruences.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

/-! ### 1. Characteristic-Function Injectivity on Phase Space -/

section CharFunInjectivity

/-- If two symmetric matrices `Γ₁, Γ₂` and displacement vectors `d₁, d₂` define the same Gaussian
characteristic function everywhere on phase space, then `Γ₁ = Γ₂` and `d₁ = d₂`. -/
theorem gaussianCharFun_inj {μ : Type*} [Fintype μ]
    {Γ₁ Γ₂ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} {d₁ d₂ : μ × Fin 2 → ℝ}
    (hΓ₁ : Γ₁.IsSymm) (hΓ₂ : Γ₂.IsSymm)
    (h : ∀ z : μ × Fin 2 → ℝ, gaussianCharFun Γ₁ d₁ z = gaussianCharFun Γ₂ d₂ z) :
    Γ₁ = Γ₂ ∧ d₁ = d₂ := by
  classical
  have hnorm : ∀ z : μ × Fin 2 → ℝ,
      ‖gaussianCharFun Γ₁ d₁ z‖ = Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ Γ₁ *ᵥ z)) ∧
      ‖gaussianCharFun Γ₂ d₂ z‖ = Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ Γ₂ *ᵥ z)) := by
    intro z
    constructor <;>
    · rw [gaussianCharFun_def, Complex.norm_exp]
      simp [Complex.add_re, Complex.mul_re]
  have hquad : ∀ z : μ × Fin 2 → ℝ, z ⬝ᵥ Γ₁ *ᵥ z = z ⬝ᵥ Γ₂ *ᵥ z := by
    intro z
    have hexp : Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ Γ₁ *ᵥ z)) =
        Real.exp (-(1 / 4 : ℝ) * (z ⬝ᵥ Γ₂ *ᵥ z)) := by
      rw [← (hnorm z).1, ← (hnorm z).2, h z]
    have hlin := Real.exp_injective hexp
    linarith
  have hbilin : ∀ p q : μ × Fin 2, Γ₁ p q = Γ₂ p q := by
    intro p q
    let ep : μ × Fin 2 → ℝ := Pi.single p 1
    let eqv : μ × Fin 2 → ℝ := Pi.single q 1
    have hp := hquad ep
    have hq := hquad eqv
    have hpq := hquad (ep + eqv)
    have hexp_sum : ∀ Γ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ, Γ.IsSymm →
        (ep + eqv) ⬝ᵥ Γ *ᵥ (ep + eqv) = ep ⬝ᵥ Γ *ᵥ ep + eqv ⬝ᵥ Γ *ᵥ eqv + 2 * Γ p q := by
      intro Γ hS
      have hpeq : ep ⬝ᵥ Γ *ᵥ eqv = Γ p q := by simp [ep, eqv]
      have hqep : eqv ⬝ᵥ Γ *ᵥ ep = Γ p q := by
        have h1 : eqv ⬝ᵥ Γ *ᵥ ep = Γ q p := by simp [ep, eqv]
        rw [h1, hS.apply q p]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hpeq, hqep]
      ring
    rw [hexp_sum Γ₁ hΓ₁, hexp_sum Γ₂ hΓ₂, hp, hq] at hpq
    linarith
  have hΓ_eq : Γ₁ = Γ₂ := Matrix.ext hbilin
  refine ⟨hΓ_eq, funext fun p ↦ ?_⟩
  subst hΓ_eq
  by_contra hne
  set δ : ℝ := d₁ p - d₂ p
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  set t : ℝ := 1 / (|δ| + 1)
  have ht_pos : 0 < t := by positivity
  let z : μ × Fin 2 → ℝ := t • Pi.single p 1
  have hz := h z
  rw [gaussianCharFun_def, gaussianCharFun_def, Complex.exp_add, Complex.exp_add] at hz
  have hexp_ne : Complex.exp (((-(1 / 4 : ℝ) * (z ⬝ᵥ Γ₁ *ᵥ z) : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hphase : Complex.exp (((d₁ ⬝ᵥ z : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((d₂ ⬝ᵥ z : ℝ) : ℂ) * Complex.I) :=
    mul_left_cancel₀ hexp_ne hz
  have hdiff : Complex.exp ((((d₁ ⬝ᵥ z - d₂ ⬝ᵥ z : ℝ) : ℂ)) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hphase,
      div_self (Complex.exp_ne_zero _)]
  have hdz : d₁ ⬝ᵥ z - d₂ ⬝ᵥ z = t * δ := by
    simp only [z, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, δ]
    ring
  rw [hdz] at hdiff
  have him : Real.sin (t * δ) = 0 := by
    have hdiff' := hdiff
    rw [Complex.exp_ofReal_mul_I] at hdiff'
    have h1 := congrArg Complex.im hdiff'
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.one_im, mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1
  have habs_lt_one : |t * δ| < 1 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have hden : 0 < |δ| + 1 := by positivity
    rw [one_div_mul_eq_div, div_lt_one hden]
    linarith
  have habs_pos : 0 < |t * δ| := abs_pos.mpr (mul_ne_zero (ne_of_gt ht_pos) hδ)
  have hsin_abs : Real.sin |t * δ| = 0 := by
    rcases abs_choice (t * δ) with ha | ha
    · rw [ha, him]
    · rw [ha, Real.sin_neg, him, neg_zero]
  have hlt_pi : |t * δ| < Real.pi := habs_lt_one.trans (by linarith [Real.two_le_pi])
  exact absurd hsin_abs (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi habs_pos hlt_pi))

/-- Two `GaussianState`s are equal if and only if they have the same characteristic function. -/
theorem GaussianState.ext_charFun {μ : Type*} [Fintype μ] [DecidableEq μ]
    {ρ₁ ρ₂ : GaussianState μ} :
    (∀ z : μ × Fin 2 → ℝ, ρ₁.charFun z = ρ₂.charFun z) ↔ ρ₁ = ρ₂ := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  simp_rw [GaussianState.charFun_def] at h
  obtain ⟨hcov, hmean⟩ := gaussianCharFun_inj ρ₁.isSymm ρ₂.isSymm h
  exact GaussianState.ext hcov hmean

end CharFunInjectivity

/-! ### 2. Basis Equivalence Between `Fin n × Fin 2` and `Fin n ⊕ Fin n` -/

section PhaseOrderBridge

/-- Coordinate equivalence sending interleaved quadrature pairs `(i, 0)` (position) and `(i, 1)`
(momentum) in `Fin n × Fin 2` to block $xp$-ordered coordinates `Sum.inl i` and `Sum.inr i` in
`Fin n ⊕ Fin n`. -/
def phaseOrderEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun s := Sum.elim (fun i ↦ (i, (0 : Fin 2))) (fun i ↦ (i, (1 : Fin 2))) s
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> rfl
  right_inv := by
    rintro (i | i) <;> rfl

theorem phaseOrderEquiv_def (n : ℕ) (p : Fin n × Fin 2) :
    phaseOrderEquiv n p = if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1 :=
  rfl

@[simp]
theorem phaseOrderEquiv_zero (n : ℕ) (i : Fin n) :
    phaseOrderEquiv n (i, 0) = Sum.inl i :=
  rfl

@[simp]
theorem phaseOrderEquiv_one (n : ℕ) (i : Fin n) :
    phaseOrderEquiv n (i, 1) = Sum.inr i :=
  rfl

@[simp]
theorem phaseOrderEquiv_symm_inl (n : ℕ) (i : Fin n) :
    (phaseOrderEquiv n).symm (Sum.inl i) = (i, 0) :=
  rfl

@[simp]
theorem phaseOrderEquiv_symm_inr (n : ℕ) (i : Fin n) :
    (phaseOrderEquiv n).symm (Sum.inr i) = (i, 1) :=
  rfl

/-- Reindexing `sympForm (Fin n)` along `(phaseOrderEquiv n).symm` yields `Matrix.symplecticJ n`. -/
@[simp]
theorem sympForm_submatrix_phaseOrderEquiv (n : ℕ) :
    (sympForm (Fin n)).submatrix (phaseOrderEquiv n).symm (phaseOrderEquiv n).symm =
      Matrix.symplecticJ n := by
  ext (i | i) (j | j) <;>
    by_cases hij : i = j <;>
    simp [Matrix.symplecticJ_def, hij]

/-- Reindexing `Matrix.symplecticJ n` along `phaseOrderEquiv n` yields `sympForm (Fin n)`. -/
@[simp]
theorem symplecticJ_submatrix_phaseOrderEquiv (n : ℕ) :
    (Matrix.symplecticJ n).submatrix (phaseOrderEquiv n) (phaseOrderEquiv n) =
      sympForm (Fin n) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h := congr_fun₂ (sympForm_submatrix_phaseOrderEquiv n)
    (phaseOrderEquiv n (i, a)) (phaseOrderEquiv n (j, b))
  simpa using h.symm

/-- Mode-wise doubled diagonal matrix $\bigoplus_{k \in \mu} d_k I_2$ on `μ × Fin 2`. -/
def modeDiag {μ : Type*} [DecidableEq μ] (d : μ → ℝ) : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ d p.1

theorem modeDiag_def {μ : Type*} [DecidableEq μ] (d : μ → ℝ) :
    modeDiag d = Matrix.diagonal fun p ↦ d p.1 :=
  rfl

@[simp]
theorem modeDiag_apply {μ : Type*} [DecidableEq μ] (d : μ → ℝ) (p q : μ × Fin 2) :
    modeDiag d p q = if p = q then d p.1 else 0 :=
  Matrix.diagonal_apply _ p q

@[simp]
theorem modeDiag_transpose {μ : Type*} [DecidableEq μ] (d : μ → ℝ) :
    (modeDiag d)ᵀ = modeDiag d :=
  Matrix.diagonal_transpose _

@[simp]
theorem modeDiag_one (μ : Type*) [DecidableEq μ] :
    modeDiag (fun _ : μ ↦ (1 : ℝ)) = 1 :=
  Matrix.diagonal_one

@[simp]
theorem modeDiag_mul {μ : Type*} [Fintype μ] [DecidableEq μ] (d₁ d₂ : μ → ℝ) :
    modeDiag d₁ * modeDiag d₂ = modeDiag (fun k ↦ d₁ k * d₂ k) :=
  Matrix.diagonal_mul_diagonal _ _

theorem commute_modeDiag_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ] (d : μ → ℝ) :
    Commute (modeDiag d) (sympForm μ) := by
  rw [Commute, SemiconjBy, modeDiag_def]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij; ring
  · simp [sympForm_apply, hij]

@[simp]
theorem modeDiag_submatrix_phaseOrderEquiv {n : ℕ} (d : Fin n → ℝ) :
    (modeDiag d).submatrix (phaseOrderEquiv n).symm (phaseOrderEquiv n).symm =
      Matrix.williamsonDiag d := by
  ext (i | i) (j | j) <;>
    simp [Matrix.williamsonDiag_eq_diagonal_sumElim, Matrix.diagonal_apply]

@[simp]
theorem williamsonDiag_submatrix_phaseOrderEquiv {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.williamsonDiag d).submatrix (phaseOrderEquiv n) (phaseOrderEquiv n) =
      modeDiag d := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h := congr_fun₂ (modeDiag_submatrix_phaseOrderEquiv d)
    (phaseOrderEquiv n (i, a)) (phaseOrderEquiv n (j, b))
  simpa using h.symm

/-- Mode-wise squeezing diagonal matrix $\bigoplus_{k \in \mu} \mathrm{diag}(e^{r_k}, e^{-r_k})$
on `μ × Fin 2`. -/
def modeSqueezingDiag {μ : Type*} [DecidableEq μ] (r : μ → ℝ) :
    Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  Matrix.diagonal fun p ↦ if p.2 = 0 then Real.exp (r p.1) else Real.exp (-r p.1)

theorem modeSqueezingDiag_def {μ : Type*} [DecidableEq μ] (r : μ → ℝ) :
    modeSqueezingDiag r =
      Matrix.diagonal fun p ↦ if p.2 = 0 then Real.exp (r p.1) else Real.exp (-r p.1) :=
  rfl

@[simp]
theorem modeSqueezingDiag_zero (μ : Type*) [DecidableEq μ] :
    modeSqueezingDiag (0 : μ → ℝ) = 1 := by
  rw [modeSqueezingDiag_def]
  have h : (fun p : μ × Fin 2 ↦ if p.2 = 0 then Real.exp ((0 : μ → ℝ) p.1) else
      Real.exp (-(0 : μ → ℝ) p.1)) = fun _ ↦ 1 := by
    ext ⟨k, a⟩; fin_cases a <;> simp
  rw [h, Matrix.diagonal_one]

@[simp]
theorem modeSqueezingDiag_transpose {μ : Type*} [DecidableEq μ] (r : μ → ℝ) :
    (modeSqueezingDiag r)ᵀ = modeSqueezingDiag r :=
  Matrix.diagonal_transpose _

theorem modeSqueezingDiag_add {μ : Type*} [Fintype μ] [DecidableEq μ] (r₁ r₂ : μ → ℝ) :
    modeSqueezingDiag (r₁ + r₂) = modeSqueezingDiag r₁ * modeSqueezingDiag r₂ := by
  rw [modeSqueezingDiag_def, modeSqueezingDiag_def, modeSqueezingDiag_def,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext ⟨k, a⟩
  fin_cases a
  · simp [Real.exp_add]
  · simp [Real.exp_add, mul_comm]

@[simp]
theorem modeSqueezingDiag_submatrix_phaseOrderEquiv {n : ℕ} (r : Fin n → ℝ) :
    (modeSqueezingDiag r).submatrix (phaseOrderEquiv n).symm (phaseOrderEquiv n).symm =
      Matrix.squeezingDiag r := by
  ext (i | i) (j | j) <;>
    simp [modeSqueezingDiag_def, Matrix.diagonal_apply]

end PhaseOrderBridge

/-! ### 3. Symplectic and Passive Matrices & Unitary Group Correspondence -/

section SymplecticAndPassive

/-- A phase-space matrix $V$ on `μ × Fin 2` is **symplectic** if
$V \Omega_\mu V^{\mathrm{T}} = \Omega_\mu$. -/
def IsSymplecticMat (μ : Type*) [Fintype μ] [DecidableEq μ]
    (V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) : Prop :=
  V * sympForm μ * Vᵀ = sympForm μ

theorem isSymplecticMat_def (μ : Type*) [Fintype μ] [DecidableEq μ]
    (V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    IsSymplecticMat μ V ↔ V * sympForm μ * Vᵀ = sympForm μ :=
  Iff.rfl

@[simp]
theorem isSymplecticMat_one (μ : Type*) [Fintype μ] [DecidableEq μ] :
    IsSymplecticMat μ 1 := by
  simp [IsSymplecticMat]

theorem IsSymplecticMat.mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V₁ V₂ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (h₁ : IsSymplecticMat μ V₁) (h₂ : IsSymplecticMat μ V₂) :
    IsSymplecticMat μ (V₁ * V₂) := by
  rw [IsSymplecticMat, Matrix.transpose_mul]
  calc V₁ * V₂ * sympForm μ * (V₂ᵀ * V₁ᵀ)
      = V₁ * (V₂ * sympForm μ * V₂ᵀ) * V₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = V₁ * sympForm μ * V₁ᵀ := by rw [h₂]
    _ = sympForm μ := h₁

theorem isSymplecticMat_sympForm (μ : Type*) [Fintype μ] [DecidableEq μ] :
    IsSymplecticMat μ (sympForm μ) := by
  simp [IsSymplecticMat]

theorem isSymplecticMat_modeSqueezingDiag {μ : Type*} [Fintype μ] [DecidableEq μ] (r : μ → ℝ) :
    IsSymplecticMat μ (modeSqueezingDiag r) := by
  rw [IsSymplecticMat, modeSqueezingDiag_transpose, modeSqueezingDiag_def]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;>
      simp [sympForm_apply, ← Real.exp_add]
  · simp [sympForm_apply, hij]

/-- Right-inverse of a symplectic matrix $V$: $V (-\Omega_\mu V^{\mathrm{T}} \Omega_\mu) = I$. -/
theorem IsSymplecticMat.mul_neg_sympForm_transpose_sympForm
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    V * (-sympForm μ * Vᵀ * sympForm μ) = 1 := by
  calc V * (-sympForm μ * Vᵀ * sympForm μ)
      = -(V * sympForm μ * Vᵀ) * sympForm μ := by simp [Matrix.mul_assoc]
    _ = -sympForm μ * sympForm μ := by rw [hV]
    _ = 1 := by simp [sympForm_mul_self]

/-- Every symplectic matrix is invertible (`IsUnit V`). -/
theorem IsSymplecticMat.isUnit {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    IsUnit V := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 := congrArg Matrix.det hV.mul_neg_sympForm_transpose_sympForm
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- Explicit formula for the inverse of a symplectic matrix:
$V^{-1} = -\Omega_\mu V^{\mathrm{T}} \Omega_\mu$. -/
theorem IsSymplecticMat.inv_eq {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    V⁻¹ = -sympForm μ * Vᵀ * sympForm μ :=
  Matrix.inv_eq_right_inv hV.mul_neg_sympForm_transpose_sympForm

/-- Equivalence between $V \Omega_\mu V^{\mathrm{T}} = \Omega_\mu$ and
$V^{\mathrm{T}} \Omega_\mu V = \Omega_\mu$. -/
theorem isSymplecticMat_iff_transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} :
    IsSymplecticMat μ V ↔ Vᵀ * sympForm μ * V = sympForm μ := by
  constructor
  · intro hV
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
    have hleft : (-sympForm μ * Vᵀ * sympForm μ) * V = 1 := by
      rw [← hV.inv_eq]
      exact Matrix.nonsing_inv_mul V hdet
    calc Vᵀ * sympForm μ * V
        = sympForm μ * ((-sympForm μ * Vᵀ * sympForm μ) * V) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
              sympForm_mul_self, neg_neg, Matrix.one_mul]
      _ = sympForm μ := by rw [hleft, Matrix.mul_one]
  · intro hVT
    have hright : Vᵀ * (-sympForm μ * V * sympForm μ) = 1 := by
      calc Vᵀ * (-sympForm μ * V * sympForm μ)
          = -(Vᵀ * sympForm μ * V) * sympForm μ := by simp [Matrix.mul_assoc]
        _ = -sympForm μ * sympForm μ := by rw [hVT]
        _ = 1 := by simp [sympForm_mul_self]
    have hdet : IsUnit Vᵀ.det := by
      have h1 := congrArg Matrix.det hright
      rw [Matrix.det_mul, Matrix.det_one] at h1
      exact IsUnit.of_mul_eq_one _ h1
    have hinv : (-sympForm μ * V * sympForm μ) * Vᵀ = 1 := by
      have heq : Vᵀ⁻¹ = -sympForm μ * V * sympForm μ := Matrix.inv_eq_right_inv hright
      rw [← heq]
      exact Matrix.nonsing_inv_mul Vᵀ hdet
    calc V * sympForm μ * Vᵀ
        = sympForm μ * ((-sympForm μ * V * sympForm μ) * Vᵀ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
              sympForm_mul_self, neg_neg, Matrix.one_mul]
      _ = sympForm μ := by rw [hinv, Matrix.mul_one]

theorem IsSymplecticMat.transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    IsSymplecticMat μ Vᵀ := by
  rw [IsSymplecticMat, Matrix.transpose_transpose]
  exact isSymplecticMat_iff_transpose.mp hV

theorem IsSymplecticMat.inv {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    IsSymplecticMat μ V⁻¹ := by
  rw [hV.inv_eq, IsSymplecticMat]
  have hVT := isSymplecticMat_iff_transpose.mp hV
  have htr : (-sympForm μ * Vᵀ * sympForm μ)ᵀ = -sympForm μ * V * sympForm μ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      sympForm_transpose, Matrix.transpose_transpose]
    simp [Matrix.mul_assoc]
  rw [htr]
  calc -sympForm μ * Vᵀ * sympForm μ * sympForm μ * (-sympForm μ * V * sympForm μ)
      = -sympForm μ * Vᵀ * (sympForm μ * sympForm μ) * (-sympForm μ) * V * sympForm μ := by
          simp only [Matrix.mul_assoc]
    _ = -sympForm μ * (Vᵀ * sympForm μ * V) * sympForm μ := by
          rw [sympForm_mul_self]
          simp [Matrix.mul_assoc]
    _ = -sympForm μ * sympForm μ * sympForm μ := by rw [hVT]
    _ = sympForm μ := by simp [sympForm_mul_self]

theorem IsSymplecticMat.transpose_mul_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    Vᵀ * sympForm μ = sympForm μ * V⁻¹ := by
  rw [hV.inv_eq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, sympForm_mul_self,
    neg_neg, Matrix.one_mul]

theorem IsSymplecticMat.sympForm_mul_transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    sympForm μ * Vᵀ = V⁻¹ * sympForm μ := by
  rw [hV.inv_eq]
  simp only [Matrix.mul_assoc, sympForm_mul_self, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_neg]

/-- Conjugating a symplectic matrix by time reversal $\Sigma_\mu$ preserves symplecticity. -/
theorem IsSymplecticMat.timeRev_conj {μ : Type*} [Fintype μ] [DecidableEq μ]
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V) :
    IsSymplecticMat μ (timeRev μ * V * timeRev μ) := by
  rw [IsSymplecticMat, Matrix.transpose_mul, Matrix.transpose_mul, timeRev_transpose]
  calc timeRev μ * V * timeRev μ * sympForm μ * (timeRev μ * (Vᵀ * timeRev μ))
      = timeRev μ * V * (timeRev μ * sympForm μ * timeRev μ) * Vᵀ * timeRev μ := by
          simp only [Matrix.mul_assoc]
    _ = -(timeRev μ * (V * sympForm μ * Vᵀ) * timeRev μ) := by
          rw [timeRev_mul_sympForm_mul_timeRev]
          simp [Matrix.mul_assoc]
    _ = -(timeRev μ * sympForm μ * timeRev μ) := by rw [hV]
    _ = sympForm μ := by rw [timeRev_mul_sympForm_mul_timeRev, neg_neg]

/-- Equivalence between `IsSymplecticMat (Fin n)` and `Matrix.symplecticGroup (Fin n) ℝ` via
`phaseOrderEquiv n`. -/
theorem isSymplecticMat_iff_submatrix_phaseOrderEquiv {n : ℕ}
    {V : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} :
    IsSymplecticMat (Fin n) V ↔
      V.submatrix (phaseOrderEquiv n).symm (phaseOrderEquiv n).symm ∈
        Matrix.symplecticGroup (Fin n) ℝ := by
  rw [IsSymplecticMat, Matrix.mem_symplecticGroup_iff_mul_symplecticJ_mul_transpose,
    ← sympForm_submatrix_phaseOrderEquiv n]
  let e := (phaseOrderEquiv n).symm
  have hmul1 : V.submatrix e e * (sympForm (Fin n)).submatrix e e =
      (V * sympForm (Fin n)).submatrix e e := by
    ext a b; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.sum_comp fun k ↦ V (e a) k * sympForm (Fin n) k (e b)
  have hmul2 : (V * sympForm (Fin n)).submatrix e e * (V.submatrix e e)ᵀ =
      (V * sympForm (Fin n) * Vᵀ).submatrix e e := by
    ext a b; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact e.sum_comp fun k ↦ (V * sympForm (Fin n)) (e a) k * Vᵀ k (e b)
  rw [hmul1, hmul2]
  constructor
  · intro h; rw [h]
  · intro h; ext p q
    simpa [e] using congr_fun₂ h ((phaseOrderEquiv n) p) ((phaseOrderEquiv n) q)

/-- Bipartite direct sum $V_A \oplus V_B$ on `(μ ⊕ ν) × Fin 2`. -/
def phaseDirectSum {μ ν : Type*} (VA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (VB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    Matrix ((μ ⊕ ν) × Fin 2) ((μ ⊕ ν) × Fin 2) ℝ :=
  (Matrix.fromBlocks VA 0 0 VB).submatrix (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν)

theorem phaseDirectSum_def {μ ν : Type*} (VA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (VB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    phaseDirectSum VA VB =
      (Matrix.fromBlocks VA 0 0 VB).submatrix
        (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) :=
  rfl

@[simp]
theorem phaseDirectSum_one (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    phaseDirectSum (1 : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
      (1 : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) = 1 := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [phaseDirectSum, Matrix.one_apply]

@[simp]
theorem phaseDirectSum_transpose {μ ν : Type*} (VA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (VB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    (phaseDirectSum VA VB)ᵀ = phaseDirectSum VAᵀ VBᵀ := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [phaseDirectSum]

theorem phaseDirectSum_mul {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A₁ A₂ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    (B₁ B₂ : Matrix (ν × Fin 2) (ν × Fin 2) ℝ) :
    phaseDirectSum A₁ B₁ * phaseDirectSum A₂ B₂ =
      phaseDirectSum (A₁ * A₂) (B₁ * B₂) := by
  have hsub : ∀ M N : Matrix (μ × Fin 2 ⊕ ν × Fin 2) (μ × Fin 2 ⊕ ν × Fin 2) ℝ,
      M.submatrix (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) *
        N.submatrix (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) =
      (M * N).submatrix (bipartitePhaseEquiv μ ν) (bipartitePhaseEquiv μ ν) := by
    intro M N; ext p q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact (bipartitePhaseEquiv μ ν).sum_comp fun k ↦ M _ k * N k _
  rw [phaseDirectSum_def, phaseDirectSum_def, hsub, Matrix.fromBlocks_multiply]
  simp [phaseDirectSum_def]

theorem sympForm_eq_phaseDirectSum (μ ν : Type*) [DecidableEq μ] [DecidableEq ν] :
    sympForm (μ ⊕ ν) = phaseDirectSum (sympForm μ) (sympForm ν) := by
  ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp [phaseDirectSum]

theorem IsSymplecticMat.directSum {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν]
    {VA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} {VB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ}
    (hA : IsSymplecticMat μ VA) (hB : IsSymplecticMat ν VB) :
    IsSymplecticMat (μ ⊕ ν) (phaseDirectSum VA VB) := by
  rw [IsSymplecticMat, sympForm_eq_phaseDirectSum, phaseDirectSum_transpose,
    phaseDirectSum_mul, phaseDirectSum_mul, hA, hB]

/-- A phase-space matrix $O$ on `μ × Fin 2` is **passive** (orthogonal symplectic) if it is both
symplectic ($O \Omega_\mu O^{\mathrm{T}} = \Omega_\mu$) and orthogonal ($O O^{\mathrm{T}} = I$). -/
def IsPassiveSymplecticMat (μ : Type*) [Fintype μ] [DecidableEq μ]
    (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) : Prop :=
  IsSymplecticMat μ O ∧ O * Oᵀ = 1

theorem isPassiveSymplecticMat_def (μ : Type*) [Fintype μ] [DecidableEq μ]
    (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    IsPassiveSymplecticMat μ O ↔ IsSymplecticMat μ O ∧ O * Oᵀ = 1 :=
  Iff.rfl

@[simp]
theorem isPassiveSymplecticMat_one (μ : Type*) [Fintype μ] [DecidableEq μ] :
    IsPassiveSymplecticMat μ 1 :=
  ⟨isSymplecticMat_one μ, by simp⟩

theorem IsPassiveSymplecticMat.isSymplecticMat {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    IsSymplecticMat μ O :=
  hO.1

theorem IsPassiveSymplecticMat.mul_transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    O * Oᵀ = 1 :=
  hO.2

theorem IsPassiveSymplecticMat.transpose_mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    Oᵀ * O = 1 :=
  mul_eq_one_comm.mp hO.2

theorem IsPassiveSymplecticMat.inv_eq_transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    O⁻¹ = Oᵀ :=
  Matrix.inv_eq_right_inv hO.2

/-- Every passive symplectic matrix commutes with $\Omega_\mu$. -/
theorem IsPassiveSymplecticMat.commute_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    Commute O (sympForm μ) := by
  rw [Commute, SemiconjBy]
  calc O * sympForm μ
      = O * sympForm μ * (Oᵀ * O) := by rw [hO.transpose_mul, Matrix.mul_one]
    _ = (O * sympForm μ * Oᵀ) * O := by simp only [Matrix.mul_assoc]
    _ = sympForm μ * O := by rw [hO.1]

/-- Any symplectic matrix commuting with $\Omega_\mu$ is passive. -/
theorem isPassiveSymplecticMat_of_symplectic_of_commute {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hS : IsSymplecticMat μ O) (hC : Commute O (sympForm μ)) :
    IsPassiveSymplecticMat μ O := by
  refine ⟨hS, ?_⟩
  have h1 : sympForm μ * (O * Oᵀ) = sympForm μ := by
    calc sympForm μ * (O * Oᵀ)
        = (sympForm μ * O) * Oᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (O * sympForm μ) * Oᵀ := by rw [← hC.eq]
      _ = sympForm μ := hS
  calc O * Oᵀ
      = (-sympForm μ * sympForm μ) * (O * Oᵀ) := by simp [sympForm_mul_self]
    _ = -sympForm μ * (sympForm μ * (O * Oᵀ)) := by simp only [Matrix.mul_assoc]
    _ = -sympForm μ * sympForm μ := by rw [h1]
    _ = 1 := by simp [sympForm_mul_self]

/-- Any orthogonal matrix commuting with $\Omega_\mu$ is passive symplectic. -/
theorem isPassiveSymplecticMat_of_orthogonal_of_commute {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hO : O * Oᵀ = 1) (hC : Commute O (sympForm μ)) :
    IsPassiveSymplecticMat μ O := by
  refine ⟨?_, hO⟩
  rw [IsSymplecticMat, hC.eq, Matrix.mul_assoc, hO, Matrix.mul_one]

theorem IsPassiveSymplecticMat.mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O₁ O₂ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (h₁ : IsPassiveSymplecticMat μ O₁) (h₂ : IsPassiveSymplecticMat μ O₂) :
    IsPassiveSymplecticMat μ (O₁ * O₂) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  rw [Matrix.transpose_mul]
  calc O₁ * O₂ * (O₂ᵀ * O₁ᵀ)
      = O₁ * (O₂ * O₂ᵀ) * O₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₂.2, Matrix.mul_one, h₁.2]

theorem IsPassiveSymplecticMat.transpose {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    IsPassiveSymplecticMat μ Oᵀ :=
  ⟨hO.1.transpose, by rw [Matrix.transpose_transpose, hO.transpose_mul]⟩

theorem IsPassiveSymplecticMat.inv {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    IsPassiveSymplecticMat μ O⁻¹ := by
  rw [hO.inv_eq_transpose]
  exact hO.transpose

theorem IsPassiveSymplecticMat.timeRev_conj {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    IsPassiveSymplecticMat μ (timeRev μ * O * timeRev μ) := by
  refine ⟨hO.1.timeRev_conj, ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul, timeRev_transpose]
  calc timeRev μ * O * timeRev μ * (timeRev μ * (Oᵀ * timeRev μ))
      = timeRev μ * O * (timeRev μ * timeRev μ) * Oᵀ * timeRev μ := by simp only [Matrix.mul_assoc]
    _ = timeRev μ * (O * Oᵀ) * timeRev μ := by
          rw [timeRev_mul_self]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hO.2, Matrix.mul_one, timeRev_mul_self]

theorem IsPassiveSymplecticMat.directSum {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν]
    {OA : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} {OB : Matrix (ν × Fin 2) (ν × Fin 2) ℝ}
    (hA : IsPassiveSymplecticMat μ OA) (hB : IsPassiveSymplecticMat ν OB) :
    IsPassiveSymplecticMat (μ ⊕ ν) (phaseDirectSum OA OB) := by
  refine ⟨hA.1.directSum hB.1, ?_⟩
  rw [phaseDirectSum_transpose, phaseDirectSum_mul, hA.2, hB.2, phaseDirectSum_one]

/-- Real $(2|\mu| \times 2|\mu|)$ passive phase-space matrix associated to a complex matrix
$U \in \mathrm{M}_\mu(\mathbb{C})$, with $2 \times 2$ blocks
$\mathrm{Re}(U_{ij}) I_2 - \mathrm{Im}(U_{ij}) \Omega_1$. -/
def passiveOfUnitary {μ : Type*} (U : Matrix μ μ ℂ) :
    Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    (U p.1 q.1).re * (if p.2 = q.2 then 1 else 0) -
      (U p.1 q.1).im * omegaBlock p.2 q.2

theorem passiveOfUnitary_def {μ : Type*} (U : Matrix μ μ ℂ) :
    passiveOfUnitary U =
      Matrix.of fun p q ↦
        (U p.1 q.1).re * (if p.2 = q.2 then 1 else 0) -
          (U p.1 q.1).im * omegaBlock p.2 q.2 :=
  rfl

@[simp]
theorem passiveOfUnitary_apply {μ : Type*} (U : Matrix μ μ ℂ) (p q : μ × Fin 2) :
    passiveOfUnitary U p q =
      (U p.1 q.1).re * (if p.2 = q.2 then 1 else 0) -
        (U p.1 q.1).im * omegaBlock p.2 q.2 :=
  rfl

/-- Inverse map extracting the complex mode matrix $U \in \mathrm{M}_\mu(\mathbb{C})$ from a
real phase-space matrix $O$, with entries $U_{ij} = O_{(i,0),(j,0)} + i\, O_{(i,1),(j,0)}$. -/
def unitaryOfPassive {μ : Type*} (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    Matrix μ μ ℂ :=
  Matrix.of fun i j ↦
    ((O (i, 0) (j, 0) : ℝ) : ℂ) + ((O (i, 1) (j, 0) : ℝ) : ℂ) * Complex.I

theorem unitaryOfPassive_def {μ : Type*} (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    unitaryOfPassive O =
      Matrix.of fun i j ↦
        ((O (i, 0) (j, 0) : ℝ) : ℂ) + ((O (i, 1) (j, 0) : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp]
theorem unitaryOfPassive_apply {μ : Type*} (O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (i j : μ) :
    unitaryOfPassive O i j =
      ((O (i, 0) (j, 0) : ℝ) : ℂ) + ((O (i, 1) (j, 0) : ℝ) : ℂ) * Complex.I :=
  rfl

@[simp]
theorem passiveOfUnitary_one (μ : Type*) [DecidableEq μ] :
    passiveOfUnitary (1 : Matrix μ μ ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · simp [hij]

@[simp]
theorem passiveOfUnitary_conjTranspose {μ : Type*} (U : Matrix μ μ ℂ) :
    passiveOfUnitary Uᴴ = (passiveOfUnitary U)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp

theorem passiveOfUnitary_mul {μ : Type*} [Fintype μ] (U W : Matrix μ μ ℂ) :
    passiveOfUnitary (U * W) = passiveOfUnitary U * passiveOfUnitary W := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hp00 : ∀ (M : Matrix μ μ ℂ) (x y : μ), passiveOfUnitary M (x, 0) (y, 0) = (M x y).re := by
    intro M x y; simp [passiveOfUnitary_apply, omegaBlock_apply]
  have hp01 : ∀ (M : Matrix μ μ ℂ) (x y : μ), passiveOfUnitary M (x, 0) (y, 1) = -(M x y).im := by
    intro M x y; simp [passiveOfUnitary_apply, omegaBlock_apply]
  have hp10 : ∀ (M : Matrix μ μ ℂ) (x y : μ), passiveOfUnitary M (x, 1) (y, 0) = (M x y).im := by
    intro M x y; simp [passiveOfUnitary_apply, omegaBlock_apply]
  have hp11 : ∀ (M : Matrix μ μ ℂ) (x y : μ), passiveOfUnitary M (x, 1) (y, 1) = (M x y).re := by
    intro M x y; simp [passiveOfUnitary_apply, omegaBlock_apply]
  fin_cases a <;> fin_cases b
  · change passiveOfUnitary (U * W) (i, 0) (j, 0) =
      ∑ x, ∑ c : Fin 2, passiveOfUnitary U (i, 0) (x, c) * passiveOfUnitary W (x, c) (j, 0)
    simp_rw [Fin.sum_univ_two, hp00, hp01, hp10, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · change passiveOfUnitary (U * W) (i, 0) (j, 1) =
      ∑ x, ∑ c : Fin 2, passiveOfUnitary U (i, 0) (x, c) * passiveOfUnitary W (x, c) (j, 1)
    simp_rw [Fin.sum_univ_two, hp00, hp01, hp11, Matrix.mul_apply, Complex.im_sum, Complex.mul_im,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · change passiveOfUnitary (U * W) (i, 1) (j, 0) =
      ∑ x, ∑ c : Fin 2, passiveOfUnitary U (i, 1) (x, c) * passiveOfUnitary W (x, c) (j, 0)
    simp_rw [Fin.sum_univ_two, hp10, hp11, hp00, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · change passiveOfUnitary (U * W) (i, 1) (j, 1) =
      ∑ x, ∑ c : Fin 2, passiveOfUnitary U (i, 1) (x, c) * passiveOfUnitary W (x, c) (j, 1)
    simp_rw [Fin.sum_univ_two, hp10, hp11, hp01, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Entrywise complex conjugation $U \mapsto U^*$ corresponds to conjugation by time reversal
$\Sigma_\mu$ in phase space. -/
theorem passiveOfUnitary_map_star {μ : Type*} [Fintype μ] [DecidableEq μ] (U : Matrix μ μ ℂ) :
    passiveOfUnitary (U.map star) = timeRev μ * passiveOfUnitary U * timeRev μ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ x : μ, (∑ c : Fin 2, timeRev μ (i, a) (x, c) *
      (passiveOfUnitary U * timeRev μ) (x, c) (j, b)) =
      if i = x then sigmaBlock a a * (passiveOfUnitary U * timeRev μ) (i, a) (j, b) else 0 := by
    intro x
    by_cases hix : i = x
    · subst hix
      fin_cases a <;> simp
    · simp [timeRev_apply, hix]
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hcol : ∀ y : μ, (∑ d : Fin 2, passiveOfUnitary U (i, a) (y, d) * timeRev μ (y, d) (j, b)) =
      if y = j then passiveOfUnitary U (i, a) (j, b) * sigmaBlock b b else 0 := by
    intro y
    by_cases hyj : y = j
    · subst hyj
      fin_cases b <;> simp
    · simp [timeRev_apply, hyj]
  simp_rw [hcol]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  fin_cases a <;> fin_cases b <;> simp [RCLike.star_def]

theorem commute_passiveOfUnitary_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (U : Matrix μ μ ℂ) :
    Commute (passiveOfUnitary U) (sympForm μ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL : ∀ x : μ, (∑ c : Fin 2, passiveOfUnitary U (i, a) (x, c) * sympForm μ (x, c) (j, b)) =
      if x = j then ∑ c : Fin 2, passiveOfUnitary U (i, a) (j, c) * omegaBlock c b else 0 := by
    intro x; by_cases h : x = j <;> simp [h, sympForm_apply]
  have hR : ∀ x : μ, (∑ c : Fin 2, sympForm μ (i, a) (x, c) * passiveOfUnitary U (x, c) (j, b)) =
      if i = x then ∑ c : Fin 2, omegaBlock a c * passiveOfUnitary U (i, c) (j, b) else 0 := by
    intro x; by_cases h : i = x <;> simp [h, sympForm_apply]
  simp_rw [hL, hR]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

theorem isPassiveSymplecticMat_passiveOfUnitary {μ : Type*} [Fintype μ] [DecidableEq μ]
    {U : Matrix μ μ ℂ} (hU : U ∈ Matrix.unitaryGroup μ ℂ) :
    IsPassiveSymplecticMat μ (passiveOfUnitary U) := by
  refine isPassiveSymplecticMat_of_orthogonal_of_commute ?_ (commute_passiveOfUnitary_sympForm U)
  have hU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [← passiveOfUnitary_conjTranspose, ← passiveOfUnitary_mul, hU', passiveOfUnitary_one]

@[simp]
theorem unitaryOfPassive_passiveOfUnitary {μ : Type*} (U : Matrix μ μ ℂ) :
    unitaryOfPassive (passiveOfUnitary U) = U := by
  ext i j
  apply Complex.ext <;> simp

/-- Every real phase-space matrix commuting with $\Omega_\mu$ has the form
`passiveOfUnitary (unitaryOfPassive O)`. -/
theorem passiveOfUnitary_unitaryOfPassive {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hC : Commute O (sympForm μ)) :
    passiveOfUnitary (unitaryOfPassive O) = O := by
  have hblock : ∀ i j : μ,
      O (i, 1) (j, 1) = O (i, 0) (j, 0) ∧ O (i, 0) (j, 1) = -O (i, 1) (j, 0) := by
    intro i j
    have h00 := congr_fun₂ hC.eq (i, 0) (j, 0)
    have h01 := congr_fun₂ hC.eq (i, 0) (j, 1)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      at h00 h01
    have hL : ∀ b : Fin 2, ∀ x : μ,
        (∑ c : Fin 2, O (i, 0) (x, c) * sympForm μ (x, c) (j, b)) =
        if x = j then ∑ c : Fin 2, O (i, 0) (j, c) * omegaBlock c b else 0 := by
      intro b x; by_cases h : x = j <;> simp [h, sympForm_apply]
    have hR : ∀ b : Fin 2, ∀ x : μ,
        (∑ c : Fin 2, sympForm μ (i, 0) (x, c) * O (x, c) (j, b)) =
        if i = x then ∑ c : Fin 2, omegaBlock 0 c * O (i, c) (j, b) else 0 := by
      intro b x; by_cases h : i = x <;> simp [h, sympForm_apply]
    simp_rw [hL, hR] at h00 h01
    simp at h00 h01
    exact ⟨by linarith, by linarith⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨hd, hoff⟩ := hblock i j
  fin_cases a <;> fin_cases b <;> simp [hd, hoff]

theorem unitaryOfPassive_mem_unitaryGroup {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hO : IsPassiveSymplecticMat μ O) :
    unitaryOfPassive O ∈ Matrix.unitaryGroup μ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hinj : ∀ A B : Matrix μ μ ℂ, passiveOfUnitary A = passiveOfUnitary B → A = B := by
    intro A B h
    rw [← unitaryOfPassive_passiveOfUnitary A, ← unitaryOfPassive_passiveOfUnitary B, h]
  apply hinj
  rw [passiveOfUnitary_mul, passiveOfUnitary_conjTranspose,
    passiveOfUnitary_unitaryOfPassive hO.commute_sympForm, hO.2, passiveOfUnitary_one]

/-- Exact characterization: $O$ is passive symplectic if and only if
$O = \mathrm{passiveOfUnitary}\,U$ for a unitary matrix $U \in \mathrm{U}(\mu)$. -/
theorem isPassiveSymplecticMat_iff_exists_unitary {μ : Type*} [Fintype μ] [DecidableEq μ]
    {O : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} :
    IsPassiveSymplecticMat μ O ↔
      ∃ U ∈ Matrix.unitaryGroup μ ℂ, passiveOfUnitary U = O :=
  ⟨fun hO ↦ ⟨unitaryOfPassive O, unitaryOfPassive_mem_unitaryGroup hO,
    passiveOfUnitary_unitaryOfPassive hO.commute_sympForm⟩,
   fun ⟨_, hU, hEq⟩ ↦ hEq ▸ isPassiveSymplecticMat_passiveOfUnitary hU⟩

end SymplecticAndPassive

/-! ### 4. Mode-Indexed Williamson Normal Form, Bloch–Messiah, and Pure Gaussian States -/

section WilliamsonAndPureStates

private lemma submatrix_mul_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix κ κ ℝ) (e : ι ≃ κ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun k ↦ A (e i) k * B k (e j)

/-- Mode-indexed Williamson's theorem on `Fin n × Fin 2`: every positive-definite symmetric matrix
`Γ` admits a symplectic matrix `S` such that `Sᵀ * Γ * S = modeDiag d` with positive nondecreasing
symplectic eigenvalues `d`. -/
theorem exists_modeWilliamsonDiag {n : ℕ}
    {Γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hΓ : Γ.PosDef) :
    ∃ S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ,
      ∃ d : Fin n → ℝ,
        IsSymplecticMat (Fin n) S ∧ (∀ i, 0 < d i) ∧ Monotone d ∧
        Sᵀ * Γ * S = modeDiag d := by
  let e := phaseOrderEquiv n
  have hΓ' : (Γ.submatrix e.symm e.symm).PosDef := hΓ.submatrix e.symm.injective
  obtain ⟨S₀, hS₀, d, hd_pos, hd_mono, hdiag⟩ := hΓ'.exists_williamsonDiag
  let S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := S₀.submatrix e e
  have hS : IsSymplecticMat (Fin n) S := by
    rw [isSymplecticMat_iff_submatrix_phaseOrderEquiv]
    have heq : S.submatrix e.symm e.symm = S₀ := by ext a b; simp [S]
    rwa [heq]
  refine ⟨S, d, hS, hd_pos, hd_mono, ?_⟩
  have hΓ_eq : Γ = (Γ.submatrix e.symm e.symm).submatrix e e := by ext p q; simp
  calc Sᵀ * Γ * S
      = S₀ᵀ.submatrix e e * (Γ.submatrix e.symm e.symm).submatrix e e * S₀.submatrix e e := by
          rw [← hΓ_eq]; rfl
    _ = (S₀ᵀ * Γ.submatrix e.symm e.symm * S₀).submatrix e e := by
          rw [submatrix_mul_equiv, submatrix_mul_equiv]
    _ = (Matrix.williamsonDiag d).submatrix e e := by rw [hdiag]
    _ = modeDiag d := williamsonDiag_submatrix_phaseOrderEquiv d

/-- For any `GaussianState (Fin n)`, its Williamson symplectic eigenvalues satisfy the physical
Robertson–Schrödinger lower bound $1 \le \nu_i$ for every mode $i$. -/
theorem GaussianState.exists_modeWilliamsonDiag_ge_one {n : ℕ} (ρ : GaussianState (Fin n)) :
    ∃ S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ,
      ∃ d : Fin n → ℝ,
        IsSymplecticMat (Fin n) S ∧ (∀ i, 1 ≤ d i) ∧ Monotone d ∧
        Sᵀ * ρ.cov * S = modeDiag d := by
  obtain ⟨S, d, hS, _, hd_mono, hdiag⟩ := exists_modeWilliamsonDiag ρ.cov_posDef
  refine ⟨S, d, hS, fun i ↦ ?_, hd_mono, hdiag⟩
  have hunc := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose (Fin n))).mp
    ρ.uncertainty
  let u : Fin n × Fin 2 → ℝ := S *ᵥ Pi.single (i, 0) 1
  let v : Fin n × Fin 2 → ℝ := S *ᵥ Pi.single (i, 1) 1
  let w : Fin n × Fin 2 → ℂ := fun p ↦ ((u p : ℝ) : ℂ) + ((v p : ℝ) : ℂ) * Complex.I
  have hw := hunc w
  have hre_w : (fun p ↦ (w p).re) = u := by ext p; simp [w]
  have him_w : (fun p ↦ (w p).im) = v := by ext p; simp [w]
  have hquad_mat : ∀ (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (x y : Fin n × Fin 2 → ℝ),
      (S *ᵥ x) ⬝ᵥ M *ᵥ (S *ᵥ y) = x ⬝ᵥ (Sᵀ * M * S) *ᵥ y := by
    intro M x y
    have hL : ∀ (A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (a b : Fin n × Fin 2 → ℝ),
        (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Aᵀ *ᵥ b) := by
      intro A a b
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hL S x (M *ᵥ (S *ᵥ y)), Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hre : (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re = 2 * d i := by
    rw [re_dotProduct_mulVec_ofReal, hre_w, him_w, hquad_mat, hquad_mat, hdiag]
    simp [modeDiag_def]
    ring
  have hskew : star w ⬝ᵥ (sympForm (Fin n)).map Complex.ofReal *ᵥ w = 2 * Complex.I := by
    rw [dotProduct_mulVec_skew_complex (sympForm_transpose (Fin n)), hre_w, him_w, hquad_mat,
      isSymplecticMat_iff_transpose.mp hS]
    have huv : Pi.single (i, 0) 1 ⬝ᵥ sympForm (Fin n) *ᵥ Pi.single (i, 1) 1 = 1 := by
      simp [sympForm_apply]
    rw [huv]
    simp
  rw [hre, hskew, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hw
  linarith

/-- Mode-indexed Bloch–Messiah (Euler) decomposition on `Fin n × Fin 2`: every symplectic matrix
`S` factors as `O₁ * modeSqueezingDiag r * O₂` for passive symplectic `O₁, O₂` and nonnegative
antitone squeezing parameters `r`. -/
theorem exists_modeBlochMessiah {n : ℕ}
    {S : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ} (hS : IsSymplecticMat (Fin n) S) :
    ∃ O₁ O₂ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ,
      ∃ r : Fin n → ℝ,
        IsPassiveSymplecticMat (Fin n) O₁ ∧ IsPassiveSymplecticMat (Fin n) O₂ ∧
        (∀ i, 0 ≤ r i) ∧ Antitone r ∧
        S = O₁ * modeSqueezingDiag r * O₂ := by
  let e := phaseOrderEquiv n
  have hS' : S.submatrix e.symm e.symm ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    isSymplecticMat_iff_submatrix_phaseOrderEquiv.mp hS
  obtain ⟨K, L, r, hKS, hKO, hLS, hLO, hr_nn, hr_anti, hfac⟩ := Matrix.exists_blochMessiah hS'
  let O₁ := K.submatrix e e
  let O₂ := L.submatrix e e
  have hpass : ∀ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      M ∈ Matrix.symplecticGroup (Fin n) ℝ → M ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ →
      IsPassiveSymplecticMat (Fin n) (M.submatrix e e) := by
    intro M hMS hMO
    refine ⟨?_, ?_⟩
    · rw [isSymplecticMat_iff_submatrix_phaseOrderEquiv]
      have heq : (M.submatrix e e).submatrix e.symm e.symm = M := by ext a b; simp
      rwa [heq]
    · have h1 : (M.submatrix e e) * (M.submatrix e e)ᵀ = (M * Mᵀ).submatrix e e :=
        submatrix_mul_equiv M Mᵀ e
      have hMO' : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hMO
      rw [h1, hMO']
      ext p q; simp [Matrix.one_apply]
  refine ⟨O₁, O₂, r, hpass K hKS hKO, hpass L hLS hLO, hr_nn, hr_anti, ?_⟩
  have hsq : modeSqueezingDiag r = (Matrix.squeezingDiag r).submatrix e e := by
    ext p q
    have h := congr_fun₂ (modeSqueezingDiag_submatrix_phaseOrderEquiv r) (e p) (e q)
    simpa [e] using h
  calc S
      = (S.submatrix e.symm e.symm).submatrix e e := by ext p q; simp
    _ = (K * Matrix.squeezingDiag r * L).submatrix e e := by rw [hfac]
    _ = O₁ * modeSqueezingDiag r * O₂ := by
          rw [hsq, ← submatrix_mul_equiv, ← submatrix_mul_equiv]

/-- Affine symplectic Gaussian unitary action $(\Gamma, \mathbf{d}) \mapsto
(V \Gamma V^{\mathrm{T}}, V \mathbf{d} + \boldsymbol{\xi})$ on `GaussianState μ`. -/
def GaussianState.symplecticMap {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : IsSymplecticMat μ V) (ξ : μ × Fin 2 → ℝ) : GaussianState μ where
  cov := V * ρ.cov * Vᵀ
  mean := V *ᵥ ρ.mean + ξ
  isSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      ρ.isSymm.eq, Matrix.mul_assoc]
  uncertainty := by
    have hSymm : (V * ρ.cov * Vᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        ρ.isSymm.eq, Matrix.mul_assoc]
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose μ)]
    have hρ := (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose μ)).mp ρ.uncertainty
    intro w
    let w' := Vᵀ.map Complex.ofReal *ᵥ w
    have h1 : star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w =
        star w' ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w' := by
      conv_lhs => rw [← hV]
      exact quadForm_mul_transpose V (sympForm μ) w
    have h2 : (star w ⬝ᵥ (V * ρ.cov * Vᵀ).map Complex.ofReal *ᵥ w).re =
        (star w' ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w').re := by
      rw [quadForm_mul_transpose V ρ.cov w]
    rw [h1, h2]
    exact hρ w'

@[simp]
theorem GaussianState.symplecticMap_cov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : IsSymplecticMat μ V) (ξ : μ × Fin 2 → ℝ) :
    (ρ.symplecticMap hV ξ).cov = V * ρ.cov * Vᵀ :=
  rfl

@[simp]
theorem GaussianState.symplecticMap_mean {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : IsSymplecticMat μ V) (ξ : μ × Fin 2 → ℝ) :
    (ρ.symplecticMap hV ξ).mean = V *ᵥ ρ.mean + ξ :=
  rfl

/-- A `GaussianState` is **pure** if its covariance matrix satisfies
$-\Gamma \Omega_\mu \Gamma \Omega_\mu = I$. -/
def GaussianState.IsPure {μ : Type*} [Fintype μ] [DecidableEq μ] (ρ : GaussianState μ) : Prop :=
  -ρ.cov * sympForm μ * ρ.cov * sympForm μ = 1

theorem GaussianState.isPure_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) :
    ρ.IsPure ↔ -ρ.cov * sympForm μ * ρ.cov * sympForm μ = 1 :=
  Iff.rfl

/-- Equivalence: a `GaussianState` `ρ` is pure if and only if its covariance matrix `ρ.cov` is
symplectic ($-\Gamma\Omega\Gamma\Omega = I$ iff $\Gamma\Omega\Gamma^{\mathrm{T}} = \Omega$). -/
theorem GaussianState.isPure_iff_isSymplecticMat {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) :
    ρ.IsPure ↔ IsSymplecticMat μ ρ.cov := by
  rw [GaussianState.IsPure, IsSymplecticMat, ρ.isSymm.eq]
  constructor
  · intro h
    have hmul := congrArg (· * sympForm μ) h
    calc ρ.cov * sympForm μ * ρ.cov
        = (-ρ.cov * sympForm μ * ρ.cov) * (sympForm μ * sympForm μ) := by
            rw [sympForm_mul_self]; simp
      _ = (-ρ.cov * sympForm μ * ρ.cov * sympForm μ) * sympForm μ := by
            simp only [Matrix.mul_assoc]
      _ = sympForm μ := by rw [hmul, Matrix.one_mul]
  · intro h
    calc -ρ.cov * sympForm μ * ρ.cov * sympForm μ
        = -(ρ.cov * sympForm μ * ρ.cov) * sympForm μ := by simp
      _ = -sympForm μ * sympForm μ := by rw [h]
      _ = 1 := by simp [sympForm_mul_self]

@[simp]
theorem GaussianState.isPure_displacedVacuum (μ : Type*) [Fintype μ] [DecidableEq μ]
    (d : μ × Fin 2 → ℝ) : (GaussianState.displacedVacuum μ d).IsPure := by
  rw [isPure_iff_isSymplecticMat, displacedVacuum_cov]
  exact isSymplecticMat_one μ

@[simp]
theorem GaussianState.isPure_vacuum (μ : Type*) [Fintype μ] [DecidableEq μ] :
    (GaussianState.vacuum μ).IsPure := by
  rw [GaussianState.vacuum_def]
  exact isPure_displacedVacuum μ 0

theorem GaussianState.IsPure.symplecticMap {μ : Type*} [Fintype μ] [DecidableEq μ]
    {ρ : GaussianState μ} (hρ : ρ.IsPure) {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ}
    (hV : IsSymplecticMat μ V) (ξ : μ × Fin 2 → ℝ) :
    (ρ.symplecticMap hV ξ).IsPure := by
  rw [isPure_iff_isSymplecticMat] at hρ ⊢
  exact (hV.mul hρ).mul hV.transpose

theorem GaussianState.IsPure.prod {μ ν : Type*} [Fintype μ] [DecidableEq μ]
    [Fintype ν] [DecidableEq ν] {ρA : GaussianState μ} {ρB : GaussianState ν}
    (hA : ρA.IsPure) (hB : ρB.IsPure) :
    (ρA.prod ρB).IsPure := by
  rw [isPure_iff_isSymplecticMat] at hA hB ⊢
  rw [GaussianState.prod_cov, ← phaseDirectSum_def]
  exact hA.directSum hB

/-- Every symplectic matrix $R$ defines a pure zero-mean Gaussian state with covariance matrix
$R R^{\mathrm{T}}$. -/
def GaussianState.ofSymplectic {μ : Type*} [Fintype μ] [DecidableEq μ]
    (R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hR : IsSymplecticMat μ R) : GaussianState μ :=
  (GaussianState.vacuum μ).symplecticMap hR 0

@[simp]
theorem GaussianState.ofSymplectic_cov {μ : Type*} [Fintype μ] [DecidableEq μ]
    (R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hR : IsSymplecticMat μ R) :
    (GaussianState.ofSymplectic R hR).cov = R * Rᵀ := by
  simp [GaussianState.ofSymplectic]

@[simp]
theorem GaussianState.ofSymplectic_mean {μ : Type*} [Fintype μ] [DecidableEq μ]
    (R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hR : IsSymplecticMat μ R) :
    (GaussianState.ofSymplectic R hR).mean = 0 := by
  simp [GaussianState.ofSymplectic]

theorem GaussianState.isPure_ofSymplectic {μ : Type*} [Fintype μ] [DecidableEq μ]
    (R : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (hR : IsSymplecticMat μ R) :
    (GaussianState.ofSymplectic R hR).IsPure :=
  (GaussianState.isPure_vacuum μ).symplecticMap hR 0

end WilliamsonAndPureStates

/-! ### 5. Optical Gates, U(1) Charge Rotations, and Noncommutative Trace Conservation -/

section GatesAndConservation

/-- Single-mode phase-shifter $2 \times 2$ matrix
$V_{\mathrm{ps}}(\phi) =
\begin{pmatrix} \cos\phi & -\sin\phi \\ \sin\phi & \cos\phi \end{pmatrix}$. -/
def phaseShiftBlock (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦
    Real.cos φ * (if a = b then 1 else 0) - Real.sin φ * omegaBlock a b

theorem phaseShiftBlock_def (φ : ℝ) :
    phaseShiftBlock φ =
      Matrix.of fun a b ↦
        Real.cos φ * (if a = b then 1 else 0) - Real.sin φ * omegaBlock a b :=
  rfl

/-- Multi-mode passive $\mathrm{U}(1)$ phase-space representation
$O_q(\theta) = \bigoplus_{k \in \mu} V_{\mathrm{ps}}(q_k \theta)$ associated to mode charges
$q : \mu \to \mathbb{R}$. -/
def u1PhaseRep {μ : Type*} [DecidableEq μ] (q : μ → ℝ) (θ : ℝ) :
    Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  passiveOfUnitary (Matrix.diagonal fun k ↦ Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I))

theorem u1PhaseRep_def {μ : Type*} [DecidableEq μ] (q : μ → ℝ) (θ : ℝ) :
    u1PhaseRep q θ =
      passiveOfUnitary (Matrix.diagonal fun k ↦ Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I)) :=
  rfl

@[simp]
theorem u1PhaseRep_zero {μ : Type*} [DecidableEq μ] (q : μ → ℝ) :
    u1PhaseRep q 0 = 1 := by
  simp [u1PhaseRep, Matrix.diagonal_one]

theorem u1PhaseRep_add {μ : Type*} [Fintype μ] [DecidableEq μ] (q : μ → ℝ) (θ₁ θ₂ : ℝ) :
    u1PhaseRep q (θ₁ + θ₂) = u1PhaseRep q θ₁ * u1PhaseRep q θ₂ := by
  rw [u1PhaseRep_def, u1PhaseRep_def, u1PhaseRep_def, ← passiveOfUnitary_mul,
    Matrix.diagonal_mul_diagonal]
  congr 2
  ext k
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem isPassiveSymplecticMat_u1PhaseRep {μ : Type*} [Fintype μ] [DecidableEq μ]
    (q : μ → ℝ) (θ : ℝ) :
    IsPassiveSymplecticMat μ (u1PhaseRep q θ) := by
  refine isPassiveSymplecticMat_passiveOfUnitary ?_
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun k : μ ↦ Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I))) = fun _ ↦ 1 := by
    ext k
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  change Matrix.diagonal (fun k : μ ↦ Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I) *
    (star fun k : μ ↦ Complex.exp (((q k * θ : ℝ) : ℂ) * Complex.I)) k) = 1
  rw [Pi.star_def, h1, Matrix.diagonal_one]

/-- Single-mode squeezing matrix $\mathrm{diag}(e^r, e^{-r})$ on `Unit × Fin 2`. -/
def oneModeSqueezer (r : ℝ) : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ :=
  modeSqueezingDiag (fun _ : Unit ↦ r)

theorem oneModeSqueezer_def (r : ℝ) :
    oneModeSqueezer r = modeSqueezingDiag (fun _ : Unit ↦ r) :=
  rfl

theorem isSymplecticMat_oneModeSqueezer (r : ℝ) :
    IsSymplecticMat Unit (oneModeSqueezer r) :=
  isSymplecticMat_modeSqueezingDiag _

/-- For any nonzero squeezing parameter $r \ne 0$, the single-mode squeezer
$V_{\mathrm{1sq}}(r) = \mathrm{diag}(e^r, e^{-r})$ admits no invariant positive-definite
covariance matrix $\sigma$. -/
theorem no_posDef_invariant_of_oneModeSqueezer {r : ℝ} (hr : r ≠ 0) :
    ¬ ∃ σ : Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ,
        σ.PosDef ∧ oneModeSqueezer r * σ * (oneModeSqueezer r)ᵀ = σ := by
  rintro ⟨σ, hσ, hinv⟩
  let e0 : Unit × Fin 2 → ℝ := Pi.single ((), 0) 1
  have he0 : e0 ≠ 0 := fun h ↦ by
    have h1 := congr_fun h ((), 0)
    simp [e0] at h1
  have hdiag_pos : 0 < σ ((), 0) ((), 0) := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ).2 he0
    simpa [e0, star_trivial] using h
  rw [oneModeSqueezer_def, modeSqueezingDiag_transpose, modeSqueezingDiag_def,
    Matrix.mul_assoc] at hinv
  have hentry := congr_fun₂ hinv ((), 0) ((), 0)
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  simp only [Fin.isValue, ↓reduceIte] at hentry
  have hexp1 : Real.exp r * (σ ((), 0) ((), 0) * Real.exp r) =
      Real.exp (2 * r) * σ ((), 0) ((), 0) := by
    calc Real.exp r * (σ ((), 0) ((), 0) * Real.exp r)
        = (Real.exp r * Real.exp r) * σ ((), 0) ((), 0) := by ring
      _ = Real.exp (r + r) * σ ((), 0) ((), 0) := by rw [Real.exp_add]
      _ = Real.exp (2 * r) * σ ((), 0) ((), 0) := by ring_nf
  rw [hexp1] at hentry
  have hexp_eq_one : Real.exp (2 * r) = 1 :=
    mul_right_cancel₀ (ne_of_gt hdiag_pos) (hentry.trans (one_mul _).symm)
  have h2r : 2 * r = 0 := Real.exp_injective (hexp_eq_one.trans Real.exp_zero.symm)
  exact hr (by linarith)

/-- Noncommutative polynomial trace conservation law: for any two-variable noncommutative
polynomial $f \in \mathbb{R}\langle X_0, X_1\rangle$ and any symplectic matrix $V$ commuting with
$\Omega_\mu B$, the trace $\mathrm{tr}[f(A\Omega_\mu, \Omega_\mu B)]$ is invariant under symplectic
congruence $A \mapsto V A V^{\mathrm{T}}$. -/
theorem trace_freeAlgebra_symplectic_congr {μ : Type*} [Fintype μ] [DecidableEq μ]
    (f : FreeAlgebra ℝ (Fin 2)) (A B : Matrix (μ × Fin 2) (μ × Fin 2) ℝ)
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (hcomm : Commute V (sympForm μ * B)) :
    (FreeAlgebra.lift ℝ ![(V * A * Vᵀ) * sympForm μ, sympForm μ * B] f).trace =
      (FreeAlgebra.lift ℝ ![A * sympForm μ, sympForm μ * B] f).trace := by
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  let conjHom : Matrix (μ × Fin 2) (μ × Fin 2) ℝ →ₐ[ℝ] Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
    { toFun M := V * M * V⁻¹
      map_one' := by simp [Matrix.mul_nonsing_inv V hVdet]
      map_mul' M N := by
        calc V * (M * N) * V⁻¹
            = V * M * (V⁻¹ * V) * N * V⁻¹ := by
                rw [Matrix.nonsing_inv_mul V hVdet, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = (V * M * V⁻¹) * (V * N * V⁻¹) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' c := by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_nonsing_inv V hVdet] }
  have harg : ∀ k : Fin 2,
      ![(V * A * Vᵀ) * sympForm μ, sympForm μ * B] k =
        conjHom (![A * sympForm μ, sympForm μ * B] k) := by
    intro k
    fin_cases k
    · change (V * A * Vᵀ) * sympForm μ = V * (A * sympForm μ) * V⁻¹
      symm
      calc V * (A * sympForm μ) * V⁻¹
          = V * A * (sympForm μ * V⁻¹) := by simp only [Matrix.mul_assoc]
        _ = V * A * (Vᵀ * sympForm μ) := by rw [← hV.transpose_mul_sympForm]
        _ = (V * A * Vᵀ) * sympForm μ := by simp only [Matrix.mul_assoc]
    · change sympForm μ * B = V * (sympForm μ * B) * V⁻¹
      symm
      rw [hcomm.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
  have hhom : FreeAlgebra.lift ℝ ![(V * A * Vᵀ) * sympForm μ, sympForm μ * B] =
      conjHom.comp (FreeAlgebra.lift ℝ ![A * sympForm μ, sympForm μ * B]) := by
    apply FreeAlgebra.hom_ext
    ext k
    simp [harg k]
  rw [hhom, AlgHom.comp_apply]
  set M := FreeAlgebra.lift ℝ ![A * sympForm μ, sympForm μ * B] f
  change (V * M * V⁻¹).trace = M.trace
  rw [Matrix.trace_mul_comm (V * M) V⁻¹, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul V hVdet, Matrix.one_mul]

/-- Power-trace conservation $\mathrm{tr}[((V \sigma V^{\mathrm{T}}) Q)^k] =
\mathrm{tr}[(\sigma Q)^k]$ for every $k \in \mathbb{N}$ under any symplectic $V$ commuting with
$\Omega_\mu Q$. -/
theorem trace_pow_mul_symplectic_congr {μ : Type*} [Fintype μ] [DecidableEq μ]
    (σ Q : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (k : ℕ)
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (hcomm : Commute V (sympForm μ * Q)) :
    (((V * σ * Vᵀ) * Q) ^ k).trace = ((σ * Q) ^ k).trace := by
  let f : FreeAlgebra ℝ (Fin 2) := (-FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1) ^ k
  have heval : ∀ A : Matrix (μ × Fin 2) (μ × Fin 2) ℝ,
      FreeAlgebra.lift ℝ ![A * sympForm μ, sympForm μ * Q] f = (A * Q) ^ k := by
    intro A
    simp only [f, map_pow, map_mul, map_neg, FreeAlgebra.lift_ι_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    calc -(A * sympForm μ) * (sympForm μ * Q)
        = -(A * (sympForm μ * sympForm μ) * Q) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = A * Q := by rw [sympForm_mul_self]; simp
  rw [← heval (V * σ * Vᵀ), ← heval σ]
  exact trace_freeAlgebra_symplectic_congr f σ Q hV hcomm

/-- Group-orbit power-trace conservation
$\mathrm{tr}[((V \sigma V^{\mathrm{T}}) \Omega_\mu S)^k] = \mathrm{tr}[(\sigma \Omega_\mu S)^k]$
for every $k \in \mathbb{N}$ under any symplectic $V$ commuting with $S$. -/
theorem trace_pow_mul_sympForm_mul_symplectic_congr {μ : Type*} [Fintype μ] [DecidableEq μ]
    (σ S : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) (k : ℕ)
    {V : Matrix (μ × Fin 2) (μ × Fin 2) ℝ} (hV : IsSymplecticMat μ V)
    (hcomm : Commute V S) :
    (((V * σ * Vᵀ) * sympForm μ * S) ^ k).trace = ((σ * sympForm μ * S) ^ k).trace := by
  have hB : sympForm μ * (-sympForm μ * S) = S := by
    simp [← Matrix.mul_assoc, sympForm_mul_self]
  have hcommB : Commute V (sympForm μ * (-sympForm μ * S)) := by rwa [hB]
  let f : FreeAlgebra ℝ (Fin 2) := (FreeAlgebra.ι ℝ 0 * FreeAlgebra.ι ℝ 1) ^ k
  have heval : ∀ A : Matrix (μ × Fin 2) (μ × Fin 2) ℝ,
      FreeAlgebra.lift ℝ ![A * sympForm μ, sympForm μ * (-sympForm μ * S)] f =
        (A * sympForm μ * S) ^ k := by
    intro A
    simp only [f, map_pow, map_mul, FreeAlgebra.lift_ι_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, hB, Matrix.mul_assoc]
  rw [← heval (V * σ * Vᵀ), ← heval σ]
  exact trace_freeAlgebra_symplectic_congr f σ (-sympForm μ * S) hV hcommB

end GatesAndConservation

end QuantumInformation
