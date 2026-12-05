module

public import PaperLib.Analysis.FockSpace.WickContraction

/-!
# Polynomial–Gaussian Fock Kernel Composition Calculus and Wick Contractions

For `m ≤ n`, develops the algebraic and analytic composition calculus of polynomial-weighted model
Bargmann–Fock Schwartz kernels `Complex.modelBergmanKernel`,
`Complex.modelOrthogonalBergmanKernel`, and `Complex.modelExtensionKernel` on `Fin n → ℂ` using
`Complex.fockWickComp`.

## Main declarations

- `Complex.fockKernelComp`, `Complex.fockMixedKernelComp`, `Complex.fockExtKernelComp`,
  degree bounds, parity preservation, exact integral convolution formulas, and uniqueness
- Diagonal reductions (`Complex.fockKernelComp_eq_killNormal_diag`,
  `Complex.fockMixedKernelComp_eq_killNormalRight_diag`, `Complex.fockExtKernelComp_one_left`),
  factor-moving rules, and normal-variable decomposition formulas
- Tangential coordinate independence factorizations, odd normal vanishing, and full quadratic and
  cubic Wick contraction tables.
-/

public noncomputable section

open MeasureTheory MvPolynomial
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. Composition Operators, Degree/Parity Bounds, Integrals, and Uniqueness -/

private def fockKernP {m n : ℕ} (hm : m ≤ n) (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  if h : i.1 < m then X (.z (Fin.castLE hm ⟨i.1, h⟩)) else 0

private def fockKernQ {m n : ℕ} (hm : m ≤ n) (i : Fin n) : MvPolynomial (FockKernelVar n) ℂ :=
  if h : i.1 < m then X (.wBar (Fin.castLE hm ⟨i.1, h⟩)) else 0

/-- Bilinear polynomial kernel composition operator `\mathcal{K}_{n, m}` for
`(A₁ 𝒫_{n,m}^⊥) ∘ (A₂ 𝒫_{n,m}^⊥) = \mathcal{K}_{n,m}[A₁, A₂] 𝒫_{n,m}^⊥`. -/
def fockKernelComp {m n : ℕ} (hm : m ≤ n) :
    MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ]
      MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  fockWickComp (fockKernP hm) (fockKernQ hm)

/-- Bilinear polynomial kernel composition operator `\mathcal{K}'_{n, m}` for
`(A₁ 𝒫_n) ∘ (A₂ 𝒫_{n,m}^⊥) = \mathcal{K}'_{n,m}[A₁, A₂] 𝒫_{n,m}^⊥`. -/
def fockMixedKernelComp {m n : ℕ} (hm : m ≤ n) :
    MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ]
      MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  fockWickComp (fun i : Fin n ↦ X (.z i)) (fockKernQ hm)

/-- Bilinear polynomial kernel composition operator `\mathcal{K}''_{n, m}` for
`(A₁ 𝒫_{n,m}^⊥) ∘ ℰ_{n,m} ∘ (B₂ 𝒫_m) = \mathcal{K}''_{n,m}[A₁, B₂] ℰ_{n,m}`. -/
def fockExtKernelComp {m n : ℕ} (hm : m ≤ n) :
    MvPolynomial (FockKernelVar n) ℂ →ₗ[ℂ]
      MvPolynomial (FockKernelVar m) ℂ →ₗ[ℂ] MvPolynomial (FockKernelVar n) ℂ :=
  LinearMap.mk₂ ℂ
    (fun A₁ B₂ ↦ fockKernelComp hm A₁ (fockPolyLift hm (fockKernelComp (le_refl m) 1 B₂)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma fockKernelComp_def {m n : ℕ} (hm : m ≤ n) :
    fockKernelComp hm = fockWickComp (fockKernP hm) (fockKernQ hm) := rfl

private lemma fockMixedKernelComp_def {m n : ℕ} (hm : m ≤ n) :
    fockMixedKernelComp hm = fockWickComp (fun i : Fin n ↦ X (.z i)) (fockKernQ hm) := rfl

theorem fockExtKernelComp_def {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) (B₂ : MvPolynomial (FockKernelVar m) ℂ) :
    fockExtKernelComp hm A₁ B₂ =
      fockKernelComp hm A₁ (fockPolyLift hm (fockKernelComp (le_refl m) 1 B₂)) := by
  rw [fockExtKernelComp]; rfl

/-- Total degree bound for `fockKernelComp hm A₁ A₂`. -/
theorem totalDegree_fockKernelComp_le {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    (fockKernelComp hm A₁ A₂).totalDegree ≤ A₁.totalDegree + A₂.totalDegree :=
  totalDegree_fockWickComp_le (fun i ↦ by rw [fockKernP]; split_ifs <;> simp [totalDegree_X])
    (fun i ↦ by rw [fockKernQ]; split_ifs <;> simp [totalDegree_X]) A₁ A₂

/-- Total degree bound for `fockMixedKernelComp hm A₁ A₂`. -/
theorem totalDegree_fockMixedKernelComp_le {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    (fockMixedKernelComp hm A₁ A₂).totalDegree ≤ A₁.totalDegree + A₂.totalDegree :=
  totalDegree_fockWickComp_le (fun _ ↦ by simp [totalDegree_X])
    (fun i ↦ by rw [fockKernQ]; split_ifs <;> simp [totalDegree_X]) A₁ A₂

/-- Total degree bound for `fockExtKernelComp hm A₁ B₂`. -/
theorem totalDegree_fockExtKernelComp_le {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) (B₂ : MvPolynomial (FockKernelVar m) ℂ) :
    (fockExtKernelComp hm A₁ B₂).totalDegree ≤ A₁.totalDegree + B₂.totalDegree := by
  rw [fockExtKernelComp_def]
  refine (totalDegree_fockKernelComp_le hm _ _).trans <| add_le_add le_rfl <|
    (totalDegree_fockPolyLift_le hm _).trans ?_
  simpa only [totalDegree_one, zero_add] using totalDegree_fockKernelComp_le (le_refl m) 1 B₂

/-- Parity equivariance of `fockKernelComp` under `fockPolyNeg`. -/
theorem fockPolyNeg_fockKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    fockPolyNeg (fockKernelComp hm A₁ A₂) =
      fockKernelComp hm (fockPolyNeg A₁) (fockPolyNeg A₂) :=
  fockPolyNeg_fockWickComp (fun i ↦ by rw [fockKernP]; split_ifs <;> simp)
    (fun i ↦ by rw [fockKernQ]; split_ifs <;> simp) A₁ A₂

/-- Parity equivariance of `fockMixedKernelComp` under `fockPolyNeg`. -/
theorem fockPolyNeg_fockMixedKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) :
    fockPolyNeg (fockMixedKernelComp hm A₁ A₂) =
      fockMixedKernelComp hm (fockPolyNeg A₁) (fockPolyNeg A₂) :=
  fockPolyNeg_fockWickComp (fun _ ↦ by simp)
    (fun i ↦ by rw [fockKernQ]; split_ifs <;> simp) A₁ A₂

/-- Parity equivariance of `fockExtKernelComp` under `fockPolyNeg`. -/
theorem fockPolyNeg_fockExtKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) (B₂ : MvPolynomial (FockKernelVar m) ℂ) :
    fockPolyNeg (fockExtKernelComp hm A₁ B₂) =
      fockExtKernelComp hm (fockPolyNeg A₁) (fockPolyNeg B₂) := by
  rw [fockExtKernelComp_def, fockExtKernelComp_def, fockPolyNeg_fockKernelComp,
    fockPolyNeg_fockPolyLift, fockPolyNeg_fockKernelComp, map_one]

/-- Multiplicative parity preservation for `fockKernelComp`. -/
theorem fockKernelComp_parity {m n : ℕ} (hm : m ≤ n) {s₁ s₂ : ℂ}
    {A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ}
    (h₁ : fockPolyNeg A₁ = s₁ • A₁) (h₂ : fockPolyNeg A₂ = s₂ • A₂) :
    fockPolyNeg (fockKernelComp hm A₁ A₂) = (s₁ * s₂) • fockKernelComp hm A₁ A₂ := by
  rw [fockPolyNeg_fockKernelComp, h₁, h₂, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

/-- Multiplicative parity preservation for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_parity {m n : ℕ} (hm : m ≤ n) {s₁ s₂ : ℂ}
    {A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ}
    (h₁ : fockPolyNeg A₁ = s₁ • A₁) (h₂ : fockPolyNeg A₂ = s₂ • A₂) :
    fockPolyNeg (fockMixedKernelComp hm A₁ A₂) = (s₁ * s₂) • fockMixedKernelComp hm A₁ A₂ := by
  rw [fockPolyNeg_fockMixedKernelComp, h₁, h₂, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

/-- Multiplicative parity preservation for `fockExtKernelComp`. -/
theorem fockExtKernelComp_parity {m n : ℕ} (hm : m ≤ n) {s₁ s₂ : ℂ}
    {A₁ : MvPolynomial (FockKernelVar n) ℂ} {B₂ : MvPolynomial (FockKernelVar m) ℂ}
    (h₁ : fockPolyNeg A₁ = s₁ • A₁) (h₂ : fockPolyNeg B₂ = s₂ • B₂) :
    fockPolyNeg (fockExtKernelComp hm A₁ B₂) = (s₁ * s₂) • fockExtKernelComp hm A₁ B₂ := by
  rw [fockPolyNeg_fockExtKernelComp, h₁, h₂, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm]

private lemma sum_castLE_eq_sum_ite {m n : ℕ} (hm : m ≤ n) (f : Fin n → ℂ) :
    (∑ i : Fin m, f (Fin.castLE hm i)) = ∑ i : Fin n, if i.1 < m then f i else 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (Fin.castLE hm)
      (fun i ↦ if h : i.1 < m then ⟨i.1, h⟩ else ⟨0, Nat.pos_of_ne_zero hm0⟩)
      (fun i _ ↦ by simp [i.2]) (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ by ext; simp [i.2])
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; ext; simp [hi])
      (fun _ _ ↦ rfl)

private lemma eval_fockKernP {m n : ℕ} (hm : m ≤ n) (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockKernP hm i) z w = if i.1 < m then z i else 0 := by
  rw [fockKernP]; by_cases hi : i.1 < m <;> simp [hi]

private lemma eval_fockKernQ {m n : ℕ} (hm : m ≤ n) (i : Fin n) (z w : Fin n → ℂ) :
    evalFockPoly (fockKernQ hm i) z w = if i.1 < m then conj (w i) else 0 := by
  rw [fockKernQ]; by_cases hi : i.1 < m <;> simp [hi]

private lemma modelKernel_mul_eq {m n : ℕ} (hm : m ≤ n) (z u w : Fin n → ℂ) :
    (modelOrthogonalBergmanKernel hm z u * modelOrthogonalBergmanKernel hm u w =
      modelOrthogonalBergmanKernel hm z w *
        ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) *
          (u i - evalFockPoly (fockKernP hm i) z w) *
          (conj (u i) - evalFockPoly (fockKernQ hm i) z w))) ∧
    (modelBergmanKernel n z u * modelOrthogonalBergmanKernel hm u w =
      modelOrthogonalBergmanKernel hm z w *
        ∏ i : Fin n, Complex.exp (-(Real.pi : ℂ) * (u i - z i) *
          (conj (u i) - evalFockPoly (fockKernQ hm i) z w))) := by
  have hexp : ∀ (p : Fin n → ℂ), (∀ i, i.1 < m → p i = z i) →
      (∑ i : Fin n, -(Real.pi : ℂ) * (u i - p i) *
        (conj (u i) - if i.1 < m then conj (w i) else 0)) =
      -(Real.pi : ℂ) * ((∑ i : Fin n, (‖u i‖ ^ 2 : ℂ)) - (∑ i : Fin n, p i * conj (u i)) -
        (∑ i : Fin m, u (Fin.castLE hm i) * conj (w (Fin.castLE hm i))) +
        (∑ i : Fin m, z (Fin.castLE hm i) * conj (w (Fin.castLE hm i)))) := fun p hp ↦ by
    rw [sum_castLE_eq_sum_ite hm (fun i ↦ u i * conj (w i)),
      sum_castLE_eq_sum_ite hm (fun i ↦ z i * conj (w i)),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hn : u i * conj (u i) = (‖u i‖ ^ 2 : ℂ) := by rw [mul_comm, Complex.conj_mul']
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceIte, hp i hi]; linear_combination -(Real.pi : ℂ) * hn
    · simp only [hi, ↓reduceIte, sub_zero, add_zero]; linear_combination -(Real.pi : ℂ) * hn
  simp_rw [eval_fockKernP, eval_fockKernQ]
  constructor
  · rw [modelOrthogonalBergmanKernel_def, modelOrthogonalBergmanKernel_def,
      modelOrthogonalBergmanKernel_def, ← Complex.exp_add, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1; rw [hexp _ fun i hi ↦ by simp [hi]]
    have hzu : (∑ i : Fin n, (if i.1 < m then z i else 0) * conj (u i)) =
        ∑ i : Fin m, z (Fin.castLE hm i) * conj (u (Fin.castLE hm i)) := by
      rw [sum_castLE_eq_sum_ite hm (fun i ↦ z i * conj (u i))]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i.1 < m <;> simp [hi]
    simp only [fockTangentialProj_apply, hzu, Finset.sum_add_distrib]; ring
  · rw [modelBergmanKernel_def, modelOrthogonalBergmanKernel_def, modelOrthogonalBergmanKernel_def,
      ← Complex.exp_add, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1; rw [hexp _ fun _ _ ↦ rfl]
    simp only [fockTangentialProj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, mul_assoc]; ring

/-- Integrability of the `(A₁ 𝒫_{n,m}^⊥) ∘ (A₂ 𝒫_{n,m}^⊥)` composition integrand. -/
theorem integrable_fockKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    Integrable (fun u : Fin n → ℂ ↦
      evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
        (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) volume :=
  ((integrable_and_integral_fockWickComp (fockKernP hm) (fockKernQ hm) A₁ A₂ z w).1.const_mul
    (modelOrthogonalBergmanKernel hm z w)).congr <| ae_of_all _ fun u ↦ by
      dsimp only
      rw [mul_left_comm (modelOrthogonalBergmanKernel hm z w), ← (modelKernel_mul_eq hm z u w).1]
      ring

/-- Exact kernel composition integral
`(A₁ 𝒫_{n,m}^⊥) ∘ (A₂ 𝒫_{n,m}^⊥) = \mathcal{K}_{n,m}[A₁, A₂] 𝒫_{n,m}^⊥`. -/
theorem integral_fockKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
        (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) =
      evalFockPoly (fockKernelComp hm A₁ A₂) z w * modelOrthogonalBergmanKernel hm z w := by
  rw [mul_comm, fockKernelComp_def,
    ← (integrable_and_integral_fockWickComp (fockKernP hm) (fockKernQ hm) A₁ A₂ z w).2,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only
    rw [mul_left_comm (modelOrthogonalBergmanKernel hm z w), ← (modelKernel_mul_eq hm z u w).1]
    ring)

/-- Integrability of the `(A₁ 𝒫_n) ∘ (A₂ 𝒫_{n,m}^⊥)` composition integrand. -/
theorem integrable_fockMixedKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    Integrable (fun u : Fin n → ℂ ↦
      evalFockPoly A₁ z u * modelBergmanKernel n z u *
        (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) volume :=
  ((integrable_and_integral_fockWickComp (fun i ↦ X (.z i)) (fockKernQ hm) A₁ A₂ z w).1.const_mul
    (modelOrthogonalBergmanKernel hm z w)).congr <| ae_of_all _ fun u ↦ by
      dsimp only; simp_rw [evalFockPoly_X_z]
      rw [mul_left_comm (modelOrthogonalBergmanKernel hm z w), ← (modelKernel_mul_eq hm z u w).2]
      ring

/-- Exact kernel composition integral
`(A₁ 𝒫_n) ∘ (A₂ 𝒫_{n,m}^⊥) = \mathcal{K}'_{n,m}[A₁, A₂] 𝒫_{n,m}^⊥`. -/
theorem integral_fockMixedKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) (z w : Fin n → ℂ) :
    (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelBergmanKernel n z u *
        (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) =
      evalFockPoly (fockMixedKernelComp hm A₁ A₂) z w * modelOrthogonalBergmanKernel hm z w := by
  rw [mul_comm, fockMixedKernelComp_def,
    ← (integrable_and_integral_fockWickComp (fun i ↦ X (.z i)) (fockKernQ hm) A₁ A₂ z w).2,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; simp_rw [evalFockPoly_X_z]
    rw [mul_left_comm (modelOrthogonalBergmanKernel hm z w), ← (modelKernel_mul_eq hm z u w).2]
    ring)

/-- Integrability of the `ℰ_{n,m} ∘ (B₂ 𝒫_m)` composition integrand. -/
theorem integrable_modelExtensionKernel_comp_modelBergmanKernel {m n : ℕ} (hm : m ≤ n)
    (B₂ : MvPolynomial (FockKernelVar m) ℂ) (u : Fin n → ℂ) (wY : Fin m → ℂ) :
    Integrable (fun vY : Fin m → ℂ ↦
      modelExtensionKernel hm u vY * (evalFockPoly B₂ vY wY * modelBergmanKernel m vY wY))
      volume :=
  ((integrable_fockKernelComp (le_refl m) 1 B₂ (fockTangentialProj hm u) wY).const_mul
    (Complex.exp (-(Real.pi / 2 : ℂ) * ∑ j : Fin (n - m),
      (‖fockNormalProj hm u j‖ ^ 2 : ℂ)))).congr <| ae_of_all _ fun vY ↦ by
      dsimp only; rw [evalFockPoly_one, one_mul, modelOrthogonalBergmanKernel_self_dim,
        modelOrthogonalBergmanKernel_self_dim, modelExtensionKernel_eq_mul_modelBergmanKernel]; ring

/-- Exact kernel composition integral for `ℰ_{n,m} ∘ (B₂ 𝒫_m)`. -/
theorem integral_modelExtensionKernel_comp_modelBergmanKernel {m n : ℕ} (hm : m ≤ n)
    (B₂ : MvPolynomial (FockKernelVar m) ℂ) (u : Fin n → ℂ) (wY : Fin m → ℂ) :
    (∫ vY : Fin m → ℂ,
        modelExtensionKernel hm u vY * (evalFockPoly B₂ vY wY * modelBergmanKernel m vY wY)) =
      evalFockPoly (fockKernelComp (le_refl m) 1 B₂) (fockTangentialProj hm u) wY *
        modelOrthogonalBergmanKernel hm u (fockSubspaceIncl m n wY) := by
  have h := integral_fockKernelComp (le_refl m) 1 B₂ (fockTangentialProj hm u) wY
  simp only [evalFockPoly_one, one_mul, modelOrthogonalBergmanKernel_self_dim] at h
  rw [← modelExtensionKernel_eq_modelOrthogonalBergmanKernel,
    modelExtensionKernel_eq_mul_modelBergmanKernel, mul_left_comm, ← h, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun vY ↦ by
    dsimp only; rw [modelExtensionKernel_eq_mul_modelBergmanKernel]; ring)

/-- Integrability of the `(A₁ 𝒫_{n,m}^⊥) ∘ ℰ_{n,m} ∘ (B₂ 𝒫_m)` outer composition integrand. -/
theorem integrable_fockExtKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) (B₂ : MvPolynomial (FockKernelVar m) ℂ)
    (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    Integrable (fun u : Fin n → ℂ ↦
      evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
        (∫ vY : Fin m → ℂ, modelExtensionKernel hm u vY *
          (evalFockPoly B₂ vY wY * modelBergmanKernel m vY wY))) volume :=
  (integrable_fockKernelComp hm A₁ (fockPolyLift hm (fockKernelComp (le_refl m) 1 B₂))
    z (fockSubspaceIncl m n wY)).congr <| ae_of_all _ fun u ↦ by
      dsimp only; rw [integral_modelExtensionKernel_comp_modelBergmanKernel,
        evalFockPoly_fockPolyLift, fockTangentialProj_fockSubspaceIncl]

/-- Exact kernel composition integral
`(A₁ 𝒫_{n,m}^⊥) ∘ ℰ_{n,m} ∘ (B₂ 𝒫_m) = \mathcal{K}''_{n,m}[A₁, B₂] ℰ_{n,m}`. -/
theorem integral_fockExtKernelComp {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) (B₂ : MvPolynomial (FockKernelVar m) ℂ)
    (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
        (∫ vY : Fin m → ℂ, modelExtensionKernel hm u vY *
          (evalFockPoly B₂ vY wY * modelBergmanKernel m vY wY))) =
      evalFockPoly (fockExtKernelComp hm A₁ B₂) z (fockSubspaceIncl m n wY) *
        modelExtensionKernel hm z wY := by
  simp_rw [integral_modelExtensionKernel_comp_modelBergmanKernel]
  rw [modelExtensionKernel_eq_modelOrthogonalBergmanKernel, fockExtKernelComp_def,
    ← integral_fockKernelComp]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [evalFockPoly_fockPolyLift, fockTangentialProj_fockSubspaceIncl])

/-- Uniqueness of `\mathcal{K}_{n, m}[A₁, A₂]` as a polynomial on `ℂ^n × ℂ^n`. -/
theorem fockKernelComp_unique {m n : ℕ} (hm : m ≤ n)
    {A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ}
    (hP : ∀ z w : Fin n → ℂ,
      (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
          (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) =
        evalFockPoly P z w * modelOrthogonalBergmanKernel hm z w) :
    P = fockKernelComp hm A₁ A₂ :=
  evalFockPoly_eq_iff.mp fun z w ↦
    mul_right_cancel₀ (show modelOrthogonalBergmanKernel hm z w ≠ 0 from Complex.exp_ne_zero _)
      ((hP z w).symm.trans (integral_fockKernelComp hm A₁ A₂ z w))

/-- Uniqueness of `\mathcal{K}'_{n, m}[A₁, A₂]` as a polynomial on `ℂ^n × ℂ^n`. -/
theorem fockMixedKernelComp_unique {m n : ℕ} (hm : m ≤ n)
    {A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ}
    (hP : ∀ z w : Fin n → ℂ,
      (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelBergmanKernel n z u *
          (evalFockPoly A₂ u w * modelOrthogonalBergmanKernel hm u w)) =
        evalFockPoly P z w * modelOrthogonalBergmanKernel hm z w) :
    P = fockMixedKernelComp hm A₁ A₂ :=
  evalFockPoly_eq_iff.mp fun z w ↦
    mul_right_cancel₀ (show modelOrthogonalBergmanKernel hm z w ≠ 0 from Complex.exp_ne_zero _)
      ((hP z w).symm.trans (integral_fockMixedKernelComp hm A₁ A₂ z w))

/-- Uniqueness of `\mathcal{K}''_{n, m}[A₁, B₂]` among polynomials independent of right normal
variables. -/
theorem fockExtKernelComp_unique {m n : ℕ} (hm : m ≤ n)
    {A₁ P : MvPolynomial (FockKernelVar n) ℂ} {B₂ : MvPolynomial (FockKernelVar m) ℂ}
    (hright : fockPolyKillNormalRight m P = P)
    (hP : ∀ (z : Fin n → ℂ) (wY : Fin m → ℂ),
      (∫ u : Fin n → ℂ, evalFockPoly A₁ z u * modelOrthogonalBergmanKernel hm z u *
          (∫ vY : Fin m → ℂ, modelExtensionKernel hm u vY *
            (evalFockPoly B₂ vY wY * modelBergmanKernel m vY wY))) =
        evalFockPoly P z (fockSubspaceIncl m n wY) * modelExtensionKernel hm z wY) :
    P = fockExtKernelComp hm A₁ B₂ := by
  refine evalFockPoly_eq_iff.mp fun z w ↦ ?_
  have h1 := mul_right_cancel₀
    (show modelExtensionKernel hm z (fockTangentialProj hm w) ≠ 0 from Complex.exp_ne_zero _)
    ((hP z (fockTangentialProj hm w)).symm.trans
      (integral_fockExtKernelComp hm A₁ B₂ z (fockTangentialProj hm w)))
  have hincl : evalFockPoly (fockExtKernelComp hm A₁ B₂) z w =
      evalFockPoly (fockExtKernelComp hm A₁ B₂) z
        (fockSubspaceIncl m n (fockTangentialProj hm w)) := by
    rw [fockExtKernelComp_def, fockKernelComp_def,
      ← (integrable_and_integral_fockWickComp (fockKernP hm) (fockKernQ hm) _ _ z w).2,
      ← (integrable_and_integral_fockWickComp (fockKernP hm) (fockKernQ hm) _ _ z _).2]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [evalFockPoly_fockPolyLift, fockTangentialProj_fockSubspaceIncl]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eval_fockKernP, eval_fockKernQ, fockSubspaceIncl_apply]
    by_cases hi : i.1 < m <;> simp [hi]
  rw [← hright, evalFockPoly_fockPolyKillNormalRight hm, h1, ← hincl]

/-! ### 2. Reduction Formulas, Factor-Moving Rules, and Full Wick Contraction Table -/

/-- At `m = n`, `fockKernelComp` and `fockMixedKernelComp` coincide. -/
theorem fockKernelComp_self_eq_fockMixedKernelComp_self (n : ℕ) :
    fockKernelComp (le_refl n) = fockMixedKernelComp (le_refl n) := by
  refine LinearMap.ext fun A₁ ↦ LinearMap.ext fun A₂ ↦ evalFockPoly_eq_iff.mp fun z w ↦ ?_
  have h1 := integral_fockKernelComp (le_refl n) A₁ A₂ z w
  have h2 := integral_fockMixedKernelComp (le_refl n) A₁ A₂ z w
  simp only [modelOrthogonalBergmanKernel_self_dim] at h1 h2
  exact mul_right_cancel₀ (show modelBergmanKernel n z w ≠ 0 from Complex.exp_ne_zero _)
    (h1.symm.trans h2)

/-- Simplification `\mathcal{K}''_{n, m}[1, B_2] = \iota_{m, n}(\mathcal{K}_{m, m}[1, B_2])`. -/
theorem fockExtKernelComp_one_left {m n : ℕ} (hm : m ≤ n)
    (B₂ : MvPolynomial (FockKernelVar m) ℂ) :
    fockExtKernelComp hm 1 B₂ = fockPolyLift hm (fockKernelComp (le_refl m) 1 B₂) := by
  have hno : ∀ j : Fin m, .zBar j ∉ (fockKernelComp (le_refl m) 1 B₂).vars := fun j hj ↦ by
    rw [B₂.as_sum, map_sum] at hj
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
    rw [fockKernelComp_def, fockWickComp_one_monomial] at hd
    rcases Finset.mem_union.mp (vars_mul _ _ hd) with h1 | hZ
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hC | hW
      · rw [vars_C] at hC; simp at hC
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (vars_prod _ hW)
        rcases Finset.mem_union.mp (vars_mul _ _ hi) with h2 | h3
        · have := vars_pow _ _ h2; simp at this
        · have := vars_pow _ _ h3; simp at this
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (vars_prod _ hZ)
      exact notMem_vars_wickPoly1D (by simp [fockKernP]) (by simp [fockKernQ]) _ _ hi
  set P := fockPolyLift hm (fockKernelComp (le_refl m) 1 B₂)
  have hP : ∀ i : Fin n, .zBar i ∉ P.vars ∧ (m ≤ i.1 → .z i ∉ P.vars) := fun i ↦ by
    refine ⟨fun h ↦ ?_, fun hi h ↦ ?_⟩
    · obtain ⟨v, hv, hveq⟩ := mem_vars_rename _ _ h
      cases v with | zBar j => exact hno j hv | _ => simp at hveq
    · obtain ⟨v, hv, hveq⟩ := mem_vars_rename _ _ h
      cases v with
      | z j =>
        have h1 := congrArg Fin.val (FockKernelVar.z.inj hveq)
        have := j.2; simp at h1; omega
      | _ => simp at hveq
  rw [fockExtKernelComp_def]; change fockKernelComp hm 1 P = P
  rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hzb : ∀ i : Fin n, e (.zBar i) = 0 := fun i ↦ by
    by_contra h
    exact (hP i).1 ((mem_vars_iff_mem_support _).mpr ⟨e, he, Finsupp.mem_support_iff.mpr h⟩)
  have hzn : ∀ i : Fin n, ¬ i.1 < m → e (.z i) = 0 := fun i hi ↦ by
    by_contra h
    exact (hP i).2 (not_lt.mp hi)
      ((mem_vars_iff_mem_support _).mpr ⟨e, he, Finsupp.mem_support_iff.mpr h⟩)
  rw [fockKernelComp_def, fockWickComp_one_monomial]
  refine evalFockPoly_eq_iff.mp fun x y ↦ ?_
  rw [evalFockPoly_monomial_split]
  have hwick : ∀ i : Fin n, evalFockPoly (wickPoly1D (fockKernP hm i) (fockKernQ hm i)
      (e (.z i)) 0) x y = x i ^ e (.z i) := fun i ↦ by
    rw [wickPoly1D_def, fockKernP]
    simp only [Nat.min_zero, zero_add, Finset.sum_range_one, Nat.factorial_zero,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, map_one, one_mul, Nat.sub_zero]
    by_cases hi : i.1 < m <;> simp [hi, hzn i]
  simp only [hzb, pow_zero, mul_one, evalFockPoly_mul, evalFockPoly_C, evalFockPoly_prod,
    evalFockPoly_pow, evalFockPoly_X_w, evalFockPoly_X_wBar, hwick]; ring

/-- Reduction of `fockKernelComp` to `n = m` for normal-independent inputs. -/
theorem fockKernelComp_eq_killNormal_diag {m n : ℕ} (hm : m ≤ n)
    {A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ}
    (h₁ : fockPolyKillNormalLeft m A₁ = A₁) (h₂ : fockPolyKillNormalRight m A₂ = A₂) :
    fockKernelComp hm A₁ A₂ =
      fockPolyKillNormalLeft m (fockPolyKillNormalRight m (fockKernelComp (le_refl n) A₁ A₂)) := by
  refine evalFockPoly_eq_iff.mp fun z w ↦ ?_
  rw [evalFockPoly_fockPolyKillNormalLeft hm, evalFockPoly_fockPolyKillNormalRight hm,
    fockKernelComp_def, fockKernelComp_def,
    ← (integrable_and_integral_fockWickComp (fockKernP hm) (fockKernQ hm) A₁ A₂ z w).2,
    ← (integrable_and_integral_fockWickComp (fockKernP (le_refl n)) (fockKernQ (le_refl n))
      A₁ A₂ _ _).2]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hA₁ : evalFockPoly A₁ z u =
      evalFockPoly A₁ (fockSubspaceIncl m n (fockTangentialProj hm z)) u := by
    conv_lhs => rw [← h₁]; rw [evalFockPoly_fockPolyKillNormalLeft hm]
  have hA₂ : evalFockPoly A₂ u w =
      evalFockPoly A₂ u (fockSubspaceIncl m n (fockTangentialProj hm w)) := by
    conv_lhs => rw [← h₂]; rw [evalFockPoly_fockPolyKillNormalRight hm]
  rw [hA₁, hA₂]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [eval_fockKernP, eval_fockKernQ, i.2, ↓reduceIte, fockSubspaceIncl_apply]
  by_cases hi : i.1 < m <;> simp [hi]

/-- Reduction of `fockMixedKernelComp` to `n = m` when `A₂` is right-normal-independent. -/
theorem fockMixedKernelComp_eq_killNormalRight_diag {m n : ℕ} (hm : m ≤ n)
    (A₁ : MvPolynomial (FockKernelVar n) ℂ) {A₂ : MvPolynomial (FockKernelVar n) ℂ}
    (h₂ : fockPolyKillNormalRight m A₂ = A₂) :
    fockMixedKernelComp hm A₁ A₂ =
      fockPolyKillNormalRight m (fockKernelComp (le_refl n) A₁ A₂) := by
  refine evalFockPoly_eq_iff.mp fun z w ↦ ?_
  rw [evalFockPoly_fockPolyKillNormalRight hm, fockMixedKernelComp_def, fockKernelComp_def,
    ← (integrable_and_integral_fockWickComp (fun i ↦ X (.z i)) (fockKernQ hm) A₁ A₂ z w).2,
    ← (integrable_and_integral_fockWickComp (fockKernP (le_refl n)) (fockKernQ (le_refl n))
      A₁ A₂ z _).2]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hA₂ : evalFockPoly A₂ u w =
      evalFockPoly A₂ u (fockSubspaceIncl m n (fockTangentialProj hm w)) := by
    conv_lhs => rw [← h₂]; rw [evalFockPoly_fockPolyKillNormalRight hm]
  rw [hA₂]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [evalFockPoly_X_z, eval_fockKernP, eval_fockKernQ, i.2, ↓reduceIte,
    fockSubspaceIncl_apply]
  by_cases hi : i.1 < m <;> simp [hi]

/-- Moving a `(z, conj z)`-only factor across `fockKernelComp` via `fockPolySwap`. -/
theorem fockKernelComp_mul_swap_left {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockKernelComp hm (A₁ * fockPolySwap P) A₂ = fockKernelComp hm A₁ (P * A₂) :=
  fockWickComp_mul_swap_left _ _ A₁ A₂ P hP

/-- Pulling a `(z, conj z)`-only factor out on the left of `fockKernelComp`. -/
theorem fockKernelComp_mul_left {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockKernelComp hm (P * A₁) A₂ = P * fockKernelComp hm A₁ A₂ :=
  fockWickComp_mul_left _ _ A₁ A₂ P hP

/-- Pulling a `(w, conj w)`-only factor out on the right of `fockKernelComp`. -/
theorem fockKernelComp_mul_right {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ Q : MvPolynomial (FockKernelVar n) ℂ)
    (hQ : ∀ i : Fin n, .z i ∉ Q.vars ∧ .zBar i ∉ Q.vars) :
    fockKernelComp hm A₁ (A₂ * Q) = fockKernelComp hm A₁ A₂ * Q :=
  fockWickComp_mul_right _ _ A₁ A₂ Q hQ

/-- Moving a `(z, conj z)`-only factor across `fockMixedKernelComp` via `fockPolySwap`. -/
theorem fockMixedKernelComp_mul_swap_left {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockMixedKernelComp hm (A₁ * fockPolySwap P) A₂ = fockMixedKernelComp hm A₁ (P * A₂) :=
  fockWickComp_mul_swap_left _ _ A₁ A₂ P hP

/-- Pulling a `(z, conj z)`-only factor out on the left of `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_mul_left {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ P : MvPolynomial (FockKernelVar n) ℂ)
    (hP : ∀ i : Fin n, .w i ∉ P.vars ∧ .wBar i ∉ P.vars) :
    fockMixedKernelComp hm (P * A₁) A₂ = P * fockMixedKernelComp hm A₁ A₂ :=
  fockWickComp_mul_left _ _ A₁ A₂ P hP

/-- Pulling a `(w, conj w)`-only factor out on the right of `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_mul_right {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ Q : MvPolynomial (FockKernelVar n) ℂ)
    (hQ : ∀ i : Fin n, .z i ∉ Q.vars ∧ .zBar i ∉ Q.vars) :
    fockMixedKernelComp hm A₁ (A₂ * Q) = fockMixedKernelComp hm A₁ A₂ * Q :=
  fockWickComp_mul_right _ _ A₁ A₂ Q hQ

/-- General normal-variable decomposition reduction for `fockKernelComp`. -/
theorem fockKernelComp_eq_sum_normal_diag {m n : ℕ} (hm : m ≤ n) {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (N₁ B₁ : ι₁ → MvPolynomial (FockKernelVar n) ℂ)
    (N₂ B₂ : ι₂ → MvPolynomial (FockKernelVar n) ℂ)
    (hN₁ : ∀ α ∈ s₁, ∀ i : Fin n, .w i ∉ (N₁ α).vars ∧ .wBar i ∉ (N₁ α).vars)
    (hN₂ : ∀ α' ∈ s₂, ∀ i : Fin n, .z i ∉ (N₂ α').vars ∧ .zBar i ∉ (N₂ α').vars)
    (hB₁ : ∀ α ∈ s₁, fockPolyKillNormalLeft m (B₁ α) = B₁ α)
    (hB₂ : ∀ α' ∈ s₂, fockPolyKillNormalRight m (B₂ α') = B₂ α') :
    fockKernelComp hm (∑ α ∈ s₁, N₁ α * B₁ α) (∑ α' ∈ s₂, B₂ α' * N₂ α') =
      ∑ α ∈ s₁, ∑ α' ∈ s₂, N₁ α * N₂ α' *
        fockPolyKillNormalLeft m (fockPolyKillNormalRight m
          (fockKernelComp (le_refl n) (B₁ α) (B₂ α'))) := by
  rw [map_sum (fockKernelComp hm), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α hα ↦ by
    rw [map_sum]; refine Finset.sum_congr rfl fun α' hα' ↦ by
      rw [fockKernelComp_mul_left hm _ _ _ (hN₁ α hα),
        fockKernelComp_mul_right hm _ _ _ (hN₂ α' hα'),
        fockKernelComp_eq_killNormal_diag hm (hB₁ α hα) (hB₂ α' hα')]; ring

/-- General normal-variable decomposition reduction for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_eq_sum_normal_diag {m n : ℕ} (hm : m ≤ n) {ι₂ : Type*}
    (s₂ : Finset ι₂) (A₁ : MvPolynomial (FockKernelVar n) ℂ)
    (N₂ B₂ : ι₂ → MvPolynomial (FockKernelVar n) ℂ)
    (hN₂ : ∀ α' ∈ s₂, ∀ i : Fin n, .z i ∉ (N₂ α').vars ∧ .zBar i ∉ (N₂ α').vars)
    (hB₂ : ∀ α' ∈ s₂, fockPolyKillNormalRight m (B₂ α') = B₂ α') :
    fockMixedKernelComp hm A₁ (∑ α' ∈ s₂, B₂ α' * N₂ α') =
      ∑ α' ∈ s₂, N₂ α' *
        fockPolyKillNormalRight m (fockKernelComp (le_refl n) A₁ (B₂ α')) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun α' hα' ↦ by
    rw [fockMixedKernelComp_mul_right hm _ _ _ (hN₂ α' hα'),
      fockMixedKernelComp_eq_killNormalRight_diag hm A₁ (hB₂ α' hα'), mul_comm]

/-- Tangential holomorphic coordinate factorization `fockKernelComp hm 1 (P * z_i)`. -/
theorem fockKernelComp_one_mul_X_z {m n : ℕ} (hm : m ≤ n) (P : MvPolynomial (FockKernelVar n) ℂ)
    {i : Fin n} (hi : i.1 < m) (hP : .z i ∉ P.vars ∧ .zBar i ∉ P.vars) :
    fockKernelComp hm 1 (P * X (.z i)) = fockKernelComp hm 1 P * X (.z i) := by
  simpa [fockKernelComp_def, fockKernP, hi] using
    (fockWickComp_mul_X_indep (fockKernP hm) (fockKernQ hm) 1 P i (by simp) hP).1

/-- Tangential antiholomorphic coordinate factorization `fockKernelComp hm 1 (P * conj z_i)`. -/
theorem fockKernelComp_one_mul_X_zBar {m n : ℕ} (hm : m ≤ n) (P : MvPolynomial (FockKernelVar n) ℂ)
    {i : Fin n} (hi : i.1 < m) (hP : .z i ∉ P.vars ∧ .zBar i ∉ P.vars) :
    fockKernelComp hm 1 (P * X (.zBar i)) = fockKernelComp hm 1 P * X (.wBar i) := by
  simpa [fockKernelComp_def, fockKernQ, hi] using
    (fockWickComp_mul_X_indep (fockKernP hm) (fockKernQ hm) 1 P i (by simp) hP).2

/-- Vanishing of `fockKernelComp` when a normal holomorphic coordinate `z_k` (`m ≤ k`) sits in an
otherwise `k`-independent factor. -/
theorem fockKernelComp_mul_X_z_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm A₁ (X (.z k) * A₂) = 0 := by
  rw [mul_comm]; simpa [fockKernelComp_def, fockKernP, not_lt.mpr hk] using
    (fockWickComp_mul_X_indep (fockKernP hm) (fockKernQ hm) A₁ A₂ k h₁ h₂).1

/-- Vanishing of `fockKernelComp` when a normal antiholomorphic coordinate `conj z_k` (`m ≤ k`)
sits in an otherwise `k`-independent factor. -/
theorem fockKernelComp_mul_X_zBar_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm A₁ (X (.zBar k) * A₂) = 0 := by
  rw [mul_comm]; simpa [fockKernelComp_def, fockKernQ, not_lt.mpr hk] using
    (fockWickComp_mul_X_indep (fockKernP hm) (fockKernQ hm) A₁ A₂ k h₁ h₂).2

/-- Vanishing of `fockKernelComp` for a normal `w_k` factor on the left. -/
theorem fockKernelComp_mul_X_w_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm (A₁ * X (.w k)) A₂ = 0 := by
  rw [← fockPolySwap_X_z, fockKernelComp_mul_swap_left hm A₁ A₂ (X (.z k)) (by simp)]
  exact fockKernelComp_mul_X_z_normal hm A₁ A₂ hk h₁ h₂

/-- Vanishing of `fockKernelComp` for a normal `conj w_k` factor on the left. -/
theorem fockKernelComp_mul_X_wBar_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm (A₁ * X (.wBar k)) A₂ = 0 := by
  rw [← fockPolySwap_X_zBar, fockKernelComp_mul_swap_left hm A₁ A₂ (X (.zBar k)) (by simp)]
  exact fockKernelComp_mul_X_zBar_normal hm A₁ A₂ hk h₁ h₂

/-- Vanishing of `fockKernelComp` for a real normal coordinate `Re z_k` (`m ≤ k`). -/
theorem fockKernelComp_mul_fockPolyReZ_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm A₁ (fockPolyReZ k * A₂) = 0 := by
  rw [fockPolyReZ_def, mul_assoc, add_mul, mul_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
    map_smul, map_smul, fockKernelComp_mul_X_z_normal hm A₁ A₂ hk h₁ h₂,
    fockKernelComp_mul_X_zBar_normal hm A₁ A₂ hk h₁ h₂, smul_zero, add_zero]

/-- Vanishing of `fockKernelComp` for a real normal coordinate `Im z_k` (`m ≤ k`). -/
theorem fockKernelComp_mul_fockPolyImZ_normal {m n : ℕ} (hm : m ≤ n)
    (A₁ A₂ : MvPolynomial (FockKernelVar n) ℂ) {k : Fin n} (hk : m ≤ k.1)
    (h₁ : .w k ∉ A₁.vars ∧ .wBar k ∉ A₁.vars) (h₂ : .z k ∉ A₂.vars ∧ .zBar k ∉ A₂.vars) :
    fockKernelComp hm A₁ (fockPolyImZ k * A₂) = 0 := by
  rw [fockPolyImZ_def, mul_assoc, sub_mul, mul_sub, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul,
    map_smul, map_smul, fockKernelComp_mul_X_z_normal hm A₁ A₂ hk h₁ h₂,
    fockKernelComp_mul_X_zBar_normal hm A₁ A₂ hk h₁ h₂, smul_zero, sub_zero]

/-- Coordinate factorization `fockMixedKernelComp hm 1 (P * z_j)` for any coordinate `j`. -/
theorem fockMixedKernelComp_one_mul_X_z_normal {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar n) ℂ) {j : Fin n} (hP : .z j ∉ P.vars ∧ .zBar j ∉ P.vars) :
    fockMixedKernelComp hm 1 (P * X (.z j)) = fockMixedKernelComp hm 1 P * X (.z j) :=
  (fockWickComp_mul_X_indep (fun i ↦ X (.z i)) (fockKernQ hm) 1 P j (by simp) hP).1

/-- Vanishing of `fockMixedKernelComp hm 1 (P * conj z_j)` for normal `j` (`m ≤ j`). -/
theorem fockMixedKernelComp_one_mul_X_zBar_normal {m n : ℕ} (hm : m ≤ n)
    (P : MvPolynomial (FockKernelVar n) ℂ) {j : Fin n} (hj : m ≤ j.1)
    (hP : .z j ∉ P.vars ∧ .zBar j ∉ P.vars) :
    fockMixedKernelComp hm 1 (P * X (.zBar j)) = 0 := by
  simpa [fockMixedKernelComp_def, fockKernQ, not_lt.mpr hj] using
    (fockWickComp_mul_X_indep (fun i ↦ X (.z i)) (fockKernQ hm) 1 P j (by simp) hP).2

@[simp] theorem fockKernelComp_one_one {m n : ℕ} (hm : m ≤ n) :
    fockKernelComp hm 1 1 = 1 := fockWickComp_one_one _ _

@[simp] theorem fockMixedKernelComp_one_one {m n : ℕ} (hm : m ≤ n) :
    fockMixedKernelComp hm 1 1 = 1 := fockWickComp_one_one _ _

/-- Linear tangential contraction `fockKernelComp hm 1 (X (.z i)) = X (.z i)` for `i < m`. -/
theorem fockKernelComp_one_X_z {m n : ℕ} (hm : m ≤ n) {i : Fin n} (hi : i.1 < m) :
    fockKernelComp hm 1 (X (.z i)) = X (.z i) := by
  simpa [fockKernelComp_def, fockKernP, hi] using
    fockWickComp_one_X_z (fockKernP hm) (fockKernQ hm) i

/-- Linear tangential contraction `fockKernelComp hm 1 (X (.zBar i)) = X (.wBar i)` for `i < m`. -/
theorem fockKernelComp_one_X_zBar {m n : ℕ} (hm : m ≤ n) {i : Fin n} (hi : i.1 < m) :
    fockKernelComp hm 1 (X (.zBar i)) = X (.wBar i) := by
  simpa [fockKernelComp_def, fockKernQ, hi] using
    fockWickComp_one_X_zBar (fockKernP hm) (fockKernQ hm) i

/-- Tangential quadratic holomorphic Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_z_mul_X_z {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : j.1 < m) :
    fockKernelComp hm 1 (X (.z i) * X (.z j)) = X (.z i) * X (.z j) := by
  simpa [fockKernelComp_def, fockKernP, hi, hj] using
    fockWickComp_one_X_z_mul_X_z (fockKernP hm) (fockKernQ hm) i j

/-- Tangential quadratic mixed Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_z_mul_X_zBar {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : j.1 < m) :
    fockKernelComp hm 1 (X (.z i) * X (.zBar j)) =
      (if i = j then C (Real.pi : ℂ)⁻¹ else 0) + X (.z i) * X (.wBar j) := by
  simpa [fockKernelComp_def, fockKernP, fockKernQ, hi, hj] using
    fockWickComp_one_X_z_mul_X_zBar (fockKernP hm) (fockKernQ hm) i j

/-- Tangential quadratic antiholomorphic Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_zBar_mul_X_zBar {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : j.1 < m) :
    fockKernelComp hm 1 (X (.zBar i) * X (.zBar j)) = X (.wBar i) * X (.wBar j) := by
  simpa [fockKernelComp_def, fockKernQ, hi, hj] using
    fockWickComp_one_X_zBar_mul_X_zBar (fockKernP hm) (fockKernQ hm) i j

/-- Normal quadratic holomorphic Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_z_mul_X_z_normal {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : m ≤ i.1) (hj : m ≤ j.1) : fockKernelComp hm 1 (X (.z i) * X (.z j)) = 0 := by
  simpa [fockKernelComp_def, fockKernP, not_lt.mpr hi, not_lt.mpr hj] using
    fockWickComp_one_X_z_mul_X_z (fockKernP hm) (fockKernQ hm) i j

/-- Normal quadratic mixed Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_z_mul_X_zBar_normal {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : m ≤ i.1) (hj : m ≤ j.1) :
    fockKernelComp hm 1 (X (.z i) * X (.zBar j)) = if i = j then C (Real.pi : ℂ)⁻¹ else 0 := by
  simpa [fockKernelComp_def, fockKernP, fockKernQ, not_lt.mpr hi, not_lt.mpr hj] using
    fockWickComp_one_X_z_mul_X_zBar (fockKernP hm) (fockKernQ hm) i j

/-- Normal quadratic antiholomorphic Wick contraction for `fockKernelComp`. -/
theorem fockKernelComp_one_X_zBar_mul_X_zBar_normal {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : m ≤ i.1) (hj : m ≤ j.1) : fockKernelComp hm 1 (X (.zBar i) * X (.zBar j)) = 0 := by
  simpa [fockKernelComp_def, fockKernQ, not_lt.mpr hi, not_lt.mpr hj] using
    fockWickComp_one_X_zBar_mul_X_zBar (fockKernP hm) (fockKernQ hm) i j

/-- Quadratic holomorphic Wick contraction for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_one_X_z_mul_X_z {m n : ℕ} (hm : m ≤ n) (i j : Fin n) :
    fockMixedKernelComp hm 1 (X (.z i) * X (.z j)) = X (.z i) * X (.z j) :=
  fockWickComp_one_X_z_mul_X_z _ _ i j

/-- Tangential quadratic mixed Wick contraction for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_one_X_z_mul_X_zBar {m n : ℕ} (hm : m ≤ n) {i j : Fin n} (hj : j.1 < m) :
    fockMixedKernelComp hm 1 (X (.z i) * X (.zBar j)) =
      (if i = j then C (Real.pi : ℂ)⁻¹ else 0) + X (.z i) * X (.wBar j) := by
  simpa [fockMixedKernelComp_def, fockKernQ, hj] using
    fockWickComp_one_X_z_mul_X_zBar (fun k ↦ X (.z k)) (fockKernQ hm) i j

/-- Tangential quadratic antiholomorphic Wick contraction for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_one_X_zBar_mul_X_zBar {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : j.1 < m) :
    fockMixedKernelComp hm 1 (X (.zBar i) * X (.zBar j)) = X (.wBar i) * X (.wBar j) := by
  simpa [fockMixedKernelComp_def, fockKernQ, hi, hj] using
    fockWickComp_one_X_zBar_mul_X_zBar (fun k ↦ X (.z k)) (fockKernQ hm) i j

/-- Mixed tangential–normal contraction `fockMixedKernelComp hm 1 (X (.z i) * X (.zBar j)) = 0`. -/
theorem fockMixedKernelComp_one_X_z_mul_X_zBar_mixed {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : m ≤ j.1) : fockMixedKernelComp hm 1 (X (.z i) * X (.zBar j)) = 0 := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  simpa [fockMixedKernelComp_def, fockKernQ, hij, not_lt.mpr hj] using
    fockWickComp_one_X_z_mul_X_zBar (fun k ↦ X (.z k)) (fockKernQ hm) i j

/-- Mixed antiholomorphic vanishing for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_one_X_zBar_mul_X_zBar_mixed {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hj : m ≤ j.1) : fockMixedKernelComp hm 1 (X (.zBar i) * X (.zBar j)) = 0 := by
  simpa [fockMixedKernelComp_def, fockKernQ, not_lt.mpr hj] using
    fockWickComp_one_X_zBar_mul_X_zBar (fun k ↦ X (.z k)) (fockKernQ hm) i j

/-- Mixed tangential–normal contraction `fockMixedKernelComp hm 1 (X (.zBar i) * X (.z j))`. -/
theorem fockMixedKernelComp_one_X_zBar_mul_X_z_mixed {m n : ℕ} (hm : m ≤ n) {i j : Fin n}
    (hi : i.1 < m) (hj : m ≤ j.1) :
    fockMixedKernelComp hm 1 (X (.zBar i) * X (.z j)) = X (.z j) * X (.wBar i) := by
  have hji : j ≠ i := fun h ↦ by subst h; omega
  rw [mul_comm]; simpa [fockMixedKernelComp_def, fockKernQ, hji, hi] using
    fockWickComp_one_X_z_mul_X_zBar (fun k ↦ X (.z k)) (fockKernQ hm) j i

/-- Normal quadratic mixed Wick contraction for `fockMixedKernelComp`. -/
theorem fockMixedKernelComp_one_X_z_mul_X_zBar_normal {m n : ℕ} (hm : m ≤ n) {j k : Fin n}
    (hk : m ≤ k.1) :
    fockMixedKernelComp hm 1 (X (.z j) * X (.zBar k)) = if j = k then C (Real.pi : ℂ)⁻¹ else 0 := by
  simpa [fockMixedKernelComp_def, fockKernQ, not_lt.mpr hk] using
    fockWickComp_one_X_z_mul_X_zBar (fun r ↦ X (.z r)) (fockKernQ hm) j k

/-- Tangential quadratic holomorphic Wick contraction for `fockExtKernelComp`. -/
theorem fockExtKernelComp_one_X_z_mul_X_z {m n : ℕ} (hm : m ≤ n) (i j : Fin m) :
    fockExtKernelComp hm 1 (X (.z i) * X (.z j)) =
      X (.z (Fin.castLE hm i)) * X (.z (Fin.castLE hm j)) := by
  rw [fockExtKernelComp_one_left, fockKernelComp_one_X_z_mul_X_z (le_refl m) i.2 j.2, map_mul,
    fockPolyLift_X_z, fockPolyLift_X_z]

/-- Tangential quadratic mixed Wick contraction for `fockExtKernelComp`. -/
theorem fockExtKernelComp_one_X_z_mul_X_zBar {m n : ℕ} (hm : m ≤ n) (i j : Fin m) :
    fockExtKernelComp hm 1 (X (.z i) * X (.zBar j)) =
      (if i = j then C (Real.pi : ℂ)⁻¹ else 0) +
        X (.z (Fin.castLE hm i)) * X (.wBar (Fin.castLE hm j)) := by
  rw [fockExtKernelComp_one_left, fockKernelComp_one_X_z_mul_X_zBar (le_refl m) i.2 j.2, map_add,
    map_mul, fockPolyLift_X_z, fockPolyLift_X_wBar]; by_cases hij : i = j <;> simp [hij]

/-- Tangential quadratic antiholomorphic Wick contraction for `fockExtKernelComp`. -/
theorem fockExtKernelComp_one_X_zBar_mul_X_zBar {m n : ℕ} (hm : m ≤ n) (i j : Fin m) :
    fockExtKernelComp hm 1 (X (.zBar i) * X (.zBar j)) =
      X (.wBar (Fin.castLE hm i)) * X (.wBar (Fin.castLE hm j)) := by
  rw [fockExtKernelComp_one_left, fockKernelComp_one_X_zBar_mul_X_zBar (le_refl m) i.2 j.2,
    map_mul, fockPolyLift_X_wBar, fockPolyLift_X_wBar]

/-! ### 3. Cubic Tangential–Normal Contraction Identities -/

private lemma notMem_vars_mul_sub_X {n : ℕ} {v u₁ u₂ v₁ v₂ : FockKernelVar n}
    (h1 : v ≠ u₁) (h2 : v ≠ u₂) (h3 : v ≠ v₁) (h4 : v ≠ v₂) :
    v ∉ ((X u₁ - X u₂) * (X v₁ - X v₂) : MvPolynomial (FockKernelVar n) ℂ).vars := fun h ↦ by
  have hsub : ∀ a b : FockKernelVar n, v ≠ a → v ≠ b →
      v ∉ (X a - X b : MvPolynomial (FockKernelVar n) ℂ).vars := fun a b ha hb hv ↦ by
    rw [sub_eq_add_neg, neg_eq_neg_one_mul,
      show (-1 : MvPolynomial (FockKernelVar n) ℂ) = C (-1) by simp] at hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h' | h'
    · exact ha (by simpa using h')
    · rw [vars_C_mul (-1) (by norm_num)] at h'; exact hb (by simpa using h')
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
  · exact hsub u₁ u₂ h1 h2 h'
  · exact hsub v₁ v₂ h3 h4 h'

/-- Vanishing cubic tangential–normal contraction `(w_i - z_i)(w_{i'} - z_{i'}) conj w_k` for
`fockMixedKernelComp`. -/
theorem fockMixedKernelComp_sub_z_mul_wBar_one {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) (hk : m ≤ k.1) :
    fockMixedKernelComp hm ((X (.w i) - X (.z i)) * (X (.w i') - X (.z i')) * X (.wBar k)) 1 =
      0 := by
  have hki : k ≠ i := fun h ↦ by subst h; omega
  have hki' : k ≠ i' := fun h ↦ by subst h; omega
  rw [← fockPolySwap_X_zBar, fockMixedKernelComp_mul_swap_left hm _ 1 (X (.zBar k)) (by simp),
    mul_one]
  simpa [fockMixedKernelComp_def, fockKernQ, not_lt.mpr hk] using
    (fockWickComp_mul_X_indep (fun r ↦ X (.z r)) (fockKernQ hm)
      ((X (.w i) - X (.z i)) * (X (.w i') - X (.z i'))) 1 k
      ⟨notMem_vars_mul_sub_X (by simp [hki]) (by simp) (by simp [hki']) (by simp),
       notMem_vars_mul_sub_X (by simp) (by simp) (by simp) (by simp)⟩ (by simp)).2

/-- Reproducing cubic contraction `(conj w_i - conj z_i)(conj w_{i'} - conj z_{i'}) z_k` for
`fockMixedKernelComp`. -/
theorem fockMixedKernelComp_sub_zBar_mul_z_one {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) :
    fockMixedKernelComp hm ((X (.wBar i) - X (.zBar i)) * (X (.wBar i') - X (.zBar i')) * X (.z k))
        1 =
      (X (.wBar i) - X (.zBar i)) * (X (.wBar i') - X (.zBar i')) * X (.z k) := by
  rw [mul_comm _ (X (.z k) : MvPolynomial (FockKernelVar n) ℂ),
    fockMixedKernelComp_mul_left hm _ 1 (X (.z k)) (by simp),
    fockMixedKernelComp_def, fockWickComp_sub_zBar_one _ _ (by simp [fockKernQ, hi])
      (by simp [fockKernQ, hi']), mul_comm]

/-- Vanishing cubic tangential–normal contraction `(w_i - z_i)(w_{i'} - z_{i'}) conj w_k` for
`fockKernelComp`. -/
theorem fockKernelComp_sub_z_mul_wBar_one {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) (hk : m ≤ k.1) :
    fockKernelComp hm ((X (.w i) - X (.z i)) * (X (.w i') - X (.z i')) * X (.wBar k)) 1 = 0 := by
  have hki : k ≠ i := fun h ↦ by subst h; omega
  have hki' : k ≠ i' := fun h ↦ by subst h; omega
  exact fockKernelComp_mul_X_wBar_normal hm _ 1 hk
    ⟨notMem_vars_mul_sub_X (by simp [hki]) (by simp) (by simp [hki']) (by simp),
     notMem_vars_mul_sub_X (by simp) (by simp) (by simp) (by simp)⟩ (by simp)

/-- Reproducing cubic contraction `(conj w_i - conj z_i)(conj w_{i'} - conj z_{i'}) z_k` for
`fockKernelComp`. -/
theorem fockKernelComp_sub_zBar_mul_z_one {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) :
    fockKernelComp hm ((X (.wBar i) - X (.zBar i)) * (X (.wBar i') - X (.zBar i')) * X (.z k)) 1 =
      (X (.wBar i) - X (.zBar i)) * (X (.wBar i') - X (.zBar i')) * X (.z k) := by
  rw [mul_comm _ (X (.z k) : MvPolynomial (FockKernelVar n) ℂ),
    fockKernelComp_mul_left hm _ 1 (X (.z k)) (by simp),
    fockKernelComp_def, fockWickComp_sub_zBar_one _ _ (by simp [fockKernQ, hi])
      (by simp [fockKernQ, hi']), mul_comm]

/-- Vanishing cubic contraction `(z_i - w_i)(z_{i'} - w_{i'}) z_k` on the right for
`fockKernelComp`. -/
theorem fockKernelComp_one_sub_z_mul_z {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) (hk : m ≤ k.1) :
    fockKernelComp hm 1 ((X (.z i) - X (.w i)) * (X (.z i') - X (.w i')) * X (.z k)) = 0 := by
  have hki : k ≠ i := fun h ↦ by subst h; omega
  have hki' : k ≠ i' := fun h ↦ by subst h; omega
  rw [mul_comm _ (X (.z k) : MvPolynomial (FockKernelVar n) ℂ)]
  exact fockKernelComp_mul_X_z_normal hm 1 _ hk (by simp)
    ⟨notMem_vars_mul_sub_X (by simp [hki]) (by simp) (by simp [hki']) (by simp),
     notMem_vars_mul_sub_X (by simp) (by simp) (by simp) (by simp)⟩

/-- Vanishing cubic contraction `(conj z_i - conj w_i)(conj z_{i'} - conj w_{i'}) z_k` on the
right for `fockKernelComp`. -/
theorem fockKernelComp_one_sub_zBar_mul_z {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) (hk : m ≤ k.1) :
    fockKernelComp hm 1 ((X (.zBar i) - X (.wBar i)) * (X (.zBar i') - X (.wBar i')) * X (.z k)) =
      0 := by
  have hki : k ≠ i := fun h ↦ by subst h; omega
  have hki' : k ≠ i' := fun h ↦ by subst h; omega
  rw [mul_comm _ (X (.z k) : MvPolynomial (FockKernelVar n) ℂ)]
  exact fockKernelComp_mul_X_z_normal hm 1 _ hk (by simp)
    ⟨notMem_vars_mul_sub_X (by simp) (by simp) (by simp) (by simp),
     notMem_vars_mul_sub_X (by simp [hki]) (by simp) (by simp [hki']) (by simp)⟩

/-- Reproducing cubic contraction `(z_i - w_i)(z_{i'} - w_{i'}) conj w_k` on the right for
`fockKernelComp`. -/
theorem fockKernelComp_one_sub_z_mul_wBar {m n : ℕ} (hm : m ≤ n) {i i' k : Fin n}
    (hi : i.1 < m) (hi' : i'.1 < m) :
    fockKernelComp hm 1 ((X (.z i) - X (.w i)) * (X (.z i') - X (.w i')) * X (.wBar k)) =
      (X (.z i) - X (.w i)) * (X (.z i') - X (.w i')) * X (.wBar k) := by
  rw [fockKernelComp_mul_right hm 1 _ (X (.wBar k)) (by simp)]; congr 1
  have hexp : ((X (.z i) - X (.w i)) * (X (.z i') - X (.w i')) :
      MvPolynomial (FockKernelVar n) ℂ) =
      X (.z i) * X (.z i') - X (.z i) * X (.w i') - X (.z i') * X (.w i) +
      1 * X (.w i) * X (.w i') := by ring
  have hlast : fockKernelComp hm 1 (1 * X (.w i) * X (.w i')) = X (.w i) * X (.w i') := by
    rw [fockKernelComp_mul_right hm 1 _ (X (.w i')) (by simp),
      fockKernelComp_mul_right hm 1 1 (X (.w i)) (by simp), fockKernelComp_one_one hm, one_mul]
  conv_lhs => rw [hexp]
  rw [map_add, map_sub, map_sub, hlast, fockKernelComp_one_X_z_mul_X_z hm hi hi',
    fockKernelComp_mul_right hm 1 (X (.z i)) (X (.w i')) (by simp), fockKernelComp_one_X_z hm hi,
    fockKernelComp_mul_right hm 1 (X (.z i')) (X (.w i)) (by simp),
    fockKernelComp_one_X_z hm hi']; ring

end Complex
