module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two-Mode Fermionic Bogoliubov Transformations

Scalar dispersion $\varepsilon_k(g) = \sqrt{1 + g^2 + 2g\cos k}$ and Bogoliubov rotation
coefficients $u_k(g), v_k(g)$, abstract two-mode canonical anticommutation relations (CAR) on a
complex inner product space $H$, quasiparticle operators $\gamma_\pm, \gamma_\pm^\dagger$, exact
diagonalization and variational lower bound for the quadratic mode-pair Hamiltonian $H_k(g)$,
ground-state eigenstate and norm preservation of the Bogoliubov pair operator, and concrete
non-vacuity witnesses on $\mathbb{R}$ and `QubitSpace 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace QuantumInformation

open scoped InnerProductSpace

/-! ### Scalar dispersion and Bogoliubov rotation coefficients -/

/-- Bogoliubov dispersion $\varepsilon_k(g) = \sqrt{1 + g^2 + 2 g \cos k}$. -/
noncomputable def bogoliubovDispersion (k g : ℝ) : ℝ :=
  Real.sqrt (1 + g ^ 2 + 2 * g * Real.cos k)

/-- Definitional unfolding of `bogoliubovDispersion`. -/
lemma bogoliubovDispersion_def (k g : ℝ) :
    bogoliubovDispersion k g = Real.sqrt (1 + g ^ 2 + 2 * g * Real.cos k) := by rfl

/-- Bogoliubov cosine coefficient
$u_k(g) = \sqrt{(\varepsilon_k(g) - (g + \cos k)) / (2 \varepsilon_k(g))}$. -/
noncomputable def bogoliubovU (k g : ℝ) : ℝ :=
  Real.sqrt ((bogoliubovDispersion k g - (g + Real.cos k)) / (2 * bogoliubovDispersion k g))

/-- Definitional unfolding of `bogoliubovU`. -/
lemma bogoliubovU_def (k g : ℝ) :
    bogoliubovU k g =
      Real.sqrt ((bogoliubovDispersion k g - (g + Real.cos k)) /
        (2 * bogoliubovDispersion k g)) := by rfl

/-- Bogoliubov sine coefficient
$v_k(g) = -\sqrt{(\varepsilon_k(g) + (g + \cos k)) / (2 \varepsilon_k(g))}$. -/
noncomputable def bogoliubovV (k g : ℝ) : ℝ :=
  -Real.sqrt ((bogoliubovDispersion k g + (g + Real.cos k)) / (2 * bogoliubovDispersion k g))

/-- Definitional unfolding of `bogoliubovV`. -/
lemma bogoliubovV_def (k g : ℝ) :
    bogoliubovV k g =
      -Real.sqrt ((bogoliubovDispersion k g + (g + Real.cos k)) /
        (2 * bogoliubovDispersion k g)) := by rfl

private lemma one_add_sq_add_two_mul_cos_eq (k g : ℝ) :
    1 + g ^ 2 + 2 * g * Real.cos k = (g + Real.cos k) ^ 2 + Real.sin k ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq k, sq (g + Real.cos k)]

/-- The squared Bogoliubov dispersion satisfies
$\varepsilon_k(g)^2 = (g + \cos k)^2 + \sin^2 k$. -/
theorem bogoliubovDispersion_sq (k g : ℝ) :
    bogoliubovDispersion k g ^ 2 = (g + Real.cos k) ^ 2 + Real.sin k ^ 2 := by
  rw [bogoliubovDispersion_def, one_add_sq_add_two_mul_cos_eq]
  exact Real.sq_sqrt (by positivity)

/-- Whenever $\sin k > 0$, the Bogoliubov dispersion $\varepsilon_k(g)$ is strictly positive. -/
theorem bogoliubovDispersion_pos {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    0 < bogoliubovDispersion k g := by
  rw [bogoliubovDispersion_def, one_add_sq_add_two_mul_cos_eq]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Whenever $\sin k > 0$, $|g + \cos k| < \varepsilon_k(g)$ for every $g \in \mathbb{R}$. -/
theorem abs_lt_bogoliubovDispersion {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    |g + Real.cos k| < bogoliubovDispersion k g := by
  have hpos := bogoliubovDispersion_pos hk g
  have hsq : |g + Real.cos k| ^ 2 < bogoliubovDispersion k g ^ 2 := by
    rw [sq_abs, bogoliubovDispersion_sq]; linarith [sq_pos_of_pos hk]
  nlinarith [abs_nonneg (g + Real.cos k)]

private lemma bogoliubovDispersion_sub_pos {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    0 < bogoliubovDispersion k g - (g + Real.cos k) := by
  linarith [(abs_lt.mp (abs_lt_bogoliubovDispersion hk g)).2]

private lemma bogoliubovDispersion_add_pos {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    0 < bogoliubovDispersion k g + (g + Real.cos k) := by
  linarith [(abs_lt.mp (abs_lt_bogoliubovDispersion hk g)).1]

private lemma bogoliubovU_sq {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    bogoliubovU k g ^ 2 =
      (bogoliubovDispersion k g - (g + Real.cos k)) / (2 * bogoliubovDispersion k g) := by
  rw [bogoliubovU_def]
  exact Real.sq_sqrt (div_nonneg (bogoliubovDispersion_sub_pos hk g).le
    (by linarith [bogoliubovDispersion_pos hk g]))

private lemma bogoliubovV_sq {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    bogoliubovV k g ^ 2 =
      (bogoliubovDispersion k g + (g + Real.cos k)) / (2 * bogoliubovDispersion k g) := by
  rw [bogoliubovV_def, neg_sq]
  exact Real.sq_sqrt (div_nonneg (bogoliubovDispersion_add_pos hk g).le
    (by linarith [bogoliubovDispersion_pos hk g]))

/-- Normalization identity $u_k(g)^2 + v_k(g)^2 = 1$ whenever $\sin k > 0$. -/
theorem bogoliubovU_sq_add_bogoliubovV_sq {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    bogoliubovU k g ^ 2 + bogoliubovV k g ^ 2 = 1 := by
  rw [bogoliubovU_sq hk g, bogoliubovV_sq hk g]
  have hne : bogoliubovDispersion k g ≠ 0 := (bogoliubovDispersion_pos hk g).ne'
  field_simp [hne]; ring

/-- Difference-of-squares identity $u_k(g)^2 - v_k(g)^2 = -(g + \cos k) / \varepsilon_k(g)$
whenever $\sin k > 0$. -/
theorem bogoliubovU_sq_sub_bogoliubovV_sq {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    bogoliubovU k g ^ 2 - bogoliubovV k g ^ 2 = -(g + Real.cos k) / bogoliubovDispersion k g := by
  rw [bogoliubovU_sq hk g, bogoliubovV_sq hk g]
  have hne : bogoliubovDispersion k g ≠ 0 := (bogoliubovDispersion_pos hk g).ne'
  field_simp [hne]; ring

/-- Double-angle identity $2 u_k(g) v_k(g) = -\sin k / \varepsilon_k(g)$ whenever $\sin k > 0$. -/
theorem two_mul_bogoliubovU_mul_bogoliubovV {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    2 * bogoliubovU k g * bogoliubovV k g = -Real.sin k / bogoliubovDispersion k g := by
  have hE := bogoliubovDispersion_pos hk g
  have hne : bogoliubovDispersion k g ≠ 0 := hE.ne'
  have hsub : 0 ≤ (bogoliubovDispersion k g - (g + Real.cos k)) /
      (2 * bogoliubovDispersion k g) :=
    div_nonneg (bogoliubovDispersion_sub_pos hk g).le (by positivity)
  have hprod :
      ((bogoliubovDispersion k g - (g + Real.cos k)) / (2 * bogoliubovDispersion k g)) *
        ((bogoliubovDispersion k g + (g + Real.cos k)) / (2 * bogoliubovDispersion k g)) =
        (Real.sin k / (2 * bogoliubovDispersion k g)) ^ 2 := by
    have hsq := bogoliubovDispersion_sq k g
    field_simp [hne]; nlinarith
  rw [bogoliubovU_def, bogoliubovV_def, mul_neg, mul_assoc 2, ← Real.sqrt_mul hsub, hprod,
    Real.sqrt_sq (div_nonneg hk.le (by positivity))]
  field_simp [hne]

/-- For fixed $k$ with $\sin k > 0$, $g \mapsto \varepsilon_k(g)$ is differentiable on
$\mathbb{R}$. -/
theorem differentiable_bogoliubovDispersion {k : ℝ} (hk : 0 < Real.sin k) :
    Differentiable ℝ (bogoliubovDispersion k) := by
  intro g
  have hfun : bogoliubovDispersion k = fun x ↦ Real.sqrt (1 + x ^ 2 + 2 * x * Real.cos k) :=
    funext (bogoliubovDispersion_def k)
  rw [hfun]
  have hbase : DifferentiableAt ℝ (fun x : ℝ ↦ 1 + x ^ 2 + 2 * x * Real.cos k) g := by fun_prop
  exact hbase.sqrt (by rw [one_add_sq_add_two_mul_cos_eq]; positivity)

/-- For fixed $k$ with $\sin k > 0$, $g \mapsto u_k(g)$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_bogoliubovU {k : ℝ} (hk : 0 < Real.sin k) :
    Differentiable ℝ (bogoliubovU k) := by
  intro g
  rw [funext (bogoliubovU_def k)]
  have hE := differentiable_bogoliubovDispersion hk g
  have hden_ne : 2 * bogoliubovDispersion k g ≠ 0 := by linarith [bogoliubovDispersion_pos hk g]
  have hnum : DifferentiableAt ℝ (fun x : ℝ ↦ bogoliubovDispersion k x - (x + Real.cos k)) g :=
    hE.sub (differentiableAt_id.add (differentiableAt_const (Real.cos k)))
  have hden : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * bogoliubovDispersion k x) g :=
    (differentiableAt_const (2 : ℝ)).mul hE
  exact (hnum.div hden hden_ne).sqrt (div_ne_zero (bogoliubovDispersion_sub_pos hk g).ne' hden_ne)

/-- For fixed $k$ with $\sin k > 0$, $g \mapsto v_k(g)$ is differentiable on $\mathbb{R}$. -/
theorem differentiable_bogoliubovV {k : ℝ} (hk : 0 < Real.sin k) :
    Differentiable ℝ (bogoliubovV k) := by
  intro g
  rw [funext (bogoliubovV_def k)]
  have hE := differentiable_bogoliubovDispersion hk g
  have hden_ne : 2 * bogoliubovDispersion k g ≠ 0 := by linarith [bogoliubovDispersion_pos hk g]
  have hnum : DifferentiableAt ℝ (fun x : ℝ ↦ bogoliubovDispersion k x + (x + Real.cos k)) g :=
    hE.add (differentiableAt_id.add (differentiableAt_const (Real.cos k)))
  have hden : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * bogoliubovDispersion k x) g :=
    (differentiableAt_const (2 : ℝ)).mul hE
  exact ((hnum.div hden hden_ne).sqrt
    (div_ne_zero (bogoliubovDispersion_add_pos hk g).ne' hden_ne)).neg

/-! ### Abstract two-mode CAR and Bogoliubov quasiparticle algebra -/

section TwoModeCAR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Abstract two-mode fermionic canonical anticommutation relations (CAR) for annihilation
operators $(d_+, d_-)$ and creation operators $(d_+^\dagger, d_-^\dagger)$ on $H$. -/
structure IsTwoModeCAR (dP dM dPDag dMDag : H →ₗ[ℂ] H) : Prop where
  /-- $d_+^\dagger$ is the formal adjoint of $d_+$. -/
  inner_dPDag_left : ∀ x y : H, ⟪dPDag x, y⟫_ℂ = ⟪x, dP y⟫_ℂ
  /-- $d_-^\dagger$ is the formal adjoint of $d_-$. -/
  inner_dMDag_left : ∀ x y : H, ⟪dMDag x, y⟫_ℂ = ⟪x, dM y⟫_ℂ
  /-- Nilpotency $d_+^2 = 0$. -/
  dP_comp_self : dP ∘ₗ dP = 0
  /-- Nilpotency $d_-^2 = 0$. -/
  dM_comp_self : dM ∘ₗ dM = 0
  /-- Nilpotency $(d_+^\dagger)^2 = 0$. -/
  dPDag_comp_self : dPDag ∘ₗ dPDag = 0
  /-- Nilpotency $(d_-^\dagger)^2 = 0$. -/
  dMDag_comp_self : dMDag ∘ₗ dMDag = 0
  /-- Anticommutation $\{d_+, d_-\} = 0$. -/
  anticomm_dP_dM : anticommutatorOp dP dM = 0
  /-- Anticommutation $\{d_+^\dagger, d_-^\dagger\} = 0$. -/
  anticomm_dPDag_dMDag : anticommutatorOp dPDag dMDag = 0
  /-- Anticommutation $\{d_+, d_-^\dagger\} = 0$. -/
  anticomm_dP_dMDag : anticommutatorOp dP dMDag = 0
  /-- Anticommutation $\{d_-, d_+^\dagger\} = 0$. -/
  anticomm_dM_dPDag : anticommutatorOp dM dPDag = 0
  /-- Canonical anticommutation relation $\{d_+, d_+^\dagger\} = \mathrm{id}_H$. -/
  anticomm_dP_dPDag : anticommutatorOp dP dPDag = LinearMap.id
  /-- Canonical anticommutation relation $\{d_-, d_-^\dagger\} = \mathrm{id}_H$. -/
  anticomm_dM_dMDag : anticommutatorOp dM dMDag = LinearMap.id

/-- The plus-mode Bogoliubov annihilation operator $\gamma_+ = u\, d_+ + i v\, d_-^\dagger$. -/
noncomputable def bogoliubovGammaPlus (u v : ℝ) (dP dMDag : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (u : ℂ) • dP + (Complex.I * (v : ℂ)) • dMDag

/-- Definitional unfolding of `bogoliubovGammaPlus`. -/
lemma bogoliubovGammaPlus_def (u v : ℝ) (dP dMDag : H →ₗ[ℂ] H) :
    bogoliubovGammaPlus u v dP dMDag = (u : ℂ) • dP + (Complex.I * (v : ℂ)) • dMDag := by rfl

/-- Pointwise evaluation of `bogoliubovGammaPlus`. -/
@[simp, grind =]
lemma bogoliubovGammaPlus_apply (u v : ℝ) (dP dMDag : H →ₗ[ℂ] H) (x : H) :
    bogoliubovGammaPlus u v dP dMDag x =
      (u : ℂ) • dP x + (Complex.I * (v : ℂ)) • dMDag x := by rfl

/-- The minus-mode Bogoliubov annihilation operator $\gamma_- = u\, d_- - i v\, d_+^\dagger$. -/
noncomputable def bogoliubovGammaMinus (u v : ℝ) (dM dPDag : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (u : ℂ) • dM - (Complex.I * (v : ℂ)) • dPDag

/-- Definitional unfolding of `bogoliubovGammaMinus`. -/
lemma bogoliubovGammaMinus_def (u v : ℝ) (dM dPDag : H →ₗ[ℂ] H) :
    bogoliubovGammaMinus u v dM dPDag = (u : ℂ) • dM - (Complex.I * (v : ℂ)) • dPDag := by rfl

/-- Pointwise evaluation of `bogoliubovGammaMinus`. -/
@[simp, grind =]
lemma bogoliubovGammaMinus_apply (u v : ℝ) (dM dPDag : H →ₗ[ℂ] H) (x : H) :
    bogoliubovGammaMinus u v dM dPDag x =
      (u : ℂ) • dM x - (Complex.I * (v : ℂ)) • dPDag x := by rfl

/-- The plus-mode Bogoliubov creation operator $\gamma_+^\dagger = u\, d_+^\dagger - i v\, d_-$. -/
noncomputable def bogoliubovGammaPlusDag (u v : ℝ) (dPDag dM : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (u : ℂ) • dPDag - (Complex.I * (v : ℂ)) • dM

/-- Definitional unfolding of `bogoliubovGammaPlusDag`. -/
lemma bogoliubovGammaPlusDag_def (u v : ℝ) (dPDag dM : H →ₗ[ℂ] H) :
    bogoliubovGammaPlusDag u v dPDag dM =
      (u : ℂ) • dPDag - (Complex.I * (v : ℂ)) • dM := by rfl

/-- Pointwise evaluation of `bogoliubovGammaPlusDag`. -/
@[simp, grind =]
lemma bogoliubovGammaPlusDag_apply (u v : ℝ) (dPDag dM : H →ₗ[ℂ] H) (x : H) :
    bogoliubovGammaPlusDag u v dPDag dM x =
      (u : ℂ) • dPDag x - (Complex.I * (v : ℂ)) • dM x := by rfl

/-- The minus-mode Bogoliubov creation operator $\gamma_-^\dagger = u\, d_-^\dagger + i v\, d_+$. -/
noncomputable def bogoliubovGammaMinusDag (u v : ℝ) (dMDag dP : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (u : ℂ) • dMDag + (Complex.I * (v : ℂ)) • dP

/-- Definitional unfolding of `bogoliubovGammaMinusDag`. -/
lemma bogoliubovGammaMinusDag_def (u v : ℝ) (dMDag dP : H →ₗ[ℂ] H) :
    bogoliubovGammaMinusDag u v dMDag dP =
      (u : ℂ) • dMDag + (Complex.I * (v : ℂ)) • dP := by rfl

/-- Pointwise evaluation of `bogoliubovGammaMinusDag`. -/
@[simp, grind =]
lemma bogoliubovGammaMinusDag_apply (u v : ℝ) (dMDag dP : H →ₗ[ℂ] H) (x : H) :
    bogoliubovGammaMinusDag u v dMDag dP x =
      (u : ℂ) • dMDag x + (Complex.I * (v : ℂ)) • dP x := by rfl

/-- The Bogoliubov pair creation operator $u\,\mathrm{id}_H - i v\, d_+^\dagger d_-^\dagger$. -/
noncomputable def bogoliubovPairOp (u v : ℝ) (dPDag dMDag : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (u : ℂ) • LinearMap.id - (Complex.I * (v : ℂ)) • (dPDag ∘ₗ dMDag)

/-- Definitional unfolding of `bogoliubovPairOp`. -/
lemma bogoliubovPairOp_def (u v : ℝ) (dPDag dMDag : H →ₗ[ℂ] H) :
    bogoliubovPairOp u v dPDag dMDag =
      (u : ℂ) • LinearMap.id - (Complex.I * (v : ℂ)) • (dPDag ∘ₗ dMDag) := by rfl

/-- Pointwise evaluation of `bogoliubovPairOp`. -/
@[simp, grind =]
lemma bogoliubovPairOp_apply (u v : ℝ) (dPDag dMDag : H →ₗ[ℂ] H) (x : H) :
    bogoliubovPairOp u v dPDag dMDag x =
      (u : ℂ) • x - (Complex.I * (v : ℂ)) • dPDag (dMDag x) := by rfl

/-- The quadratic fermionic mode-pair Hamiltonian
$H_k(g) = -2(g + \cos k)(d_+^\dagger d_+ + d_-^\dagger d_- - \mathrm{id}_H)
- 2 i \sin k \, d_+^\dagger d_-^\dagger + 2 i \sin k \, d_- d_+$. -/
noncomputable def bogoliubovModeHamiltonian (k g : ℝ) (dP dM dPDag dMDag : H →ₗ[ℂ] H) :
    H →ₗ[ℂ] H :=
  ((-2 * (g + Real.cos k) : ℝ) : ℂ) • (dPDag ∘ₗ dP + dMDag ∘ₗ dM - LinearMap.id) -
    (2 * Complex.I * (Real.sin k : ℂ)) • (dPDag ∘ₗ dMDag) +
    (2 * Complex.I * (Real.sin k : ℂ)) • (dM ∘ₗ dP)

/-- Definitional unfolding of `bogoliubovModeHamiltonian`. -/
lemma bogoliubovModeHamiltonian_def (k g : ℝ) (dP dM dPDag dMDag : H →ₗ[ℂ] H) :
    bogoliubovModeHamiltonian k g dP dM dPDag dMDag =
      ((-2 * (g + Real.cos k) : ℝ) : ℂ) • (dPDag ∘ₗ dP + dMDag ∘ₗ dM - LinearMap.id) -
        (2 * Complex.I * (Real.sin k : ℂ)) • (dPDag ∘ₗ dMDag) +
        (2 * Complex.I * (Real.sin k : ℂ)) • (dM ∘ₗ dP) := by rfl

/-- Pointwise evaluation of `bogoliubovModeHamiltonian`. -/
@[simp, grind =]
lemma bogoliubovModeHamiltonian_apply (k g : ℝ) (dP dM dPDag dMDag : H →ₗ[ℂ] H) (x : H) :
    bogoliubovModeHamiltonian k g dP dM dPDag dMDag x =
      ((-2 * (g + Real.cos k) : ℝ) : ℂ) • (dPDag (dP x) + dMDag (dM x) - x) -
        (2 * Complex.I * (Real.sin k : ℂ)) • dPDag (dMDag x) +
        (2 * Complex.I * (Real.sin k : ℂ)) • dM (dP x) := by rfl

private lemma inner_dP_left {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (x y : H) : ⟪dP x, y⟫_ℂ = ⟪x, dPDag y⟫_ℂ := by
  rw [← inner_conj_symm, ← hCAR.inner_dPDag_left, inner_conj_symm]

private lemma inner_dM_left {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (x y : H) : ⟪dM x, y⟫_ℂ = ⟪x, dMDag y⟫_ℂ := by
  rw [← inner_conj_symm, ← hCAR.inner_dMDag_left, inner_conj_symm]

/-- Under the two-mode CAR, $\gamma_+^\dagger$ is the formal adjoint of $\gamma_+$. -/
theorem inner_bogoliubovGammaPlusDag_left {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (u v : ℝ) (x y : H) :
    ⟪bogoliubovGammaPlusDag u v dPDag dM x, y⟫_ℂ =
      ⟪x, bogoliubovGammaPlus u v dP dMDag y⟫_ℂ := by
  simp only [bogoliubovGammaPlusDag_apply, bogoliubovGammaPlus_apply,
    inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [hCAR.inner_dPDag_left, inner_dM_left hCAR]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_neg_eq_add]

/-- Under the two-mode CAR, $\gamma_-^\dagger$ is the formal adjoint of $\gamma_-$. -/
theorem inner_bogoliubovGammaMinusDag_left {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (u v : ℝ) (x y : H) :
    ⟪bogoliubovGammaMinusDag u v dMDag dP x, y⟫_ℂ =
      ⟪x, bogoliubovGammaMinus u v dM dPDag y⟫_ℂ := by
  simp only [bogoliubovGammaMinusDag_apply, bogoliubovGammaMinus_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [hCAR.inner_dMDag_left, inner_dP_left hCAR]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]

private lemma bogoliubov_number_sum_expand {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (u v : ℝ) :
    bogoliubovGammaPlusDag u v dPDag dM ∘ₗ bogoliubovGammaPlus u v dP dMDag +
      bogoliubovGammaMinusDag u v dMDag dP ∘ₗ bogoliubovGammaMinus u v dM dPDag =
      ((u ^ 2 - v ^ 2 : ℝ) : ℂ) • (dPDag ∘ₗ dP + dMDag ∘ₗ dM) +
        ((2 * v ^ 2 : ℝ) : ℂ) • LinearMap.id +
        (Complex.I * ((2 * u * v : ℝ) : ℂ)) • (dPDag ∘ₗ dMDag) -
        (Complex.I * ((2 * u * v : ℝ) : ℂ)) • (dM ∘ₗ dP) := by
  ext x
  have h1 : dP (dM x) = -dM (dP x) :=
    eq_neg_of_add_eq_zero_left (by simpa using LinearMap.congr_fun hCAR.anticomm_dP_dM x)
  have h2 : dMDag (dPDag x) = -dPDag (dMDag x) :=
    eq_neg_of_add_eq_zero_right (by simpa using LinearMap.congr_fun hCAR.anticomm_dPDag_dMDag x)
  have h3 : dP (dPDag x) = x - dPDag (dP x) :=
    eq_sub_of_add_eq (by simpa using LinearMap.congr_fun hCAR.anticomm_dP_dPDag x)
  have h4 : dM (dMDag x) = x - dMDag (dM x) :=
    eq_sub_of_add_eq (by simpa using LinearMap.congr_fun hCAR.anticomm_dM_dMDag x)
  have hIv : (Complex.I * (v : ℂ)) * (Complex.I * (v : ℂ)) = -((v : ℂ) ^ 2) := by
    linear_combination (v : ℂ) ^ 2 * Complex.I_mul_I
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, bogoliubovGammaPlusDag_apply, bogoliubovGammaPlus_apply,
    bogoliubovGammaMinusDag_apply, bogoliubovGammaMinus_apply, map_add, map_sub, map_smul,
    h1, h2, h3, h4, smul_add, smul_sub, smul_neg, smul_smul, hIv]
  push_cast; module

/-- Exact Bogoliubov diagonalization of the quadratic mode-pair Hamiltonian:
$H_k(g) = -2\varepsilon_k(g)\,\mathrm{id}_H + 2\varepsilon_k(g)(\gamma_+^\dagger \gamma_+ +
\gamma_-^\dagger \gamma_-)$ whenever $\sin k > 0$. -/
theorem bogoliubovModeHamiltonian_eq_quasiparticle {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) :
    bogoliubovModeHamiltonian k g dP dM dPDag dMDag =
      ((-2 * bogoliubovDispersion k g : ℝ) : ℂ) • LinearMap.id +
        ((2 * bogoliubovDispersion k g : ℝ) : ℂ) •
          (bogoliubovGammaPlusDag (bogoliubovU k g) (bogoliubovV k g) dPDag dM ∘ₗ
              bogoliubovGammaPlus (bogoliubovU k g) (bogoliubovV k g) dP dMDag +
            bogoliubovGammaMinusDag (bogoliubovU k g) (bogoliubovV k g) dMDag dP ∘ₗ
              bogoliubovGammaMinus (bogoliubovU k g) (bogoliubovV k g) dM dPDag) := by
  rw [bogoliubov_number_sum_expand hCAR]
  have hEne : bogoliubovDispersion k g ≠ 0 := (bogoliubovDispersion_pos hk g).ne'
  have hc1 : 2 * bogoliubovDispersion k g * (bogoliubovU k g ^ 2 - bogoliubovV k g ^ 2) =
      -2 * (g + Real.cos k) := by
    rw [bogoliubovU_sq_sub_bogoliubovV_sq hk g]; field_simp [hEne]
  have hc2 : -2 * (g + Real.cos k) = -(-2 * bogoliubovDispersion k g +
      2 * bogoliubovDispersion k g * (2 * bogoliubovV k g ^ 2)) := by
    linear_combination -hc1 + 2 * bogoliubovDispersion k g * bogoliubovU_sq_add_bogoliubovV_sq hk g
  have hc3 : 2 * bogoliubovDispersion k g * (2 * bogoliubovU k g * bogoliubovV k g) =
      -2 * Real.sin k := by
    rw [two_mul_bogoliubovU_mul_bogoliubovV hk g]; field_simp [hEne]
  have hc1C : ((2 * bogoliubovDispersion k g : ℝ) : ℂ) *
      ((bogoliubovU k g ^ 2 - bogoliubovV k g ^ 2 : ℝ) : ℂ) =
      ((-2 * (g + Real.cos k) : ℝ) : ℂ) := by exact_mod_cast hc1
  have hc2C : ((-2 * (g + Real.cos k) : ℝ) : ℂ) =
      -(((-2 * bogoliubovDispersion k g : ℝ) : ℂ) +
        ((2 * bogoliubovDispersion k g : ℝ) : ℂ) * ((2 * bogoliubovV k g ^ 2 : ℝ) : ℂ)) := by
    exact_mod_cast hc2
  have hc3C : ((2 * bogoliubovDispersion k g : ℝ) : ℂ) *
      (Complex.I * ((2 * bogoliubovU k g * bogoliubovV k g : ℝ) : ℂ)) =
      -(2 * Complex.I * (Real.sin k : ℂ)) := by
    have htmp : ((2 * bogoliubovDispersion k g : ℝ) : ℂ) *
        ((2 * bogoliubovU k g * bogoliubovV k g : ℝ) : ℂ) = ((-2 * Real.sin k : ℝ) : ℂ) := by
      exact_mod_cast hc3
    rw [← mul_left_comm, htmp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  ext x
  simp only [bogoliubovModeHamiltonian_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, smul_add, smul_sub, smul_smul,
    hc1C, hc3C]
  rw [show ((-2 * (g + Real.cos k) : ℝ) : ℂ) • x =
      -(((-2 * bogoliubovDispersion k g : ℝ) : ℂ) +
        ((2 * bogoliubovDispersion k g : ℝ) : ℂ) * ((2 * bogoliubovV k g ^ 2 : ℝ) : ℂ)) • x by
      rw [hc2C, neg_smul]]
  module

/-- Variational lower bound on the expectation value of the quadratic mode-pair Hamiltonian:
$-2 \varepsilon_k(g) \|\varphi\|^2 \le \langle H_k(g) \rangle_\varphi$ for every $\varphi \in H$. -/
theorem bogoliubovModeHamiltonian_expectation_ge {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) (φ : H) :
    (-2 * bogoliubovDispersion k g) * ‖φ‖ ^ 2 ≤
      expectationValue (bogoliubovModeHamiltonian k g dP dM dPDag dMDag) φ := by
  rw [expectationValue_apply, bogoliubovModeHamiltonian_eq_quasiparticle hCAR hk g]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
    inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  set u := bogoliubovU k g; set v := bogoliubovV k g
  have hP : ⟪φ, bogoliubovGammaPlusDag u v dPDag dM (bogoliubovGammaPlus u v dP dMDag φ)⟫_ℂ =
      ((‖bogoliubovGammaPlus u v dP dMDag φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_bogoliubovGammaPlusDag_left hCAR, inner_self_eq_norm_sq_to_K]
    simp
  have hM : ⟪φ, bogoliubovGammaMinusDag u v dMDag dP (bogoliubovGammaMinus u v dM dPDag φ)⟫_ℂ =
      ((‖bogoliubovGammaMinus u v dM dPDag φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_bogoliubovGammaMinusDag_left hCAR, inner_self_eq_norm_sq_to_K]
    simp
  rw [hP, hM, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hE := bogoliubovDispersion_pos hk g
  nlinarith [sq_nonneg ‖bogoliubovGammaPlus u v dP dMDag φ‖,
    sq_nonneg ‖bogoliubovGammaMinus u v dM dPDag φ‖]

private lemma dP_dPDag_dMDag_of_vac {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {ξ : H} (hP : dP ξ = 0) :
    dP (dPDag (dMDag ξ)) = dMDag ξ := by
  have h1 := LinearMap.congr_fun hCAR.anticomm_dP_dPDag (dMDag ξ)
  have h2 := LinearMap.congr_fun hCAR.anticomm_dP_dMDag ξ
  simp only [anticommutatorOp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
  rw [eq_sub_of_add_eq h1, eq_neg_of_add_eq_zero_left h2, hP, map_zero, neg_zero, map_zero,
    sub_zero]

private lemma dM_dPDag_dMDag_of_vac {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {ξ : H} (hM : dM ξ = 0) :
    dM (dPDag (dMDag ξ)) = -dPDag ξ := by
  have h1 := LinearMap.congr_fun hCAR.anticomm_dM_dPDag (dMDag ξ)
  have h2 := LinearMap.congr_fun hCAR.anticomm_dM_dMDag ξ
  simp only [anticommutatorOp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1 h2
  rw [eq_neg_of_add_eq_zero_left h1, eq_sub_of_add_eq h2, hM, map_zero, sub_zero]

/-- The plus-mode quasiparticle operator annihilates the Bogoliubov pair state built on a
state $\xi$ with $d_+ \xi = 0$. -/
theorem bogoliubovGammaPlus_pairOp_eq_zero {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (u v : ℝ) {ξ : H}
    (hP : dP ξ = 0) :
    bogoliubovGammaPlus u v dP dMDag (bogoliubovPairOp u v dPDag dMDag ξ) = 0 := by
  simp only [bogoliubovGammaPlus_apply, bogoliubovPairOp_apply, map_sub, map_smul]
  have hnil : dMDag (dPDag (dMDag ξ)) = 0 := by
    have h1 := LinearMap.congr_fun hCAR.anticomm_dPDag_dMDag (dMDag ξ)
    have h2 := LinearMap.congr_fun hCAR.dMDag_comp_self ξ
    simp only [anticommutatorOp_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
    rw [eq_neg_of_add_eq_zero_right h1, h2, map_zero, neg_zero]
  rw [hP, dP_dPDag_dMDag_of_vac hCAR hP, hnil]; module

/-- The minus-mode quasiparticle operator annihilates the Bogoliubov pair state built on a
state $\xi$ with $d_- \xi = 0$. -/
theorem bogoliubovGammaMinus_pairOp_eq_zero {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) (u v : ℝ) {ξ : H}
    (hM : dM ξ = 0) :
    bogoliubovGammaMinus u v dM dPDag (bogoliubovPairOp u v dPDag dMDag ξ) = 0 := by
  simp only [bogoliubovGammaMinus_apply, bogoliubovPairOp_apply, map_sub, map_smul]
  have hnil : dPDag (dPDag (dMDag ξ)) = 0 := by
    simpa using LinearMap.congr_fun hCAR.dPDag_comp_self (dMDag ξ)
  rw [hM, dM_dPDag_dMDag_of_vac hCAR hM, hnil]; module

/-- The Bogoliubov pair state built on a bare vacuum $\xi$ is an exact eigenstate of $H_k(g)$
with ground-state eigenvalue $-2 \varepsilon_k(g)$. -/
theorem bogoliubovModeHamiltonian_pairOp_eigen {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {k : ℝ} (hk : 0 < Real.sin k) (g : ℝ) {ξ : H}
    (hP : dP ξ = 0) (hM : dM ξ = 0) :
    bogoliubovModeHamiltonian k g dP dM dPDag dMDag
        (bogoliubovPairOp (bogoliubovU k g) (bogoliubovV k g) dPDag dMDag ξ) =
      ((-2 * bogoliubovDispersion k g : ℝ) : ℂ) •
        bogoliubovPairOp (bogoliubovU k g) (bogoliubovV k g) dPDag dMDag ξ := by
  rw [bogoliubovModeHamiltonian_eq_quasiparticle hCAR hk g]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
    bogoliubovGammaPlus_pairOp_eq_zero hCAR _ _ hP,
    bogoliubovGammaMinus_pairOp_eq_zero hCAR _ _ hM, map_zero, add_zero, smul_zero]

/-- Whenever $u^2 + v^2 = 1$, applying the Bogoliubov pair operator to a bare vacuum $\xi$
preserves the norm: $\|(u\,\mathrm{id}_H - i v\,d_+^\dagger d_-^\dagger)\xi\| = \|\xi\|$. -/
theorem norm_bogoliubovPairOp {dP dM dPDag dMDag : H →ₗ[ℂ] H}
    (hCAR : IsTwoModeCAR dP dM dPDag dMDag) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) {ξ : H}
    (hP : dP ξ = 0) (hM : dM ξ = 0) :
    ‖bogoliubovPairOp u v dPDag dMDag ξ‖ = ‖ξ‖ := by
  have horth1 : ⟪ξ, dPDag (dMDag ξ)⟫_ℂ = 0 := by rw [← inner_dP_left hCAR, hP, inner_zero_left]
  have horth2 : ⟪dPDag (dMDag ξ), ξ⟫_ℂ = 0 := by rw [hCAR.inner_dPDag_left, hP, inner_zero_right]
  have hnorm_pair : ⟪dPDag (dMDag ξ), dPDag (dMDag ξ)⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [hCAR.inner_dPDag_left, dP_dPDag_dMDag_of_vac hCAR hP, hCAR.inner_dMDag_left]
    have hMdag := LinearMap.congr_fun hCAR.anticomm_dM_dMDag ξ
    simp only [anticommutatorOp_apply, LinearMap.id_apply] at hMdag
    rw [eq_sub_of_add_eq hMdag, hM, map_zero, sub_zero]
  have hinner :
      ⟪bogoliubovPairOp u v dPDag dMDag ξ, bogoliubovPairOp u v dPDag dMDag ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    simp only [bogoliubovPairOp_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, horth1, horth2, hnorm_pair, mul_zero, sub_zero, zero_sub,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    have huvC : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast huv
    linear_combination ⟪ξ, ξ⟫_ℂ * huvC - (v : ℂ) ^ 2 * ⟪ξ, ξ⟫_ℂ * Complex.I_mul_I
  have hsq : ‖bogoliubovPairOp u v dPDag dMDag ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congr_arg Complex.re hinner
  nlinarith [norm_nonneg (bogoliubovPairOp u v dPDag dMDag ξ), norm_nonneg ξ]

end TwoModeCAR

/-! ### Non-vacuity witnesses -/

/-- Concrete scalar witness at $k = \pi / 2$ and $g = 0$: $\sin(\pi / 2) > 0$,
$\varepsilon_{\pi/2}(0) = 1$, $u_{\pi/2}(0) = 1 / \sqrt{2}$, and
$v_{\pi/2}(0) = -1 / \sqrt{2}$. -/
theorem bogoliubovDispersion_pi_div_two_witness :
    0 < Real.sin (Real.pi / 2) ∧ bogoliubovDispersion (Real.pi / 2) 0 = 1 ∧
      bogoliubovU (Real.pi / 2) 0 = 1 / Real.sqrt 2 ∧
      bogoliubovV (Real.pi / 2) 0 = -(1 / Real.sqrt 2) := by
  have hsin := Real.sin_pi_div_two; have hcos := Real.cos_pi_div_two
  have hE : bogoliubovDispersion (Real.pi / 2) 0 = 1 := by
    rw [bogoliubovDispersion_def, hcos]; norm_num
  refine ⟨by linarith, hE, ?_, ?_⟩
  · rw [bogoliubovU_def, hE, hcos]; norm_num [Real.sqrt_div_self]
  · rw [bogoliubovV_def, hE, hcos]; norm_num [Real.sqrt_div_self]

private def jwModeOp (i : Fin 2) (create parity : Bool) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 where
  toFun ψ := WithLp.toLp 2 (fun x ↦
    if x i = create then (if parity then (bitSpin (x 0) : ℂ) else 1) * ψ.ofLp (bitFlip i x)
    else 0)
  map_add' ψ φ := by ext x; by_cases h : x i = create <;> simp [h, mul_add]
  map_smul' c ψ := by ext x; by_cases h : x i = create <;> simp [h, mul_left_comm]

private lemma bitFlip_zero_one_comm (x : Fin 2 → Bool) :
    bitFlip (0 : Fin 2) (bitFlip 1 x) = bitFlip 1 (bitFlip 0 x) := by
  ext i; fin_cases i <;> simp [bitFlip_eval]

/-- Concrete non-vacuity witness on `QubitSpace 2`: there exist operators satisfying
`IsTwoModeCAR` together with a unit-norm bare vacuum state annihilated by both $d_+$ and $d_-$. -/
theorem exists_isTwoModeCAR_qubitSpace_two :
    ∃ (dP dM dPDag dMDag : QubitSpace 2 →ₗ[ℂ] QubitSpace 2) (ξ : QubitSpace 2),
      IsTwoModeCAR dP dM dPDag dMDag ∧ IsNormalizedState ξ ∧ dP ξ = 0 ∧ dM ξ = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨jwModeOp 0 false false, jwModeOp 1 false true, jwModeOp 0 true false,
    jwModeOp 1 true true, ket (fun _ ↦ false), ?_, ?_, ?_, ?_⟩
  · constructor
    · intro ψ φ
      simp only [PiLp.inner_apply, jwModeOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Equiv.sum_comp (bitFlipEquiv (0 : Fin 2))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip]; cases hx : x 0 <;> simp
    · intro ψ φ
      simp only [PiLp.inner_apply, jwModeOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Equiv.sum_comp (bitFlipEquiv (1 : Fin 2))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitFlip_ne x h01]
      cases hx1 : x 1 <;> cases hx0 : x 0 <;> simp [mul_comm]
    all_goals
      ext ψ x
      simp only [anticommutatorOp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        LinearMap.id_apply, PiLp.add_apply, PiLp.zero_apply, jwModeOp, LinearMap.coe_mk,
        AddHom.coe_mk, bitFlip_same, bitFlip_bitFlip, bitFlip_ne _ h01, bitFlip_ne _ h10,
        bitFlip_zero_one_comm]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp
  · rw [isNormalizedState_iff, ket_def]; simp
  · ext x
    simp only [jwModeOp, LinearMap.coe_mk, AddHom.coe_mk, ket_apply, PiLp.zero_apply]
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ite_eq_right_iff]
      intro hEq; have := congr_fun hEq 0; simp [bitFlip_same, hx] at this
    · simp
  · ext x
    simp only [jwModeOp, LinearMap.coe_mk, AddHom.coe_mk, ket_apply, PiLp.zero_apply]
    cases hx : x 1
    · simp only [↓reduceIte, mul_eq_zero, ite_eq_right_iff]
      right; intro hEq; have := congr_fun hEq 1; simp [bitFlip_same, hx] at this
    · simp

end QuantumInformation
