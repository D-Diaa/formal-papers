module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Appell–Lerch and Kac–Wakimoto Mock Theta Series

Series-level theory of the Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_1$, $\Phi^{[m,s]}_2$, $\Phi^{[m,s]}$ and their higher-order $\widehat{A}(1,1)$
double-pole counterparts $\Phi^{(A(1|1))[m,s]}_1$, $\Phi^{(A(1|1))[m,s]}_2$,
$\Phi^{(A(1|1))[m,s]}$ for real parameters $m, s \in \mathbb{R}$ and complex variables
$\tau, z_1, z_2, t \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$.

## Main declarations

- `ModularForm.appellPhiTerm1`, `ModularForm.appellPhiTerm2`, `ModularForm.appellPhi1`,
  `ModularForm.appellPhi2`, `ModularForm.appellPhi`: Kac–Wakimoto Appell–Lerch summands and
  series $\Phi^{[m,s]}_1, \Phi^{[m,s]}_2, \Phi^{[m,s]}$, with `_def` unfolding theorems,
  factored $q$-form identities, and $t$-factorization.
- `ModularForm.appellA11Term1`, `ModularForm.appellA11Term2`, `ModularForm.appellA11Phi1`,
  `ModularForm.appellA11Phi2`, `ModularForm.appellA11Phi`: $\widehat{A}(1,1)$ double-pole
  Appell–Lerch summands and series $\Phi^{(A(1|1))[m,s]}_1, \Phi^{(A(1|1))[m,s]}_2,
  \Phi^{(A(1|1))[m,s]}$.
- `ModularForm.forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice`,
  `ModularForm.forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice`: equivalence between
  nonvanishing of all denominators and non-membership in $\mathbb{Z}\tau + \mathbb{Z}$.
- `ModularForm.summable_appellPhiTerm1`, `ModularForm.summable_appellPhiTerm2`,
  `ModularForm.summable_appellA11Term1`, `ModularForm.summable_appellA11Term2`,
  `ModularForm.exists_nat_norm_appellPhiTerm1_le`,
  `ModularForm.exists_nat_norm_appellPhiTerm2_le`,
  `ModularForm.exists_nat_norm_appellA11Term1_le`,
  `ModularForm.exists_nat_norm_appellA11Term2_le`: unconditional absolute summability and
  uniform Gaussian tail estimates on horizontal strips for $m > 0$ and $\mathrm{Im}\,\tau > 0$.
- `ModularForm.appellA11Phi1_sub_add_one`, `ModularForm.appellA11Phi2_sub_add_one`,
  `ModularForm.appellA11Phi_sub_add_one`: difference identity
  $\Phi^{(A(1|1))[m,s]} - \Phi^{(A(1|1))[m,s+1]} = \Phi^{[m,s]}$.
- `ModularForm.appellPhi_one_add_one`, `ModularForm.appellPhi_one_int`: integer shift
  invariance $\Phi^{[1, n]} = \Phi^{[1, 0]}$ for $n \in \mathbb{Z}$ away from poles.
- `ModularForm.appellPhi_zero_swap`, `ModularForm.appellPhi_zero_neg_pair`,
  `ModularForm.appellPhi_one_zero_add_one_left`, `ModularForm.appellPhi_one_zero_add_tau_left`,
  `ModularForm.appellPhi_one_zero_add_one_right`, `ModularForm.appellPhi_one_zero_add_tau_right`:
  symmetry, oddness, periodicity, and elliptic quasi-periodicity of $\Phi^{[1,0]}$.

## References

- V. G. Kac, M. Wakimoto, *Representations of superconformal algebras and mock theta functions*,
  Transf. Groups 19 (2014), 383–455; *A remark on boundary level admissible representations*,
  C. R. Math. Acad. Sci. Paris 355 (2017), 128–132.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace ModularForm

/-! ### 1. Definitions and Algebraic Unfolding API -/

/-- The `j`-th summand of the first Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_1(\tau, z_1, z_2, t)$. -/
def appellPhiTerm1 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) + 2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (z₁ + j * τ)))

/-- The `j`-th summand of the second Kac–Wakimoto Appell–Lerch mock theta series
$\Phi^{[m,s]}_2(\tau, z_1, z_2, t)$. -/
def appellPhiTerm2 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
      2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (-z₂ + j * τ)))

/-- The first Kac–Wakimoto Appell–Lerch mock theta series $\Phi^{[m,s]}_1(\tau, z_1, z_2, t)$. -/
def appellPhi1 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm1 m s τ z₁ z₂ j

/-- The second Kac–Wakimoto Appell–Lerch mock theta series $\Phi^{[m,s]}_2(\tau, z_1, z_2, t)$. -/
def appellPhi2 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm2 m s τ z₁ z₂ j

/-- The Kac–Wakimoto Appell–Lerch mock theta function
$\Phi^{[m,s]}(\tau, z_1, z_2, t) = \Phi^{[m,s]}_1 - \Phi^{[m,s]}_2$. -/
def appellPhi (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1 m s τ z₁ z₂ t - appellPhi2 m s τ z₁ z₂ t

/-- The `j`-th summand of the first higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_1(\tau, z_1, z_2, t)$. -/
def appellA11Term1 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) + 2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (z₁ + j * τ))) ^ 2

/-- The `j`-th summand of the second higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_2(\tau, z_1, z_2, t)$. -/
def appellA11Term2 (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
      2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
    (1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ 2

/-- The first higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_1(\tau, z_1, z_2, t)$. -/
def appellA11Phi1 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term1 m s τ z₁ z₂ j

/-- The second higher-order $\widehat{A}(1,1)$ double-pole mock theta series
$\Phi^{(A(1|1))[m,s]}_2(\tau, z_1, z_2, t)$. -/
def appellA11Phi2 (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term2 m s τ z₁ z₂ j

/-- The higher-order $\widehat{A}(1,1)$ double-pole mock theta function
$\Phi^{(A(1|1))[m,s]}(\tau, z_1, z_2, t) = \Phi^{(A(1|1))[m,s]}_1 - \Phi^{(A(1|1))[m,s]}_2$. -/
def appellA11Phi (m s : ℝ) (τ z₁ z₂ t : ℂ) : ℂ :=
  appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi2 m s τ z₁ z₂ t

theorem appellPhiTerm1_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (z₁ + j * τ))) :=
  rfl

theorem appellPhiTerm2_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂ + j * τ))) :=
  rfl

theorem appellPhi1_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm1 m s τ z₁ z₂ j :=
  rfl

theorem appellPhi2_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellPhiTerm2 m s τ z₁ z₂ j :=
  rfl

theorem appellPhi_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi m s τ z₁ z₂ t = appellPhi1 m s τ z₁ z₂ t - appellPhi2 m s τ z₁ z₂ t :=
  rfl

theorem appellA11Term1_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (z₁ + j * τ))) ^ 2 :=
  rfl

theorem appellA11Term2_def (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ 2 :=
  rfl

theorem appellA11Phi1_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t =
      cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term1 m s τ z₁ z₂ j :=
  rfl

theorem appellA11Phi2_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t =
      cexp (-2 * π * I * m * t) * ∑' j : ℤ, appellA11Term2 m s τ z₁ z₂ j :=
  rfl

theorem appellA11Phi_def (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t = appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi2 m s τ z₁ z₂ t :=
  rfl

private lemma exp_two_pi_I_add_int_mul (w τ : ℂ) (j : ℤ) :
    cexp (2 * π * I * (w + j * τ)) = cexp (2 * π * I * w) * cexp (2 * π * I * τ) ^ j := by
  rw [mul_add, Complex.exp_add, ← Complex.exp_int_mul]
  congr 2
  ring

/-- Factored $q$-notation form of `appellPhiTerm1`. -/
theorem appellPhiTerm1_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * z₁) * cexp (2 * π * I * τ) ^ j) := by
  rw [appellPhiTerm1_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellPhiTerm2`. -/
theorem appellPhiTerm2_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellPhiTerm2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂)) * cexp (2 * π * I * τ) ^ j) := by
  rw [appellPhiTerm2_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellA11Term1`. -/
theorem appellA11Term1_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j =
      cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * z₁) * cexp (2 * π * I * τ) ^ j) ^ 2 := by
  rw [appellA11Term1_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

/-- Factored $q$-notation form of `appellA11Term2`. -/
theorem appellA11Term2_eq (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j =
      cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂)) *
          cexp (2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂)) * cexp (2 * π * I * τ) ^ j) ^ 2 := by
  rw [appellA11Term2_def, Complex.exp_add, exp_two_pi_I_add_int_mul]

@[simp]
theorem appellPhiTerm1_zero (m s : ℝ) (τ z₁ z₂ : ℂ) :
    appellPhiTerm1 m s τ z₁ z₂ 0 = cexp (2 * π * I * s * z₁) / (1 - cexp (2 * π * I * z₁)) := by
  simp [appellPhiTerm1_def, mul_assoc]

@[simp]
theorem appellPhiTerm2_zero (m s : ℝ) (τ z₁ z₂ : ℂ) :
    appellPhiTerm2 m s τ z₁ z₂ 0 = cexp (-2 * π * I * s * z₂) / (1 - cexp (-2 * π * I * z₂)) := by
  simp only [appellPhiTerm2_def, Int.cast_zero, mul_zero, zero_mul, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring_nf

/-- Factoring out the elliptic variable $t$ from `appellPhi1`. -/
theorem appellPhi1_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi1 m s τ z₁ z₂ 0 := by
  simp [appellPhi1_def]

/-- Factoring out the elliptic variable $t$ from `appellPhi2`. -/
theorem appellPhi2_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi2 m s τ z₁ z₂ 0 := by
  simp [appellPhi2_def]

/-- Factoring out the elliptic variable $t$ from `appellPhi`. -/
theorem appellPhi_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellPhi m s τ z₁ z₂ 0 := by
  rw [appellPhi_def, appellPhi1_eq_exp_mul_zero, appellPhi2_eq_exp_mul_zero, ← mul_sub,
    appellPhi_def]

/-- Factoring out the elliptic variable $t$ from `appellA11Phi1`. -/
theorem appellA11Phi1_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi1 m s τ z₁ z₂ 0 := by
  simp [appellA11Phi1_def]

/-- Factoring out the elliptic variable $t$ from `appellA11Phi2`. -/
theorem appellA11Phi2_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi2 m s τ z₁ z₂ 0 := by
  simp [appellA11Phi2_def]

/-- Factoring out the elliptic variable $t$ from `appellA11Phi`. -/
theorem appellA11Phi_eq_exp_mul_zero (m s : ℝ) (τ z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t = cexp (-2 * π * I * m * t) * appellA11Phi m s τ z₁ z₂ 0 := by
  rw [appellA11Phi_def, appellA11Phi1_eq_exp_mul_zero, appellA11Phi2_eq_exp_mul_zero, ← mul_sub,
    appellA11Phi_def]

/-! ### 2. Period-Lattice Non-Pole Equivalence -/

/-- Nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (z + j * τ)) ≠ 1) ↔
      z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  have h2 : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · intro hz hmem
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hz
    refine hz (-m) ?_
    rw [show ((m : ℂ) * τ + n) + ((-m : ℤ) : ℂ) * τ = (n : ℂ) by push_cast; ring,
      mul_comm (2 * π * I) (n : ℂ), Complex.exp_int_mul_two_pi_mul_I]
  · intro hz j hj
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hj
    have hzk : z + j * τ = k := mul_left_cancel₀ h2 (by simpa [mul_comm] using hk)
    refine hz (PeriodPair.mem_lattice.mpr ⟨-j, k, ?_⟩)
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      Int.cast_neg]
    rw [← hzk]
    ring

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
nonvanishing of all denominators $1 - e^{2\pi i (z + j \tau)}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff (τ z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (-z + j * τ)) ≠ 1) ↔
      (∀ j : ℤ, cexp (2 * π * I * (z + j * τ)) ≠ 1) := by
  have heq (j : ℤ) :
      cexp (2 * π * I * (-z + j * τ)) = (cexp (2 * π * I * (z + (-j : ℤ) * τ)))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  constructor <;> intro h j <;> have hj := h (-j)
  · rwa [heq (-j), neg_neg, inv_ne_one] at hj
  · rwa [heq j, inv_ne_one]

/-- Nonvanishing of all denominators $1 - e^{2\pi i (-z + j \tau)}$ is equivalent to
$z \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j : ℤ, cexp (2 * π * I * (-z + j * τ)) ≠ 1) ↔
      z ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
  (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z).trans
    (forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ z)

/-! ### 3. Uniform Strip Bounds and Absolute Summability -/

private lemma norm_exp_two_pi_I_mul (z : ℂ) :
    ‖cexp (2 * π * I * z)‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp, show (2 : ℂ) * π * I * z = ((2 * π : ℝ) : ℂ) * (I * z) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re]
  ring_nf

private lemma exists_nat_one_half_le_norm_one_sub_exp {τ : ℂ} (hτ : 0 < τ.im) (R : ℝ) :
    ∃ N : ℕ, ∀ (j : ℤ), N < j.natAbs → ∀ w : ℂ, |w.im| ≤ R →
      (1 / 2 : ℝ) ≤ ‖1 - cexp (2 * π * I * (w + j * τ))‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + Real.log 2 / (2 * π)) / τ.im)
  refine ⟨N, fun j hj w hw ↦ ?_⟩
  have hB : (R + Real.log 2 / (2 * π)) / τ.im < |(j : ℝ)| := by
    refine hN.trans ?_
    have h1 : (N : ℤ) < |j| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj
    exact_mod_cast h1
  have hpi : 0 < 2 * π := by positivity
  have him : (w + j * τ).im = w.im + (j : ℝ) * τ.im := by simp
  have hnorm : ‖cexp (2 * π * I * (w + j * τ))‖ = Real.exp (-2 * π * (w.im + j * τ.im)) := by
    rw [norm_exp_two_pi_I_mul, him]
  rcases le_or_gt (0 : ℤ) j with hj_nonneg | hj_neg
  · have hj_abs : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (by exact_mod_cast hj_nonneg)
    rw [hj_abs, div_lt_iff₀ hτ] at hB
    have hw_lower : -R ≤ w.im := neg_le_of_abs_le hw
    have hexp_le : -2 * π * (w.im + j * τ.im) ≤ -Real.log 2 := by
      have h1 : Real.log 2 / (2 * π) < w.im + j * τ.im := by linarith
      have h2 : Real.log 2 < 2 * π * (w.im + j * τ.im) := (div_lt_iff₀' hpi).mp h1
      linarith
    have hlt : ‖cexp (2 * π * I * (w + j * τ))‖ ≤ 1 / 2 := by
      rw [hnorm]
      calc Real.exp (-2 * π * (w.im + j * τ.im))
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hexp_le
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    calc (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ‖cexp (2 * π * I * (w + j * τ))‖ := by linarith
      _ ≤ ‖(1 : ℂ) - cexp (2 * π * I * (w + j * τ))‖ := by
        simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) _
  · have hj_abs : |(j : ℝ)| = -(j : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hj_neg)
    rw [hj_abs, div_lt_iff₀ hτ] at hB
    have hw_upper : w.im ≤ R := le_of_abs_le hw
    have hexp_ge : Real.log 2 ≤ -2 * π * (w.im + j * τ.im) := by
      have h1 : w.im + j * τ.im < -(Real.log 2 / (2 * π)) := by linarith
      have h2 : 2 * π * (w.im + j * τ.im) < -Real.log 2 := by
        have := mul_lt_mul_of_pos_left h1 hpi
        rwa [mul_neg, mul_div_cancel₀ _ hpi.ne'] at this
      linarith
    have hge : (2 : ℝ) ≤ ‖cexp (2 * π * I * (w + j * τ))‖ := by
      rw [hnorm]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (-2 * π * (w.im + j * τ.im)) := Real.exp_le_exp.mpr hexp_ge
    calc (1 / 2 : ℝ) ≤ 2 - 1 := by norm_num
      _ ≤ ‖cexp (2 * π * I * (w + j * τ))‖ - 1 := by linarith
      _ ≤ ‖cexp (2 * π * I * (w + j * τ)) - 1‖ := by
        simpa only [norm_one] using norm_sub_norm_le _ (1 : ℂ)
      _ = ‖1 - cexp (2 * π * I * (w + j * τ))‖ := norm_sub_rev _ _

private lemma norm_inv_pow_one_sub_exp_le {τ : ℂ} (k : ℕ) {w : ℂ} {j : ℤ}
    (h : (1 / 2 : ℝ) ≤ ‖1 - cexp (2 * π * I * (w + j * τ))‖) :
    ‖((1 - cexp (2 * π * I * (w + j * τ))) ^ k)⁻¹‖ ≤ (2 : ℝ) ^ k := by
  rw [norm_inv, norm_pow, ← inv_pow, ← one_div]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [one_div_le (by linarith) (by norm_num)]
  linarith

private lemma norm_exp_appellNum_le {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (α β s : ℝ) (hα : |α| = m) (hβ : |β| = |s|)
    {R₁ R₂ Rz : ℝ} {z₁ z₂ z : ℂ} (hz₁ : |z₁.im| ≤ R₁) (hz₂ : |z₂.im| ≤ R₂) (hz : |z.im| ≤ Rz)
    (j : ℤ) :
    ‖cexp (2 * π * I * (α * j * (z₁ + z₂) + β * z) +
        2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ)‖ ≤
      Real.exp (2 * π * |s| * Rz) *
        Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  have him :
      (2 * π * I * (α * j * (z₁ + z₂) + β * z) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ).re =
        -2 * π * (m * (j : ℝ) ^ 2 * τ.im +
          (α * (z₁.im + z₂.im) + s * τ.im) * j + β * z.im) := by
    rw [show 2 * π * I * (α * j * (z₁ + z₂) + β * z) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ =
        ((2 * π * (α * j) : ℝ) : ℂ) * (I * (z₁ + z₂)) +
          ((2 * π * β : ℝ) : ℂ) * (I * z) +
          ((2 * π * (m * (j : ℝ) ^ 2 + s * j) : ℝ) : ℂ) * (I * τ) by push_cast; ring]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.add_im]
    ring
  rw [Complex.norm_exp, him, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hbz : -(β * z.im) ≤ |s| * Rz := by
    calc -(β * z.im) ≤ |β * z.im| := neg_le_abs _
      _ = |β| * |z.im| := abs_mul _ _
      _ ≤ |s| * Rz := by rw [hβ]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hmid : -((α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ)) ≤
      (m * (R₁ + R₂) + |s| * τ.im) * |(j : ℝ)| := by
    calc -((α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ))
        ≤ |(α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ)| := neg_le_abs _
      _ = |α * (z₁.im + z₂.im) + s * τ.im| * |(j : ℝ)| := abs_mul _ _
      _ ≤ (|α * (z₁.im + z₂.im)| + |s * τ.im|) * |(j : ℝ)| := by
        gcongr; exact abs_add_le _ _
      _ ≤ (m * (R₁ + R₂) + |s| * τ.im) * |(j : ℝ)| := by
        gcongr
        · rw [abs_mul, hα]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hz₁ hz₂)) hm.le
        · rw [abs_mul, abs_of_pos hτ]
  have hpi : 0 ≤ 2 * π := by positivity
  have h1 : -(m * (j : ℝ) ^ 2 * τ.im + (α * (z₁.im + z₂.im) + s * τ.im) * (j : ℝ) + β * z.im) ≤
      -(m * (j : ℝ) ^ 2 * τ.im) + (m * (R₁ + R₂) + |s| * τ.im) * |(j : ℝ)| + |s| * Rz := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hpi
  simpa only [Int.cast_abs] using by linarith

private lemma norm_appellNumerator1_le {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (s : ℝ)
    {R₁ R₂ : ℝ} {z₁ z₂ : ℂ} (hz₁ : |z₁.im| ≤ R₁) (hz₂ : |z₂.im| ≤ R₂) (j : ℤ) :
    ‖cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
        2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ)‖ ≤
      Real.exp (2 * π * |s| * R₁) *
        Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) :=
  norm_exp_appellNum_le hm hτ m s s (abs_of_pos hm) rfl hz₁ hz₂ hz₁ j

private lemma norm_appellNumerator2_le {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (s : ℝ)
    {R₁ R₂ : ℝ} {z₁ z₂ : ℂ} (hz₁ : |z₁.im| ≤ R₁) (hz₂ : |z₂.im| ≤ R₂) (j : ℤ) :
    ‖cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
        2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ)‖ ≤
      Real.exp (2 * π * |s| * R₂) *
        Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  convert norm_exp_appellNum_le hm hτ (-m) (-s) s (by rw [abs_neg, abs_of_pos hm])
    (abs_neg s) hz₁ hz₂ hz₂ j using 3
  push_cast
  ring

/-- Summability of the Gaussian comparison majorant for Appell–Lerch series when $m > 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_appellGaussianBound {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (C S : ℝ) :
    Summable fun j : ℤ ↦
      C * Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * S * |j|)) := by
  have hT : 0 < 2 * m * τ.im := by positivity
  simpa only [pow_zero, one_mul, Int.cast_abs] using
    (summable_pow_mul_jacobiTheta₂_term_bound S hT 0).mul_left C

private lemma exists_nat_norm_div_pow_one_sub_exp1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) (R₁ R₂ : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (z₁ + j * τ))) ^ k‖ ≤
        (2 : ℝ) ^ k * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  obtain ⟨N, hN⟩ := exists_nat_one_half_le_norm_one_sub_exp hτ R₁
  refine ⟨N, fun j hj z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  have hden := norm_inv_pow_one_sub_exp_le k (hN j hj z₁ hz₁)
  have hnum := norm_appellNumerator1_le hm hτ s hz₁ hz₂ j
  calc ‖cexp _‖ * ‖((1 - cexp (2 * π * I * (z₁ + j * τ))) ^ k)⁻¹‖
      ≤ (Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|))) * (2 : ℝ) ^ k :=
        mul_le_mul hnum hden (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma exists_nat_norm_div_pow_one_sub_exp2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) (R₁ R₂ : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) /
        (1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ k‖ ≤
        (2 : ℝ) ^ k * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  obtain ⟨N, hN⟩ := exists_nat_one_half_le_norm_one_sub_exp hτ R₂
  refine ⟨N, fun j hj z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  have hden := norm_inv_pow_one_sub_exp_le k (hN j hj (-z₂) (by simpa using hz₂))
  have hnum := norm_appellNumerator2_le hm hτ s hz₁ hz₂ j
  calc ‖cexp _‖ * ‖((1 - cexp (2 * π * I * (-z₂ + j * τ))) ^ k)⁻¹‖
      ≤ (Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|))) * (2 : ℝ) ^ k :=
        mul_le_mul hnum hden (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Uniform Gaussian tail bound for `appellPhiTerm1` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellPhiTerm1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellPhiTerm1 m s τ z₁ z₂ j‖ ≤
        2 * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellPhiTerm1_def, pow_one] using
    exists_nat_norm_div_pow_one_sub_exp1_le hm s hτ R₁ R₂ 1

/-- Uniform Gaussian tail bound for `appellPhiTerm2` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellPhiTerm2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellPhiTerm2 m s τ z₁ z₂ j‖ ≤
        2 * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellPhiTerm2_def, pow_one] using
    exists_nat_norm_div_pow_one_sub_exp2_le hm s hτ R₁ R₂ 1

/-- Uniform Gaussian tail bound for `appellA11Term1` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellA11Term1_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellA11Term1 m s τ z₁ z₂ j‖ ≤
        4 * Real.exp (2 * π * |s| * R₁) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellA11Term1_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    exists_nat_norm_div_pow_one_sub_exp1_le hm s hτ R₁ R₂ 2

/-- Uniform Gaussian tail bound for `appellA11Term2` on horizontal strips
$|\mathrm{Im}\,z_1| \le R_1$, $|\mathrm{Im}\,z_2| \le R_2$. -/
theorem exists_nat_norm_appellA11Term2_le {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (R₁ R₂ : ℝ) :
    ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs → ∀ z₁ z₂ : ℂ, |z₁.im| ≤ R₁ → |z₂.im| ≤ R₂ →
      ‖appellA11Term2 m s τ z₁ z₂ j‖ ≤
        4 * Real.exp (2 * π * |s| * R₂) *
          Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 -
            2 * (m * (R₁ + R₂) + |s| * τ.im) * |j|)) := by
  simpa only [appellA11Term2_def, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    exists_nat_norm_div_pow_one_sub_exp2_le hm s hτ R₁ R₂ 2

private lemma cofinite_natAbs_gt (N : ℕ) : ∀ᶠ j : ℤ in cofinite, N < j.natAbs := by
  have hfin : ({j : ℤ | j.natAbs ≤ N} : Set ℤ).Finite := by
    refine (Set.finite_Icc (-N : ℤ) N).subset fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq] at hj
    simp only [Set.mem_Icc]
    omega
  filter_upwards [hfin.compl_mem_cofinite] with j hj
  exact not_le.mp hj

private lemma summable_norm_of_tail_bound {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    {C S : ℝ} {f : ℤ → ℂ}
    (hf : ∃ N : ℕ, ∀ j : ℤ, N < j.natAbs →
      ‖f j‖ ≤ C * Real.exp (-π * (2 * m * τ.im * (j : ℝ) ^ 2 - 2 * S * |j|))) :
    Summable fun j : ℤ ↦ ‖f j‖ := by
  obtain ⟨N, hN⟩ := hf
  refine (summable_appellGaussianBound hm hτ C S).of_norm_bounded_eventually ?_
  filter_upwards [cofinite_natAbs_gt N] with j hj
  simpa only [norm_norm] using hN j hj

/-- Absolute summability of `appellPhiTerm1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellPhiTerm1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellPhiTerm1 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellPhiTerm1_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellPhiTerm1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellPhiTerm1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellPhiTerm1 m s τ z₁ z₂ j :=
  (summable_norm_appellPhiTerm1 hm hτ s z₁ z₂).of_norm

/-- Absolute summability of `appellPhiTerm2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellPhiTerm2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellPhiTerm2 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellPhiTerm2_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellPhiTerm2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellPhiTerm2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellPhiTerm2 m s τ z₁ z₂ j :=
  (summable_norm_appellPhiTerm2 hm hτ s z₁ z₂).of_norm

/-- Absolute summability of `appellA11Term1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellA11Term1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellA11Term1 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellA11Term1_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellA11Term1` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellA11Term1 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellA11Term1 m s τ z₁ z₂ j :=
  (summable_norm_appellA11Term1 hm hτ s z₁ z₂).of_norm

/-- Absolute summability of `appellA11Term2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_norm_appellA11Term2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ ‖appellA11Term2 m s τ z₁ z₂ j‖ :=
  let ⟨N, hN⟩ := exists_nat_norm_appellA11Term2_le hm s hτ |z₁.im| |z₂.im|
  summable_norm_of_tail_bound hm hτ ⟨N, fun j hj ↦ hN j hj z₁ z₂ le_rfl le_rfl⟩

/-- Summability of `appellA11Term2` for all $m > 0$, $\mathrm{Im}\,\tau > 0$, and
$z_1, z_2 \in \mathbb{C}$. -/
theorem summable_appellA11Term2 {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im)
    (s : ℝ) (z₁ z₂ : ℂ) : Summable fun j : ℤ ↦ appellA11Term2 m s τ z₁ z₂ j :=
  (summable_norm_appellA11Term2 hm hτ s z₁ z₂).of_norm

/-! ### 4. Wakimoto Difference Identity and Level-`1` Shift-Invariance -/

private lemma div_sq_sub_mul_div_sq (a w d : ℂ) (hd : d = 1 - w) :
    a / d ^ 2 - (w * a) / d ^ 2 = a / d := by
  rw [← sub_div, show a - w * a = (1 - w) * a by ring, ← hd]
  rcases eq_or_ne d 0 with rfl | h
  · simp
  · rw [sq, mul_div_mul_left _ _ h]

/-- Termwise difference identity: `appellA11Term1` at `s` minus `s + 1` equals `appellPhiTerm1`
at `s`, unconditionally for all arguments. -/
theorem appellA11Term1_sub_add_one (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term1 m s τ z₁ z₂ j - appellA11Term1 m (s + 1) τ z₁ z₂ j =
      appellPhiTerm1 m s τ z₁ z₂ j := by
  simp only [appellA11Term1_def, appellPhiTerm1_def]
  have ha : cexp (2 * π * I * (m * j * (z₁ + z₂) + ((s + 1 : ℝ) : ℂ) * z₁) +
      2 * π * I * (m * (j : ℂ) ^ 2 + ((s + 1 : ℝ) : ℂ) * j) * τ) =
      cexp (2 * π * I * (z₁ + j * τ)) *
        cexp (2 * π * I * (m * j * (z₁ + z₂) + s * z₁) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha]
  exact div_sq_sub_mul_div_sq _ _ _ rfl

/-- Termwise difference identity: `appellA11Term2` at `s` minus `s + 1` equals `appellPhiTerm2`
at `s`, unconditionally for all arguments. -/
theorem appellA11Term2_sub_add_one (m s : ℝ) (τ z₁ z₂ : ℂ) (j : ℤ) :
    appellA11Term2 m s τ z₁ z₂ j - appellA11Term2 m (s + 1) τ z₁ z₂ j =
      appellPhiTerm2 m s τ z₁ z₂ j := by
  simp only [appellA11Term2_def, appellPhiTerm2_def]
  have ha : cexp (2 * π * I * (-m * j * (z₁ + z₂) - ((s + 1 : ℝ) : ℂ) * z₂) +
      2 * π * I * (m * (j : ℂ) ^ 2 + ((s + 1 : ℝ) : ℂ) * j) * τ) =
      cexp (2 * π * I * (-z₂ + j * τ)) *
        cexp (2 * π * I * (-m * j * (z₁ + z₂) - s * z₂) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * τ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha]
  exact div_sq_sub_mul_div_sq _ _ _ rfl

/-- Difference identity for the first $\widehat{A}(1,1)$ mock theta series:
$\Phi^{(A(1|1))[m,s]}_1 - \Phi^{(A(1|1))[m,s+1]}_1 = \Phi^{[m,s]}_1$. -/
theorem appellA11Phi1_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi1 m s τ z₁ z₂ t - appellA11Phi1 m (s + 1) τ z₁ z₂ t =
      appellPhi1 m s τ z₁ z₂ t := by
  rw [appellA11Phi1_def, appellA11Phi1_def, appellPhi1_def, ← mul_sub,
    ← (summable_appellA11Term1 hm hτ s z₁ z₂).tsum_sub
      (summable_appellA11Term1 hm hτ (s + 1) z₁ z₂)]
  simp_rw [appellA11Term1_sub_add_one]

/-- Difference identity for the second $\widehat{A}(1,1)$ mock theta series:
$\Phi^{(A(1|1))[m,s]}_2 - \Phi^{(A(1|1))[m,s+1]}_2 = \Phi^{[m,s]}_2$. -/
theorem appellA11Phi2_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi2 m s τ z₁ z₂ t - appellA11Phi2 m (s + 1) τ z₁ z₂ t =
      appellPhi2 m s τ z₁ z₂ t := by
  rw [appellA11Phi2_def, appellA11Phi2_def, appellPhi2_def, ← mul_sub,
    ← (summable_appellA11Term2 hm hτ s z₁ z₂).tsum_sub
      (summable_appellA11Term2 hm hτ (s + 1) z₁ z₂)]
  simp_rw [appellA11Term2_sub_add_one]

/-- Difference identity for the $\widehat{A}(1,1)$ mock theta function:
$\Phi^{(A(1|1))[m,s]} - \Phi^{(A(1|1))[m,s+1]} = \Phi^{[m,s]}$. -/
theorem appellA11Phi_sub_add_one {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t - appellA11Phi m (s + 1) τ z₁ z₂ t =
      appellPhi m s τ z₁ z₂ t := by
  rw [appellA11Phi_def, appellA11Phi_def, appellPhi_def,
    ← appellA11Phi1_sub_add_one hm s hτ z₁ z₂ t, ← appellA11Phi2_sub_add_one hm s hτ z₁ z₂ t]
  ring

private lemma div_one_sub_sub_mul_div {w a : ℂ} (hw : 1 - w ≠ 0) :
    a / (1 - w) - w * a / (1 - w) = a := by
  rw [← sub_div, show a - w * a = (1 - w) * a by ring, mul_div_cancel_left₀ _ hw]

/-- Unit shift invariance in $s \in \mathbb{Z}$ for $\Phi^{[1, s]}$ away from poles:
$\Phi^{[1, n+1]}(\tau, z_1, z_2, t) = \Phi^{[1, n]}(\tau, z_1, z_2, t)$. -/
theorem appellPhi_one_add_one {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 ((n : ℝ) + 1) τ z₁ z₂ t = appellPhi 1 n τ z₁ z₂ t := by
  rw [appellPhi_eq_exp_mul_zero, appellPhi_eq_exp_mul_zero 1 n]
  congr 1
  have hd₁ (j : ℤ) :
      appellPhiTerm1 1 n τ z₁ z₂ j - appellPhiTerm1 1 ((n : ℝ) + 1) τ z₁ z₂ j =
        cexp (2 * π * I * (j * (z₁ + z₂) + n * z₁) + 2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
    simp only [appellPhiTerm1_def, Complex.ofReal_one, one_mul, Complex.ofReal_intCast,
      Complex.ofReal_add]
    have ha : cexp (2 * π * I * (j * (z₁ + z₂) + ((n : ℂ) + 1) * z₁) +
        2 * π * I * ((j : ℂ) ^ 2 + ((n : ℂ) + 1) * j) * τ) =
        cexp (2 * π * I * (z₁ + j * τ)) *
          cexp (2 * π * I * (j * (z₁ + z₂) + n * z₁) + 2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [ha]
    exact div_one_sub_sub_mul_div (sub_ne_zero.mpr (hz₁ j).symm)
  have hd₂ (j : ℤ) :
      appellPhiTerm2 1 n τ z₁ z₂ j - appellPhiTerm2 1 ((n : ℝ) + 1) τ z₁ z₂ j =
        cexp (2 * π * I * (-j * (z₁ + z₂) - n * z₂) +
          2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
    simp only [appellPhiTerm2_def, Complex.ofReal_one, one_mul, neg_one_mul, Complex.ofReal_intCast,
      Complex.ofReal_add]
    have ha : cexp (2 * π * I * (-j * (z₁ + z₂) - ((n : ℂ) + 1) * z₂) +
        2 * π * I * ((j : ℂ) ^ 2 + ((n : ℂ) + 1) * j) * τ) =
        cexp (2 * π * I * (-z₂ + j * τ)) *
          cexp (2 * π * I * (-j * (z₁ + z₂) - n * z₂) +
            2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [ha]
    exact div_one_sub_sub_mul_div (sub_ne_zero.mpr (hz₂ j).symm)
  have hs₁ :
      appellPhi1 1 n τ z₁ z₂ 0 - appellPhi1 1 ((n : ℝ) + 1) τ z₁ z₂ 0 =
        ∑' j : ℤ, cexp (2 * π * I * (j * (z₁ + z₂) + n * z₁) +
          2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
    simp only [appellPhi1_def, mul_zero, Complex.exp_zero, one_mul,
      ← (summable_appellPhiTerm1 one_pos hτ n z₁ z₂).tsum_sub
        (summable_appellPhiTerm1 one_pos hτ (n + 1) z₁ z₂), hd₁]
  have hs₂ :
      appellPhi2 1 n τ z₁ z₂ 0 - appellPhi2 1 ((n : ℝ) + 1) τ z₁ z₂ 0 =
        ∑' j : ℤ, cexp (2 * π * I * (j * (z₁ + z₂) + n * z₁) +
          2 * π * I * ((j : ℂ) ^ 2 + n * j) * τ) := by
    simp only [appellPhi2_def, mul_zero, Complex.exp_zero, one_mul,
      ← (summable_appellPhiTerm2 one_pos hτ n z₁ z₂).tsum_sub
        (summable_appellPhiTerm2 one_pos hτ (n + 1) z₁ z₂), hd₂]
    let e : ℤ ≃ ℤ := ⟨fun j ↦ -(j + n), fun k ↦ -(k + n), fun j ↦ by ring, fun k ↦ by ring⟩
    rw [← e.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    congr 1; simp only [e, Equiv.coe_fn_mk, Int.cast_neg, Int.cast_add]; ring
  have hdiff : appellPhi 1 n τ z₁ z₂ 0 - appellPhi 1 ((n : ℝ) + 1) τ z₁ z₂ 0 = 0 := by
    rw [appellPhi_def, appellPhi_def]
    linear_combination hs₁ - hs₂
  exact (sub_eq_zero.mp hdiff).symm

/-- Integer shift invariance in $s \in \mathbb{Z}$ for $\Phi^{[1, s]}$ away from poles:
$\Phi^{[1, n]}(\tau, z_1, z_2, t) = \Phi^{[1, 0]}(\tau, z_1, z_2, t)$ for all $n \in \mathbb{Z}$. -/
theorem appellPhi_one_int {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 (n : ℝ) τ z₁ z₂ t = appellPhi 1 0 τ z₁ z₂ t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa using (appellPhi_one_add_one hτ k z₁ z₂ t hz₁ hz₂).trans ih
  | pred k ih =>
    have hstep := appellPhi_one_add_one hτ (-(k : ℤ) - 1) z₁ z₂ t hz₁ hz₂
    have hcast : (((-(k : ℤ) - 1 : ℤ) : ℝ) + 1) = ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast] at hstep
    exact hstep.symm.trans (by simpa using ih)

/-! ### 5. Symmetry, Periodicity, and Quasi-Periodicity -/

private lemma exp_add_int_mul_two_pi_I (a : ℂ) (k : ℤ) :
    cexp (a + (k : ℂ) * (2 * π * I)) = cexp a := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
theorem appellPhi1_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi1 1 0 τ (z₁ + 1) z₂ t = appellPhi1 1 0 τ z₁ z₂ t := by
  rw [appellPhi1_def, appellPhi1_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm1_def, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero]
  rw [show 2 * π * I * (j * ((z₁ + 1) + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ =
        (2 * π * I * (j * (z₁ + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ) +
          (j : ℂ) * (2 * π * I) by ring,
    show 2 * π * I * (z₁ + 1 + j * τ) =
        2 * π * I * (z₁ + j * τ) + ((1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add_int_mul_two_pi_I, exp_add_int_mul_two_pi_I]

@[simp]
theorem appellPhi2_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi2 1 0 τ (z₁ + 1) z₂ t = appellPhi2 1 0 τ z₁ z₂ t := by
  rw [appellPhi2_def, appellPhi2_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm2_def, Complex.ofReal_one, one_mul, neg_one_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, add_zero]
  rw [show 2 * π * I * (-(j : ℂ) * ((z₁ + 1) + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ =
        (2 * π * I * (-(j : ℂ) * (z₁ + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ) +
          ((-j : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add_int_mul_two_pi_I]

@[simp]
theorem appellPhi_one_zero_add_one_left (τ z₁ z₂ t : ℂ) :
    appellPhi 1 0 τ (z₁ + 1) z₂ t = appellPhi 1 0 τ z₁ z₂ t := by
  rw [appellPhi_def, appellPhi_def, appellPhi1_one_zero_add_one_left,
    appellPhi2_one_zero_add_one_left]

@[simp]
theorem appellPhi1_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi1 1 0 τ z₁ (z₂ + 1) t = appellPhi1 1 0 τ z₁ z₂ t := by
  rw [appellPhi1_def, appellPhi1_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm1_def, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero]
  rw [show 2 * π * I * (j * (z₁ + (z₂ + 1))) + 2 * π * I * (j : ℂ) ^ 2 * τ =
        (2 * π * I * (j * (z₁ + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ) +
          (j : ℂ) * (2 * π * I) by ring,
    exp_add_int_mul_two_pi_I]

@[simp]
theorem appellPhi2_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi2 1 0 τ z₁ (z₂ + 1) t = appellPhi2 1 0 τ z₁ z₂ t := by
  rw [appellPhi2_def, appellPhi2_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm2_def, Complex.ofReal_one, one_mul, neg_one_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, add_zero]
  rw [show 2 * π * I * (-(j : ℂ) * (z₁ + (z₂ + 1))) + 2 * π * I * (j : ℂ) ^ 2 * τ =
        (2 * π * I * (-(j : ℂ) * (z₁ + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ) +
          ((-j : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    show 2 * π * I * (-(z₂ + 1) + j * τ) =
        2 * π * I * (-z₂ + j * τ) + ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add_int_mul_two_pi_I, exp_add_int_mul_two_pi_I]

@[simp]
theorem appellPhi_one_zero_add_one_right (τ z₁ z₂ t : ℂ) :
    appellPhi 1 0 τ z₁ (z₂ + 1) t = appellPhi 1 0 τ z₁ z₂ t := by
  rw [appellPhi_def, appellPhi_def, appellPhi1_one_zero_add_one_right,
    appellPhi2_one_zero_add_one_right]

/-- Symmetry of $\Phi^{[m,0]}(\tau, z_1, z_2, t)$ in $(z_1, z_2)$ away from poles. -/
theorem appellPhi_zero_swap {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi m 0 τ z₂ z₁ t = appellPhi m 0 τ z₁ z₂ t := by
  have hz₂' : ∀ j : ℤ, cexp (2 * π * I * (z₂ + j * τ)) ≠ 1 :=
    (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₂).mp hz₂
  rw [appellPhi_eq_exp_mul_zero, appellPhi_eq_exp_mul_zero m 0 τ z₁]
  congr 1
  have hsum_pair (a b : ℂ) (ha : ∀ j : ℤ, cexp (2 * π * I * (a + j * τ)) ≠ 1) :
      appellPhi1 m 0 τ a b 0 + appellPhi2 m 0 τ b a 0 =
        ∑' j : ℤ, cexp (2 * π * I * (m * j * (a + b)) + 2 * π * I * (m * (j : ℂ) ^ 2) * τ) := by
    simp only [appellPhi1_def, appellPhi2_def, mul_zero, Complex.exp_zero, one_mul]
    rw [← (Equiv.neg ℤ).tsum_eq (fun j ↦ appellPhiTerm2 m 0 τ b a j)]
    have hs2 : Summable fun j : ℤ ↦ appellPhiTerm2 m 0 τ b a ((Equiv.neg ℤ) j) :=
      (Equiv.neg ℤ).summable_iff.mpr (summable_appellPhiTerm2 hm hτ 0 b a)
    rw [← (summable_appellPhiTerm1 hm hτ 0 a b).tsum_add hs2]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, appellPhiTerm1_def, appellPhiTerm2_def, Complex.ofReal_zero,
      zero_mul, add_zero, sub_zero, Int.cast_neg, neg_mul, neg_sq]
    set N := cexp (2 * π * I * (m * j * (a + b)) + 2 * π * I * (m * (j : ℂ) ^ 2) * τ)
    set w := cexp (2 * π * I * (a + j * τ))
    have hw_ne0 : w ≠ 0 := Complex.exp_ne_zero _
    have hw_ne1 : 1 - w ≠ 0 := sub_ne_zero.mpr (ha j).symm
    have hsub : 1 - w⁻¹ = -w⁻¹ * (1 - w) := by field_simp; ring
    have hinv : cexp (2 * π * I * (-a + -((j : ℂ) * τ))) = w⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hnum : cexp (2 * π * I * -(m * -(j : ℂ) * (b + a)) +
        2 * π * I * (m * (j : ℂ) ^ 2) * τ) = N := by
      congr 2; ring
    rw [hnum, hinv, hsub]
    field_simp
    ring
  have h1 := hsum_pair z₁ z₂ hz₁
  have h2 := hsum_pair z₂ z₁ hz₂'
  have hsym :
      (∑' j : ℤ, cexp (2 * π * I * (m * j * (z₂ + z₁)) + 2 * π * I * (m * (j : ℂ) ^ 2) * τ)) =
        ∑' j : ℤ, cexp (2 * π * I * (m * j * (z₁ + z₂)) + 2 * π * I * (m * (j : ℂ) ^ 2) * τ) :=
    tsum_congr fun j ↦ by congr 2; ring
  rw [hsym] at h2
  rw [appellPhi_def, appellPhi_def]
  linear_combination h2 - h1

/-- Negation identity for $\Phi^{[m,0]}_1$:
$\Phi^{[m,0]}_1(\tau, -z_1, -z_2, t) = \Phi^{[m,0]}_2(\tau, z_2, z_1, t)$. -/
theorem appellPhi1_zero_neg_pair (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi1 m 0 τ (-z₁) (-z₂) t = appellPhi2 m 0 τ z₂ z₁ t := by
  rw [appellPhi1_def, appellPhi2_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm1_def, appellPhiTerm2_def, Complex.ofReal_zero, zero_mul, add_zero,
    sub_zero]
  congr 2; congr 2; ring

/-- Negation identity for $\Phi^{[m,0]}_2$:
$\Phi^{[m,0]}_2(\tau, -z_1, -z_2, t) = \Phi^{[m,0]}_1(\tau, z_2, z_1, t)$. -/
theorem appellPhi2_zero_neg_pair (m : ℝ) (τ z₁ z₂ t : ℂ) :
    appellPhi2 m 0 τ (-z₁) (-z₂) t = appellPhi1 m 0 τ z₂ z₁ t := by
  rw [appellPhi2_def, appellPhi1_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [appellPhiTerm1_def, appellPhiTerm2_def, Complex.ofReal_zero, zero_mul, add_zero,
    sub_zero, neg_neg]
  congr 2; congr 2; ring

/-- Negation oddness of $\Phi^{[m,0]}(\tau, z_1, z_2, t)$ away from poles:
$\Phi^{[m,0]}(\tau, -z_1, -z_2, t) = -\Phi^{[m,0]}(\tau, z_1, z_2, t)$. -/
theorem appellPhi_zero_neg_pair {m : ℝ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi m 0 τ (-z₁) (-z₂) t = -appellPhi m 0 τ z₁ z₂ t := by
  rw [appellPhi_def, appellPhi1_zero_neg_pair, appellPhi2_zero_neg_pair, ← neg_sub,
    ← appellPhi_def, appellPhi_zero_swap hm hτ z₁ z₂ t hz₁ hz₂]

private lemma inv_mul_sub_div_one_sub {u : ℂ} (B : ℂ) (hu0 : u ≠ 0) (hu1 : 1 - u ≠ 0) :
    u⁻¹ * B / (1 - u) - B / (1 - u) = u⁻¹ * B := by
  field_simp

/-- Elliptic quasi-periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, t)$ in $z_1$ under
$z_1 \mapsto z_1 + \tau$ away from poles. -/
theorem appellPhi_one_zero_add_tau_left {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 0 τ (z₁ + τ) z₂ t = cexp (-2 * π * I * z₂) * appellPhi 1 0 τ z₁ z₂ t := by
  rw [appellPhi_eq_exp_mul_zero, appellPhi_eq_exp_mul_zero 1 0 τ z₁, mul_left_comm]
  congr 1
  have h1 :
      cexp (2 * π * I * z₂) * appellPhi1 1 0 τ (z₁ + τ) z₂ 0 - appellPhi1 1 0 τ z₁ z₂ 0 =
        ∑' k : ℤ, cexp (2 * π * I * ((k - 1) * z₁ + k * z₂ + ((k : ℂ) ^ 2 - k) * τ)) := by
    simp only [appellPhi1_def, mul_zero, Complex.exp_zero, one_mul, ← tsum_mul_left]
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun j ↦ cexp (2 * π * I * z₂) * appellPhiTerm1 1 0 τ (z₁ + τ) z₂ j)]
    have hs1 : Summable fun k : ℤ ↦
        cexp (2 * π * I * z₂) * appellPhiTerm1 1 0 τ (z₁ + τ) z₂ ((Equiv.subRight (1 : ℤ)) k) :=
      (Equiv.subRight (1 : ℤ)).summable_iff.mpr
        ((summable_appellPhiTerm1 one_pos hτ 0 (z₁ + τ) z₂).mul_left _)
    rw [← hs1.tsum_sub (summable_appellPhiTerm1 one_pos hτ 0 z₁ z₂)]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.subRight_apply, appellPhiTerm1_def, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero, Int.cast_sub, Int.cast_one]
    set w := cexp (2 * π * I * (z₁ + k * τ))
    set A := cexp (2 * π * I * (k * (z₁ + z₂)) + 2 * π * I * (k : ℂ) ^ 2 * τ)
    have hden : cexp (2 * π * I * (z₁ + τ + ((k : ℂ) - 1) * τ)) = w := by congr 2; ring
    have hnum1 :
        cexp (2 * π * I * z₂) *
            cexp (2 * π * I * (((k : ℂ) - 1) * (z₁ + τ + z₂)) +
              2 * π * I * ((k : ℂ) - 1) ^ 2 * τ) = w⁻¹ * A := by
      rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    have hnum2 :
        w⁻¹ * A = cexp (2 * π * I * ((k - 1) * z₁ + k * z₂ + ((k : ℂ) ^ 2 - k) * τ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    rw [← mul_div_assoc, hden, hnum1,
      inv_mul_sub_div_one_sub A (Complex.exp_ne_zero _) (sub_ne_zero.mpr (hz₁ k).symm), hnum2]
  have h2 :
      cexp (2 * π * I * z₂) * appellPhi2 1 0 τ (z₁ + τ) z₂ 0 - appellPhi2 1 0 τ z₁ z₂ 0 =
        ∑' k : ℤ, cexp (2 * π * I * ((k - 1) * z₁ + k * z₂ + ((k : ℂ) ^ 2 - k) * τ)) := by
    simp only [appellPhi2_def, mul_zero, Complex.exp_zero, one_mul, ← tsum_mul_left]
    rw [← ((summable_appellPhiTerm2 one_pos hτ 0 (z₁ + τ) z₂).mul_left _).tsum_sub
      (summable_appellPhiTerm2 one_pos hτ 0 z₁ z₂)]
    let e : ℤ ≃ ℤ :=
      { toFun := fun k ↦ 1 - k
        invFun := fun j ↦ 1 - j
        left_inv := fun k ↦ by ring
        right_inv := fun j ↦ by ring }
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [appellPhiTerm2_def, Complex.ofReal_one, one_mul, neg_one_mul, Complex.ofReal_zero,
      zero_mul, sub_zero, add_zero, e, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_one]
    set j : ℤ := 1 - k
    set u := cexp (2 * π * I * (-z₂ + j * τ))
    set B := cexp (2 * π * I * (-j * (z₁ + z₂)) + 2 * π * I * (j : ℂ) ^ 2 * τ)
    have hnum1 :
        cexp (2 * π * I * z₂) *
            cexp (2 * π * I * (-((1 - (k : ℂ)) * (z₁ + τ + z₂))) +
              2 * π * I * (1 - (k : ℂ)) ^ 2 * τ) = u⁻¹ * B := by
      rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; simp only [j, Int.cast_sub, Int.cast_one]; ring
    have hnum2 :
        cexp (2 * π * I * (-((1 - (k : ℂ)) * (z₁ + z₂))) +
            2 * π * I * (1 - (k : ℂ)) ^ 2 * τ) = B := by
      simp only [B, j, Int.cast_sub, Int.cast_one]; congr 2; ring
    have hden : cexp (2 * π * I * (-z₂ + (1 - (k : ℂ)) * τ)) = u := by
      simp only [u, j, Int.cast_sub, Int.cast_one]
    have hnum3 :
        u⁻¹ * B = cexp (2 * π * I * ((k - 1) * z₁ + k * z₂ + ((k : ℂ) ^ 2 - k) * τ)) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; simp only [j, Int.cast_sub, Int.cast_one]; ring
    rw [show -(1 - (k : ℂ)) * (z₁ + τ + z₂) = -((1 - (k : ℂ)) * (z₁ + τ + z₂)) by ring,
      show -(1 - (k : ℂ)) * (z₁ + z₂) = -((1 - (k : ℂ)) * (z₁ + z₂)) by ring,
      ← mul_div_assoc, hnum1, hnum2, hden,
      inv_mul_sub_div_one_sub B (Complex.exp_ne_zero _) (sub_ne_zero.mpr (hz₂ j).symm), hnum3]
  have hmul : cexp (2 * π * I * z₂) * appellPhi 1 0 τ (z₁ + τ) z₂ 0 = appellPhi 1 0 τ z₁ z₂ 0 := by
    rw [appellPhi_def, appellPhi_def]
    linear_combination h1 - h2
  rw [← hmul, ← mul_assoc, ← Complex.exp_add, show -2 * π * I * z₂ + 2 * π * I * z₂ = 0 by ring,
    Complex.exp_zero, one_mul]

/-- Elliptic quasi-periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, t)$ in $z_2$ under
$z_2 \mapsto z_2 + \tau$ away from poles. -/
theorem appellPhi_one_zero_add_tau_right {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ j : ℤ, cexp (2 * π * I * (z₁ + j * τ)) ≠ 1)
    (hz₂ : ∀ j : ℤ, cexp (2 * π * I * (-z₂ + j * τ)) ≠ 1) :
    appellPhi 1 0 τ z₁ (z₂ + τ) t = cexp (-2 * π * I * z₁) * appellPhi 1 0 τ z₁ z₂ t := by
  have hz₂' : ∀ j : ℤ, cexp (2 * π * I * (z₂ + j * τ)) ≠ 1 :=
    (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₂).mp hz₂
  have hz₁' : ∀ j : ℤ, cexp (2 * π * I * (-z₁ + j * τ)) ≠ 1 :=
    (forall_exp_two_pi_I_neg_add_mul_ne_one_iff τ z₁).mpr hz₁
  have hz₂τ : ∀ j : ℤ, cexp (2 * π * I * (-(z₂ + τ) + j * τ)) ≠ 1 := by
    intro j
    convert hz₂ (j - 1) using 2
    push_cast
    ring
  rw [← appellPhi_zero_swap one_pos hτ z₁ (z₂ + τ) t hz₁ hz₂τ,
    appellPhi_one_zero_add_tau_left hτ z₂ z₁ t hz₂' hz₁',
    appellPhi_zero_swap one_pos hτ z₁ z₂ t hz₁ hz₂]

end ModularForm
end
