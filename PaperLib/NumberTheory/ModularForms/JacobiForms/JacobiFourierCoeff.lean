module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiTheta
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

import all PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Holomorphic Jacobi Forms, Graded Positivity, and Fourier–Jacobi Contour Extraction

This module formalizes the hyperbolic Jacobi discriminant $\Delta_m(n, r) = 4 n m - r^2$,
its sign parity, congruence modulo $4m$, elliptic lattice-shift invariance, and graded
Lagrange–Cauchy–Schwarz positivity identity, followed by the $\mathbb{C}$-submodules of
holomorphic Jacobi forms $J_{k, m}$ and Jacobi cusp forms $J_{k, m}^{\mathrm{cusp}}$ inside
weak Jacobi forms $J_{k, m}^{\mathrm{wk}}$ (Eichler–Zagier 1985, Ch. I, §§1–2), classical
level-one modular lifts at index $0$, graded multiplication and power closure, and horizontal
Fourier–Jacobi integral extraction with Cauchy rectangular contour shifting and shifted
$q$-series uniqueness.

## Main declarations

- `JacobiForm.jacobiDisc`, `JacobiForm.jacobiDiscInt`: hyperbolic Jacobi discriminant
  $4 n m - r^2$ on $\mathbb{N} \times \mathbb{N} \times \mathbb{Z}$ and $\mathbb{Z}^3$.
- `JacobiForm.jacobiDisc_neg`, `JacobiForm.jacobiDiscInt_neg`,
  `JacobiForm.jacobiDisc_modEq_neg_sq`, `JacobiForm.jacobiDiscInt_elliptic_shift`,
  `JacobiForm.jacobiDisc_elliptic_shift`, `JacobiForm.jacobiDiscInt_mul_add_identity`,
  `JacobiForm.jacobiDisc_add_nonneg`, `JacobiForm.jacobiDisc_add_pos_right`: algebraic
  invariants and graded Lagrange–Cauchy–Schwarz positivity.
- `JacobiForm.IsHolomorphicJacobiForm`, `JacobiForm.IsJacobiCuspForm`,
  `JacobiForm.holomorphicJacobiSubmodule`, `JacobiForm.jacobiCuspSubmodule`: holomorphic
  Jacobi forms $J_{k, m}$ and Jacobi cusp forms $J_{k, m}^{\mathrm{cusp}}$ as predicates and
  $\mathbb{C}$-submodules.
- `JacobiForm.isHolomorphicJacobiForm_const`, `JacobiForm.isHolomorphicJacobiForm_of_modularForm`,
  `JacobiForm.isHolomorphicJacobiForm_eisensteinFour`,
  `JacobiForm.isHolomorphicJacobiForm_discriminant`, `JacobiForm.isJacobiCuspForm_zero_index_iff`:
  index-$0$ lifts and cusp characterization.
- `JacobiForm.isWeakJacobiExpansion_mul`, `JacobiForm.isWeakJacobiForm_mul`,
  `JacobiForm.isWeakJacobiForm_pow`, `JacobiForm.IsHolomorphicJacobiForm.mul`,
  `JacobiForm.IsHolomorphicJacobiForm.mul_cusp`: graded multiplication and power closure.
- `JacobiForm.isWeakJacobiForm_neg_z`, `JacobiForm.zFourier_coeff_integral`,
  `JacobiForm.integral_weakJacobi_tsum`, `JacobiForm.integral_periodic_shift_entire`,
  `JacobiForm.shifted_qSeries_eq_of_eq`: Fourier–Jacobi contour extraction and uniqueness.
-/

@[expose] public noncomputable section

open Complex Filter Finset MeasureTheory Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace JacobiForm

/-! ### 1. Hyperbolic Jacobi Discriminant and Lagrange–Cauchy–Schwarz Identity -/

/-- Hyperbolic Jacobi discriminant $\Delta_m(n, r) = 4 n m - r^2$ (`\label{def:jacobi-disc}`). -/
def jacobiDisc (m : ℕ) (n : ℕ) (r : ℤ) : ℤ :=
  4 * (n : ℤ) * (m : ℤ) - r ^ 2

/-- Explicit formula for `jacobiDisc` (`\label{def:jacobi-disc}`). -/
theorem jacobiDisc_def (m : ℕ) (n : ℕ) (r : ℤ) :
    jacobiDisc m n r = 4 * (n : ℤ) * (m : ℤ) - r ^ 2 :=
  rfl

/-- Integer-indexed Jacobi discriminant $\Delta(m, n, r) = 4 n m - r^2$
(`\label{def:jacobi-disc}`). -/
def jacobiDiscInt (m n r : ℤ) : ℤ :=
  4 * n * m - r ^ 2

/-- Coercion bridge between `jacobiDisc` and `jacobiDiscInt` (`\label{def:jacobi-disc}`). -/
theorem jacobiDisc_eq_jacobiDiscInt (m n : ℕ) (r : ℤ) :
    jacobiDisc m n r = jacobiDiscInt (m : ℤ) (n : ℤ) r :=
  rfl

/-- At index $m = 0$, $\Delta_0(n, r) = -r^2$ (`\label{def:jacobi-disc}`). -/
@[simp]
theorem jacobiDisc_zero_index (n : ℕ) (r : ℤ) : jacobiDisc 0 n r = -(r ^ 2) := by
  simp [jacobiDisc]

/-- At $n = 0$, $\Delta_m(0, r) = -r^2$ (`\label{def:jacobi-disc}`). -/
@[simp]
theorem jacobiDisc_zero_left (m : ℕ) (r : ℤ) : jacobiDisc m 0 r = -(r ^ 2) := by
  simp [jacobiDisc]

/-- At $r = 0$, $\Delta_m(n, 0) = 4 n m$ (`\label{def:jacobi-disc}`). -/
@[simp]
theorem jacobiDisc_zero_right (m n : ℕ) : jacobiDisc m n 0 = 4 * (n : ℤ) * (m : ℤ) := by
  simp [jacobiDisc]

/-- At $m = 0$, $\Delta(0, n, r) = -r^2$ (`\label{def:jacobi-disc}`). -/
@[simp]
theorem jacobiDiscInt_zero_left (n r : ℤ) : jacobiDiscInt 0 n r = -(r ^ 2) := by
  simp [jacobiDiscInt]

/-- At $r = 0$, $\Delta(m, n, 0) = 4 n m$ (`\label{def:jacobi-disc}`). -/
@[simp]
theorem jacobiDiscInt_zero_right (m n : ℤ) : jacobiDiscInt m n 0 = 4 * n * m := by
  simp [jacobiDiscInt]

/-- Sign parity $\Delta_m(n, -r) = \Delta_m(n, r)$ (`\label{prop:jacobi-disc-identities}`). -/
@[simp]
theorem jacobiDisc_neg (m n : ℕ) (r : ℤ) : jacobiDisc m n (-r) = jacobiDisc m n r := by
  simp [jacobiDisc]

/-- Sign parity $\Delta(m, n, -r) = \Delta(m, n, r)$ (`\label{prop:jacobi-disc-identities}`). -/
@[simp]
theorem jacobiDiscInt_neg (m n r : ℤ) : jacobiDiscInt m n (-r) = jacobiDiscInt m n r := by
  simp [jacobiDiscInt]

/-- Congruence $\Delta_m(n, r) \equiv -r^2 \pmod{4m}$ (`\label{prop:jacobi-disc-identities}`). -/
theorem jacobiDisc_modEq_neg_sq (m n : ℕ) (r : ℤ) :
    jacobiDisc m n r ≡ -(r ^ 2) [ZMOD 4 * (m : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(n : ℤ), ?_⟩
  simp only [jacobiDisc]
  ring

/-- Elliptic lattice-shift invariance of `jacobiDiscInt`
(`\label{prop:jacobi-disc-identities}`). -/
@[simp]
theorem jacobiDiscInt_elliptic_shift (m n r lam : ℤ) :
    jacobiDiscInt m (n + lam * r + m * lam ^ 2) (r + 2 * m * lam) = jacobiDiscInt m n r := by
  simp only [jacobiDiscInt]
  ring

/-- Elliptic lattice-shift invariance of `jacobiDisc` (`\label{prop:jacobi-disc-identities}`). -/
theorem jacobiDisc_elliptic_shift {m n n' : ℕ} {r r' lam : ℤ}
    (hr : r' = r + 2 * (m : ℤ) * lam)
    (hn : (n' : ℤ) = (n : ℤ) + lam * r + (m : ℤ) * lam ^ 2) :
    jacobiDisc m n' r' = jacobiDisc m n r := by
  rw [jacobiDisc_eq_jacobiDiscInt, jacobiDisc_eq_jacobiDiscInt, hr, hn]
  exact jacobiDiscInt_elliptic_shift (m : ℤ) (n : ℤ) r lam

/-- Graded Lagrange–Cauchy–Schwarz polynomial identity for `jacobiDiscInt`
(`\label{prop:jacobi-disc-identities}`). -/
theorem jacobiDiscInt_mul_add_identity (m₁ m₂ n₁ n₂ r₁ r₂ : ℤ) :
    m₁ * m₂ * jacobiDiscInt (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) =
      m₂ * (m₁ + m₂) * jacobiDiscInt m₁ n₁ r₁ +
        m₁ * (m₁ + m₂) * jacobiDiscInt m₂ n₂ r₂ +
        (m₂ * r₁ - m₁ * r₂) ^ 2 := by
  simp only [jacobiDiscInt]
  ring

/-- Graded non-negativity of `jacobiDisc` under index and exponent addition
(`\label{prop:jacobi-disc-identities}`). -/
theorem jacobiDisc_add_nonneg {m₁ m₂ n₁ n₂ : ℕ} {r₁ r₂ : ℤ}
    (h₁ : 0 ≤ jacobiDisc m₁ n₁ r₁) (h₂ : 0 ≤ jacobiDisc m₂ n₂ r₂) :
    0 ≤ jacobiDisc (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) := by
  by_cases hm₁ : m₁ = 0
  · subst hm₁
    have hr₁ : r₁ = 0 := by
      simp only [jacobiDisc_zero_index] at h₁
      nlinarith
    subst hr₁
    simp only [zero_add]
    simp only [jacobiDisc] at h₂ ⊢
    push_cast
    nlinarith
  · by_cases hm₂ : m₂ = 0
    · subst hm₂
      have hr₂ : r₂ = 0 := by
        simp only [jacobiDisc_zero_index] at h₂
        nlinarith
      subst hr₂
      simp only [add_zero]
      simp only [jacobiDisc] at h₁ ⊢
      push_cast
      nlinarith
    · have hm₁_pos : (0 : ℤ) < (m₁ : ℤ) := by omega
      have hm₂_pos : (0 : ℤ) < (m₂ : ℤ) := by omega
      have hprod_pos : (0 : ℤ) < (m₁ : ℤ) * (m₂ : ℤ) := mul_pos hm₁_pos hm₂_pos
      have hid := jacobiDiscInt_mul_add_identity (m₁ : ℤ) (m₂ : ℤ) (n₁ : ℤ) (n₂ : ℤ) r₁ r₂
      have hcast : jacobiDisc (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) =
          jacobiDiscInt ((m₁ : ℤ) + (m₂ : ℤ)) ((n₁ : ℤ) + (n₂ : ℤ)) (r₁ + r₂) := by
        simp [jacobiDisc, jacobiDiscInt]
      rw [hcast]
      have hnonneg : 0 ≤ (m₁ : ℤ) * (m₂ : ℤ) *
          jacobiDiscInt ((m₁ : ℤ) + (m₂ : ℤ)) ((n₁ : ℤ) + (n₂ : ℤ)) (r₁ + r₂) := by
        rw [hid]
        have hsq : 0 ≤ ((m₂ : ℤ) * r₁ - (m₁ : ℤ) * r₂) ^ 2 := sq_nonneg _
        have ht₁ : 0 ≤ (m₂ : ℤ) * ((m₁ : ℤ) + (m₂ : ℤ)) *
            jacobiDiscInt (m₁ : ℤ) (n₁ : ℤ) r₁ :=
          mul_nonneg (mul_nonneg hm₂_pos.le (by omega)) h₁
        have ht₂ : 0 ≤ (m₁ : ℤ) * ((m₁ : ℤ) + (m₂ : ℤ)) *
            jacobiDiscInt (m₂ : ℤ) (n₂ : ℤ) r₂ :=
          mul_nonneg (mul_nonneg hm₁_pos.le (by omega)) h₂
        linarith
      exact nonneg_of_mul_nonneg_right hnonneg hprod_pos

/-- Graded strict positivity of `jacobiDisc` when the second factor has strictly positive
discriminant (`\label{prop:jacobi-disc-identities}`). -/
theorem jacobiDisc_add_pos_right {m₁ m₂ n₁ n₂ : ℕ} {r₁ r₂ : ℤ}
    (h₁ : 0 ≤ jacobiDisc m₁ n₁ r₁) (h₂ : 0 < jacobiDisc m₂ n₂ r₂) :
    0 < jacobiDisc (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) := by
  have hm₂_ne : m₂ ≠ 0 := by
    intro hm₂
    subst hm₂
    simp only [jacobiDisc_zero_index] at h₂
    nlinarith [sq_nonneg r₂]
  by_cases hm₁ : m₁ = 0
  · subst hm₁
    have hr₁ : r₁ = 0 := by
      simp only [jacobiDisc_zero_index] at h₁
      nlinarith
    subst hr₁
    simp only [zero_add]
    simp only [jacobiDisc] at h₂ ⊢
    push_cast
    nlinarith
  · have hm₁_pos : (0 : ℤ) < (m₁ : ℤ) := by omega
    have hm₂_pos : (0 : ℤ) < (m₂ : ℤ) := by omega
    have hprod_pos : (0 : ℤ) < (m₁ : ℤ) * (m₂ : ℤ) := mul_pos hm₁_pos hm₂_pos
    have hid := jacobiDiscInt_mul_add_identity (m₁ : ℤ) (m₂ : ℤ) (n₁ : ℤ) (n₂ : ℤ) r₁ r₂
    have hcast : jacobiDisc (m₁ + m₂) (n₁ + n₂) (r₁ + r₂) =
        jacobiDiscInt ((m₁ : ℤ) + (m₂ : ℤ)) ((n₁ : ℤ) + (n₂ : ℤ)) (r₁ + r₂) := by
      simp [jacobiDisc, jacobiDiscInt]
    rw [hcast]
    have hpos : 0 < (m₁ : ℤ) * (m₂ : ℤ) *
        jacobiDiscInt ((m₁ : ℤ) + (m₂ : ℤ)) ((n₁ : ℤ) + (n₂ : ℤ)) (r₁ + r₂) := by
      rw [hid]
      have hsq : 0 ≤ ((m₂ : ℤ) * r₁ - (m₁ : ℤ) * r₂) ^ 2 := sq_nonneg _
      have ht₁ : 0 ≤ (m₂ : ℤ) * ((m₁ : ℤ) + (m₂ : ℤ)) *
          jacobiDiscInt (m₁ : ℤ) (n₁ : ℤ) r₁ :=
        mul_nonneg (mul_nonneg hm₂_pos.le (by omega)) h₁
      have ht₂ : 0 < (m₁ : ℤ) * ((m₁ : ℤ) + (m₂ : ℤ)) *
          jacobiDiscInt (m₂ : ℤ) (n₂ : ℤ) r₂ :=
        mul_pos (mul_pos hm₁_pos (by omega)) h₂
      linarith
    exact pos_of_mul_pos_right hpos hprod_pos.le

/-! ### 2. Holomorphic Jacobi Forms $J_{k,m}$ and Jacobi Cusp Forms $J_{k,m}^{\mathrm{cusp}}$ -/

/-- Explicit characterization of `TauCeti.IsWeakJacobiForm k m φ`
(`\label{prop:holomorphic-jacobi-algebra}`). -/
@[simp]
theorem isWeakJacobiForm_iff (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    TauCeti.IsWeakJacobiForm k m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
        φ (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
              ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * φ τ z) ∧
      (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
        φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z) ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ c :=
  Iff.rfl

private lemma neg_one_smul_uhp (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero, map_neg, map_one, map_zero,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- Sign symmetry $\varphi(\tau, -z) = (-1)^k \varphi(\tau, z)$ for every weak Jacobi form
(`\label{lem:jacobi-fourier-integral}`). -/
theorem isWeakJacobiForm_neg_z {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (τ : ℍ) (z : ℂ) :
    φ τ (-z) = (-1 : ℂ) ^ k * φ τ z := by
  have h := hφ.2.2.1 (-1 : SL(2, ℤ)) τ z
  rw [neg_one_smul_uhp] at h
  simpa [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), div_neg, div_one] using h

/-- Holomorphic Jacobi forms $J_{k, m}$ of weight $k \in \mathbb{Z}$ and index $m \in \mathbb{N}$
(`\label{def:holomorphic-jacobi-form}`). -/
def IsHolomorphicJacobiForm (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  TauCeti.IsWeakJacobiForm k m φ ∧
    ∃ c : ℕ → ℤ → ℂ,
      TauCeti.IsWeakJacobiExpansion φ c ∧
      ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0

/-- Jacobi cusp forms $J_{k, m}^{\mathrm{cusp}}$ of weight $k \in \mathbb{Z}$ and index
$m \in \mathbb{N}$ (`\label{def:holomorphic-jacobi-form}`). -/
def IsJacobiCuspForm (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  TauCeti.IsWeakJacobiForm k m φ ∧
    ∃ c : ℕ → ℤ → ℂ,
      TauCeti.IsWeakJacobiExpansion φ c ∧
      ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2 → c n r = 0

/-- Every holomorphic Jacobi form is a weak Jacobi form
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsHolomorphicJacobiForm k m φ) : TauCeti.IsWeakJacobiForm k m φ :=
  h.1

/-- Every Jacobi cusp form is a holomorphic Jacobi form
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsJacobiCuspForm.isHolomorphicJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiCuspForm k m φ) : IsHolomorphicJacobiForm k m φ := by
  obtain ⟨hwk, c, hc, hcusp⟩ := h
  exact ⟨hwk, c, hc, fun n r hlt ↦ hcusp n r hlt.le⟩

private lemma isWeakJacobiForm_zero_all (k : ℤ) (m : ℕ) :
    TauCeti.IsWeakJacobiForm k m 0 := by
  refine ⟨fun _ ↦ differentiableOn_const 0, fun _ ↦ differentiable_const 0, ?_, ?_, ?_⟩
  · intro _ _ _
    simp
  · intro _ _ _ _
    simp
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, ?_⟩
    · intro _ _
      simp [hasSum_zero]
    · intro _ _
      simp [hasSum_zero]

/-- The zero function lies in $J_{k, m}$ (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isHolomorphicJacobiForm_zero (k : ℤ) (m : ℕ) :
    IsHolomorphicJacobiForm k m 0 := by
  refine ⟨isWeakJacobiForm_zero_all k m, fun _ _ ↦ 0, ?_, fun _ _ _ ↦ rfl⟩
  refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
  · intro _ _
    simp [hasSum_zero]
  · intro _ _
    simp [hasSum_zero]

/-- The zero function lies in $J_{k, m}^{\mathrm{cusp}}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isJacobiCuspForm_zero (k : ℤ) (m : ℕ) :
    IsJacobiCuspForm k m 0 := by
  refine ⟨isWeakJacobiForm_zero_all k m, fun _ _ ↦ 0, ?_, fun _ _ _ ↦ rfl⟩
  refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
  · intro _ _
    simp [hasSum_zero]
  · intro _ _
    simp [hasSum_zero]

/-- Closure of `IsHolomorphicJacobiForm k m` under addition
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.add {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k m φ₁) (h₂ : IsHolomorphicJacobiForm k m φ₂) :
    IsHolomorphicJacobiForm k m (φ₁ + φ₂) := by
  obtain ⟨hwk₁, c₁, ⟨f₁, hf₁, hq₁⟩, hsupp₁⟩ := h₁
  obtain ⟨hwk₂, c₂, ⟨f₂, hf₂, hq₂⟩, hsupp₂⟩ := h₂
  have hwk : TauCeti.IsWeakJacobiForm k m (φ₁ + φ₂) := hwk₁.add hwk₂
  refine ⟨hwk, fun n r ↦ c₁ n r + c₂ n r, ?_, fun n r hlt ↦ ?_⟩
  · refine ⟨fun n z ↦ f₁ n z + f₂ n z, ?_, ?_⟩
    · intro n z
      simpa [add_mul] using (hf₁ n z).add (hf₂ n z)
    · intro τ z
      simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)
  · dsimp only
    rw [hsupp₁ n r hlt, hsupp₂ n r hlt, add_zero]

/-- Closure of `IsHolomorphicJacobiForm k m` under scalar multiplication
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsHolomorphicJacobiForm k m φ) (a : ℂ) :
    IsHolomorphicJacobiForm k m (a • φ) := by
  obtain ⟨hwk, c, ⟨f, hf, hq⟩, hsupp⟩ := h
  have hwka : TauCeti.IsWeakJacobiForm k m (a • φ) := hwk.smul a
  refine ⟨hwka, fun n r ↦ a * c n r, ?_, fun n r hlt ↦ ?_⟩
  · refine ⟨fun n z ↦ a * f n z, ?_, ?_⟩
    · intro n z
      simpa [mul_assoc] using (hf n z).mul_left a
    · intro τ z
      simpa [mul_assoc] using (hq τ z).mul_left a
  · dsimp only
    rw [hsupp n r hlt, mul_zero]

/-- Closure of `IsHolomorphicJacobiForm k m` under negation
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.neg {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsHolomorphicJacobiForm k m φ) :
    IsHolomorphicJacobiForm k m (-φ) := by
  simpa using h.smul (-1 : ℂ)

/-- Closure of `IsHolomorphicJacobiForm k m` under subtraction
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.sub {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k m φ₁) (h₂ : IsHolomorphicJacobiForm k m φ₂) :
    IsHolomorphicJacobiForm k m (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Closure of `IsJacobiCuspForm k m` under addition
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsJacobiCuspForm.add {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiCuspForm k m φ₁) (h₂ : IsJacobiCuspForm k m φ₂) :
    IsJacobiCuspForm k m (φ₁ + φ₂) := by
  obtain ⟨hwk₁, c₁, ⟨f₁, hf₁, hq₁⟩, hsupp₁⟩ := h₁
  obtain ⟨hwk₂, c₂, ⟨f₂, hf₂, hq₂⟩, hsupp₂⟩ := h₂
  have hwk : TauCeti.IsWeakJacobiForm k m (φ₁ + φ₂) := hwk₁.add hwk₂
  refine ⟨hwk, fun n r ↦ c₁ n r + c₂ n r, ?_, fun n r hle ↦ ?_⟩
  · refine ⟨fun n z ↦ f₁ n z + f₂ n z, ?_, ?_⟩
    · intro n z
      simpa [add_mul] using (hf₁ n z).add (hf₂ n z)
    · intro τ z
      simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)
  · dsimp only
    rw [hsupp₁ n r hle, hsupp₂ n r hle, add_zero]

/-- Closure of `IsJacobiCuspForm k m` under scalar multiplication
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsJacobiCuspForm.smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiCuspForm k m φ) (a : ℂ) :
    IsJacobiCuspForm k m (a • φ) := by
  obtain ⟨hwk, c, ⟨f, hf, hq⟩, hsupp⟩ := h
  have hwka : TauCeti.IsWeakJacobiForm k m (a • φ) := hwk.smul a
  refine ⟨hwka, fun n r ↦ a * c n r, ?_, fun n r hle ↦ ?_⟩
  · refine ⟨fun n z ↦ a * f n z, ?_, ?_⟩
    · intro n z
      simpa [mul_assoc] using (hf n z).mul_left a
    · intro τ z
      simpa [mul_assoc] using (hq τ z).mul_left a
  · dsimp only
    rw [hsupp n r hle, mul_zero]

/-- Closure of `IsJacobiCuspForm k m` under negation
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsJacobiCuspForm.neg {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiCuspForm k m φ) :
    IsJacobiCuspForm k m (-φ) := by
  simpa using h.smul (-1 : ℂ)

/-- Closure of `IsJacobiCuspForm k m` under subtraction
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsJacobiCuspForm.sub {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiCuspForm k m φ₁) (h₂ : IsJacobiCuspForm k m φ₂) :
    IsJacobiCuspForm k m (φ₁ - φ₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The $\mathbb{C}$-vector space $J_{k, m}$ of holomorphic Jacobi forms as a submodule of
$\mathbb{H} \to \mathbb{C} \to \mathbb{C}$ (`\label{def:holomorphic-jacobi-form}`). -/
def holomorphicJacobiSubmodule (k : ℤ) (m : ℕ) : Submodule ℂ (ℍ → ℂ → ℂ) where
  carrier := {φ | IsHolomorphicJacobiForm k m φ}
  zero_mem' := isHolomorphicJacobiForm_zero k m
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

/-- Membership in `holomorphicJacobiSubmodule k m` (`\label{def:holomorphic-jacobi-form}`). -/
@[simp]
theorem mem_holomorphicJacobiSubmodule_iff {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} :
    φ ∈ holomorphicJacobiSubmodule k m ↔ IsHolomorphicJacobiForm k m φ :=
  Iff.rfl

/-- The $\mathbb{C}$-vector space $J_{k, m}^{\mathrm{cusp}}$ of Jacobi cusp forms as a submodule of
$\mathbb{H} \to \mathbb{C} \to \mathbb{C}$ (`\label{def:holomorphic-jacobi-form}`). -/
def jacobiCuspSubmodule (k : ℤ) (m : ℕ) : Submodule ℂ (ℍ → ℂ → ℂ) where
  carrier := {φ | IsJacobiCuspForm k m φ}
  zero_mem' := isJacobiCuspForm_zero k m
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

/-- Membership in `jacobiCuspSubmodule k m` (`\label{def:holomorphic-jacobi-form}`). -/
@[simp]
theorem mem_jacobiCuspSubmodule_iff {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} :
    φ ∈ jacobiCuspSubmodule k m ↔ IsJacobiCuspForm k m φ :=
  Iff.rfl

/-- Submodule inclusion $J_{k, m}^{\mathrm{cusp}} \le J_{k, m}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem jacobiCuspSubmodule_le (k : ℤ) (m : ℕ) :
    jacobiCuspSubmodule k m ≤ holomorphicJacobiSubmodule k m := by
  intro φ h
  exact h.isHolomorphicJacobiForm

/-! ### 3. Index-$0$ Classical Modular Lifts and Graded Multiplication on Jacobi Series -/

/-- Every constant function $(\tau, z) \mapsto a$ lies in $J_{0, 0}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isHolomorphicJacobiForm_const (a : ℂ) :
    IsHolomorphicJacobiForm 0 0 (fun _ _ ↦ a) := by
  have hwk : TauCeti.IsWeakJacobiForm 0 0 (fun _ _ ↦ a) :=
    (TauCeti.isWeakJacobiForm_zero_iff 0 (fun _ _ ↦ a)).mpr
      (TauCeti.isWeakJacobiFormZero_const_zero_index a)
  refine ⟨hwk, fun n l ↦ if n = 0 ∧ l = 0 then a else 0,
    TauCeti.isWeakJacobiExpansion_const a, fun n r hlt ↦ ?_⟩
  have hr : r ≠ 0 := by
    intro hr0
    subst hr0
    omega
  simp [hr]

/-- Every constant function lies in `holomorphicJacobiSubmodule 0 0`
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem const_mem_holomorphicJacobiSubmodule (a : ℂ) :
    (fun _ _ ↦ a) ∈ holomorphicJacobiSubmodule 0 0 := by
  rw [mem_holomorphicJacobiSubmodule_iff]
  exact isHolomorphicJacobiForm_const a

private lemma exists_hasJacobiSeries_of_modularForm_SL {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ∃ a : ℕ → ℂ, a 0 = UpperHalfPlane.cuspFunction 1 f 0 ∧
      TauCeti.HasJacobiSeries (fun τ _ ↦ f τ) (fun n l ↦ if l = 0 then a n else 0) := by
  have hdiff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball 0 1) :=
    fun q hq ↦ (ModularFormClass.differentiableAt_cuspFunction f one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  obtain ⟨a, ha0, ha⟩ := TauCeti.hasJacobiSeries_of_differentiableOn_ball hdiff
  have heq : (fun (τ : ℍ) (_ : ℂ) ↦ UpperHalfPlane.cuspFunction 1 f (𝕢 (1 : ℝ) (τ : ℂ))) =
      fun τ _ ↦ f τ :=
    funext fun τ ↦ funext fun _ ↦
      SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL one_ne_zero
  exact ⟨a, ha0, heq ▸ ha⟩

/-- Every classical level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ lifts to a
$z$-independent holomorphic Jacobi form in $J_{k, 0}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isHolomorphicJacobiForm_of_modularForm {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsHolomorphicJacobiForm k 0 (fun τ _ ↦ f τ) := by
  obtain ⟨a, _, ha⟩ := exists_hasJacobiSeries_of_modularForm_SL f
  have hwk : TauCeti.IsWeakJacobiForm k 0 (fun τ _ ↦ f τ) := by
    refine ⟨fun _ ↦ UpperHalfPlane.mdifferentiable_iff.mp f.holo',
      fun τ ↦ differentiable_const (f τ), ?_, ?_, ⟨_, ha.isWeakJacobiExpansion⟩⟩
    · intro γ τ z
      have hmod := SlashInvariantForm.slash_action_eqn' f
        (⟨γ, rfl⟩ : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ) τ
      dsimp only
      rw [MulAction.compHom_smul_def, hmod]
      simp
    · intro _ _ _ _
      simp
  refine ⟨hwk, fun n l ↦ if l = 0 then a n else 0, ha.isWeakJacobiExpansion, fun n r hlt ↦ ?_⟩
  have hr : r ≠ 0 := by
    intro hr0
    subst hr0
    omega
  simp [hr]

/-- Membership of lifted level-one modular forms in `holomorphicJacobiSubmodule k 0`
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem modularForm_mem_holomorphicJacobiSubmodule {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (fun τ _ ↦ f τ) ∈ holomorphicJacobiSubmodule k 0 := by
  rw [mem_holomorphicJacobiSubmodule_iff]
  exact isHolomorphicJacobiForm_of_modularForm f

/-- Weight-$4$ Eisenstein series $E_4$ lifted to a non-zero holomorphic Jacobi form in $J_{4, 0}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isHolomorphicJacobiForm_eisensteinFour :
    IsHolomorphicJacobiForm 4 0 (fun τ _ ↦ ModularForm.E₄ τ) :=
  isHolomorphicJacobiForm_of_modularForm ModularForm.E₄

/-- Weight-$12$ modular discriminant $\Delta$ lifted to a non-zero holomorphic Jacobi form in
$J_{12, 0}$ (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isHolomorphicJacobiForm_discriminant :
    IsHolomorphicJacobiForm 12 0 (fun τ _ ↦ ModularForm.discriminant τ) :=
  isHolomorphicJacobiForm_of_modularForm (CuspForm.toModularFormₗ CuspForm.discriminant)

/-- The modular discriminant $\Delta$ admits a $z$-independent weak Jacobi expansion whose
$q^0$-coefficient vanishes (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem exists_isWeakJacobiExpansion_discriminant :
    ∃ a : ℕ → ℂ, a 0 = 0 ∧
      TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ ModularForm.discriminant τ)
        (fun n l ↦ if l = 0 then a n else 0) := by
  obtain ⟨a, _, ha⟩ :=
    exists_hasJacobiSeries_of_modularForm_SL (CuspForm.toModularFormₗ CuspForm.discriminant)
  have hexp : TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ ModularForm.discriminant τ)
      (fun n l ↦ if l = 0 then a n else 0) := ha.isWeakJacobiExpansion
  obtain ⟨f, hf, hq⟩ := ha.isWeakJacobiExpansion
  have hf0 : f 0 0 = a 0 := by
    have hs : HasSum (fun l : ℤ ↦ (if l = 0 then a 0 else 0) * exp (2 * π * I * (l : ℂ) * 0))
        (a 0) := by
      convert hasSum_single (f := fun l : ℤ ↦ (if l = 0 then a 0 else 0) *
        exp (2 * π * I * (l : ℂ) * 0)) (0 : ℤ) (fun l hl ↦ by simp [hl]) using 1
      simp
    exact (hf 0 0).unique hs
  have htend1 : Tendsto ModularForm.discriminant atImInfty (𝓝 (f 0 0)) :=
    UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
      simpa [smul_eq_mul] using hq τ 0
  have htend0 : Tendsto ModularForm.discriminant atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have ha0 : a 0 = 0 := by
    rw [← hf0]
    exact tendsto_nhds_unique htend1 htend0
  exact ⟨a, ha0, hexp⟩

/-- At index $m = 0$, the cusp condition $0 \le r^2$ forces $J_{k, 0}^{\mathrm{cusp}} = \{0\}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isJacobiCuspForm_zero_index_iff (k : ℤ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiCuspForm k 0 φ ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isJacobiCuspForm_zero k 0⟩
  obtain ⟨_, c, ⟨f, hf, hq⟩, hcusp⟩ := h
  have hc0 : ∀ (n : ℕ) (r : ℤ), c n r = 0 := by
    intro n r
    apply hcusp n r
    push_cast
    nlinarith [sq_nonneg r]
  have hf0 : ∀ (n : ℕ) (z : ℂ), f n z = 0 := by
    intro n z
    have hs : HasSum (fun l : ℤ ↦ c n l * exp (2 * π * I * (l : ℂ) * z)) 0 := by
      simp [hc0, hasSum_zero]
    exact (hf n z).unique hs
  funext τ z
  have hqs : HasSum (fun n : ℕ ↦ f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) 0 := by
    simp [hf0, hasSum_zero]
  exact (hq τ z).unique hqs

private lemma summable_norm_qSeries_aux {g : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n‖ := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simp [UpperHalfPlane.im_pos]⟩
  have hqsq : 𝕢 (1 : ℝ) (τ : ℂ) = 𝕢 (1 : ℝ) (τ' : ℂ) ^ 2 := by
    simp only [Function.Periodic.qParam, τ', Complex.ofReal_one, div_one, sq, ← Complex.exp_add]
    congr 1
    ring
  have hlt : ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ'
  have hbd : ∀ᶠ n : ℕ in cofinite, ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ ≤ 1 := by
    have ht := (ha τ').summable.tendsto_cofinite_zero.norm
    rw [norm_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hlt) (hbd.mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), hqsq, ← pow_mul, mul_comm 2 n, pow_mul, sq,
    ← mul_assoc, norm_mul, norm_pow]
  calc ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n
      ≤ 1 * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := by gcongr
    _ = ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := one_mul _

/-- Every everywhere-convergent bilateral exponential series
$\sum_{l \in \mathbb{Z}} a_l e^{2\pi i l z}$ converges absolutely at every $z \in \mathbb{C}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem summable_norm_jacobiZSeries {g : ℂ → ℂ} {a : ℤ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z)) (g z))
    (z : ℂ) :
    Summable fun l : ℤ ↦ ‖a l * exp (2 * π * I * (l : ℂ) * z)‖ := by
  let Y : ℝ := |z.im| + 1
  have hs_pos : Summable fun n : ℕ ↦ ‖a (n : ℤ) * exp (2 * π * I * (n : ℂ) * z)‖ := by
    have hsum := ((ha (-(Y : ℂ) * I)).summable).comp_injective Int.ofNat_injective
    have hbd : ∀ᶠ n : ℕ in cofinite,
        ‖a (n : ℤ) * exp (2 * π * I * (n : ℂ) * (-(Y : ℂ) * I))‖ ≤ 1 := by
      have ht := hsum.tendsto_cofinite_zero.norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (Real.exp (-(2 * π))) ^ n)
      (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])))
      (hbd.mono fun n hn ↦ ?_)
    have hre1 : (2 * (π : ℂ) * I * (n : ℂ) * (-(Y : ℂ) * I)).re = 2 * π * (n : ℝ) * Y := by
      have h : 2 * (π : ℂ) * I * (n : ℂ) * (-(Y : ℂ) * I) =
          ((2 * π * (n : ℝ) * Y : ℝ) : ℂ) := by
        push_cast
        linear_combination -2 * (π : ℂ) * (n : ℂ) * (Y : ℂ) * I_sq
      rw [h, Complex.ofReal_re]
    have hre2 : (2 * (π : ℂ) * I * (n : ℂ) * z).re = -(2 * π * (n : ℝ) * z.im) := by
      simp [Complex.mul_re]
    rw [norm_mul, Complex.norm_exp, hre1] at hn
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp, hre2,
      ← Real.exp_nat_mul]
    have hexp_le : Real.exp (-(2 * π * (n : ℝ) * z.im)) ≤
        Real.exp (2 * π * (n : ℝ) * Y) * Real.exp ((n : ℝ) * (-(2 * π))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ 2 * π * (n : ℝ) := by positivity
      have hmul : 2 * π * (n : ℝ) * (-z.im) ≤ 2 * π * (n : ℝ) * (Y - 1) :=
        mul_le_mul_of_nonneg_left (by simp only [Y, add_sub_cancel_right, neg_le_abs]) hnn
      linarith
    calc ‖a (n : ℤ)‖ * Real.exp (-(2 * π * (n : ℝ) * z.im))
        ≤ ‖a (n : ℤ)‖ * (Real.exp (2 * π * (n : ℝ) * Y) *
            Real.exp ((n : ℝ) * (-(2 * π)))) :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = (‖a (n : ℤ)‖ * Real.exp (2 * π * (n : ℝ) * Y)) *
            Real.exp ((n : ℝ) * (-(2 * π))) := by ring
      _ ≤ 1 * Real.exp ((n : ℝ) * (-(2 * π))) :=
          mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
      _ = Real.exp ((n : ℝ) * (-(2 * π))) := one_mul _
  have hs_neg : Summable fun n : ℕ ↦
      ‖a (-((n + 1 : ℕ) : ℤ)) * exp (2 * π * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * z)‖ := by
    have hinj : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) := by
      intro x y h
      dsimp only at h
      omega
    have hsum := ((ha ((Y : ℂ) * I)).summable).comp_injective hinj
    have hbd : ∀ᶠ n : ℕ in cofinite,
        ‖a (-((n + 1 : ℕ) : ℤ)) *
          exp (2 * π * I * (-((n + 1 : ℕ) : ℂ)) * ((Y : ℂ) * I))‖ ≤ 1 := by
      have ht := hsum.tendsto_cofinite_zero.norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun n h ↦ by
        simpa [Function.comp] using h.le
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ ↦ Real.exp (-(2 * π)) * (Real.exp (-(2 * π))) ^ n)
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _)
      (hbd.mono fun n hn ↦ ?_)
    have hre1 : (2 * (π : ℂ) * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * ((Y : ℂ) * I)).re =
        2 * π * ((n : ℝ) + 1) * Y := by
      have h : 2 * (π : ℂ) * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * ((Y : ℂ) * I) =
          ((2 * π * ((n : ℝ) + 1) * Y : ℝ) : ℂ) := by
        push_cast
        linear_combination -2 * (π : ℂ) * ((n : ℂ) + 1) * (Y : ℂ) * I_sq
      rw [h, Complex.ofReal_re]
    have hre2 : (2 * (π : ℂ) * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * z).re =
        2 * π * ((n : ℝ) + 1) * z.im := by
      simp [Complex.mul_re]
      ring
    have hcast : -((n + 1 : ℕ) : ℂ) = (-((n + 1 : ℕ) : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [norm_mul, Complex.norm_exp, hcast, hre1] at hn
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp, hre2,
      ← Real.exp_nat_mul, ← Real.exp_add]
    have hexp_le : Real.exp (2 * π * ((n : ℝ) + 1) * z.im) ≤
        Real.exp (2 * π * ((n : ℝ) + 1) * Y) *
          Real.exp (-(2 * π) + (n : ℝ) * (-(2 * π))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ 2 * π * ((n : ℝ) + 1) := by positivity
      have hmul : 2 * π * ((n : ℝ) + 1) * z.im ≤ 2 * π * ((n : ℝ) + 1) * (Y - 1) :=
        mul_le_mul_of_nonneg_left (by simp only [Y, add_sub_cancel_right, le_abs_self]) hnn
      linarith
    calc ‖a (-((n + 1 : ℕ) : ℤ))‖ * Real.exp (2 * π * ((n : ℝ) + 1) * z.im)
        ≤ ‖a (-((n + 1 : ℕ) : ℤ))‖ * (Real.exp (2 * π * ((n : ℝ) + 1) * Y) *
            Real.exp (-(2 * π) + (n : ℝ) * (-(2 * π)))) :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = (‖a (-((n + 1 : ℕ) : ℤ))‖ * Real.exp (2 * π * ((n : ℝ) + 1) * Y)) *
            Real.exp (-(2 * π) + (n : ℝ) * (-(2 * π))) := by ring
      _ ≤ 1 * Real.exp (-(2 * π) + (n : ℝ) * (-(2 * π))) :=
          mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
      _ = Real.exp (-(2 * π) + (n : ℝ) * (-(2 * π))) := one_mul _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hs_pos, ?_⟩
  rw [← summable_nat_add_iff 1]
  exact hs_neg.congr fun n ↦ by
    push_cast
    rfl

private lemma hasSum_int_exp_convolution {g₁ g₂ : ℂ → ℂ} {a b : ℤ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z)) (g₁ z))
    (hb : ∀ z : ℂ, HasSum (fun l : ℤ ↦ b l * exp (2 * π * I * (l : ℂ) * z)) (g₂ z))
    (z : ℂ) :
    HasSum (fun l : ℤ ↦ (∑' j : ℤ, a j * b (l - j)) * exp (2 * π * I * (l : ℂ) * z))
      (g₁ z * g₂ z) := by
  let u : ℤ → ℂ := fun j ↦ a j * exp (2 * π * I * (j : ℂ) * z)
  let v : ℤ → ℂ := fun k ↦ b k * exp (2 * π * I * (k : ℂ) * z)
  have hu : Summable fun j : ℤ ↦ ‖u j‖ := summable_norm_jacobiZSeries ha z
  have hv : Summable fun k : ℤ ↦ ‖v k‖ := summable_norm_jacobiZSeries hb z
  have hprod : Summable fun p : ℤ × ℤ ↦ u p.1 * v p.2 := summable_mul_of_summable_norm hu hv
  have htot : HasSum (fun p : ℤ × ℤ ↦ u p.1 * v p.2) (g₁ z * g₂ z) := by
    have hts := tsum_mul_tsum_of_summable_norm hu hv
    rw [(ha z).tsum_eq, (hb z).tsum_eq] at hts
    rw [hts]
    exact hprod.hasSum
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun q ↦ (q.1 + q.2, q.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hrot : HasSum (fun p : ℤ × ℤ ↦ u p.2 * v (p.1 - p.2)) (g₁ z * g₂ z) :=
    e.hasSum_iff.mpr htot
  have hfib : ∀ l : ℤ, Summable fun j : ℤ ↦ u j * v (l - j) := fun l ↦
    hrot.summable.comp_injective fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  have hsum_l := hrot.prod_fiberwise fun l ↦ (hfib l).hasSum
  refine hsum_l.congr_fun fun l ↦ ?_
  have hterm : ∀ j : ℤ,
      u j * v (l - j) = (a j * b (l - j)) * exp (2 * π * I * (l : ℂ) * z) := by
    intro j
    simp only [u, v]
    have hexp : exp (2 * π * I * (j : ℂ) * z) * exp (2 * π * I * ((l - j : ℤ) : ℂ) * z) =
        exp (2 * π * I * (l : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc a j * exp (2 * π * I * (j : ℂ) * z) *
            (b (l - j) * exp (2 * π * I * ((l - j : ℤ) : ℂ) * z))
        = (a j * b (l - j)) *
            (exp (2 * π * I * (j : ℂ) * z) * exp (2 * π * I * ((l - j : ℤ) : ℂ) * z)) := by ring
      _ = (a j * b (l - j)) * exp (2 * π * I * (l : ℂ) * z) := by rw [hexp]
  simp_rw [hterm, tsum_mul_right]

/-- Pointwise Cauchy–Laurent convolution of two weak Jacobi expansions
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isWeakJacobiExpansion_mul {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : TauCeti.IsWeakJacobiExpansion φ₁ c₁) (h₂ : TauCeti.IsWeakJacobiExpansion φ₂ c₂) :
    TauCeti.IsWeakJacobiExpansion (fun τ z ↦ φ₁ τ z * φ₂ τ z)
      (fun n l ↦ ∑ k ∈ Finset.range (n + 1), ∑' j : ℤ, c₁ k j * c₂ (n - k) (l - j)) := by
  obtain ⟨f₁, hf₁, hq₁⟩ := h₁
  obtain ⟨f₂, hf₂, hq₂⟩ := h₂
  refine ⟨fun n z ↦ ∑ k ∈ Finset.range (n + 1), f₁ k z * f₂ (n - k) z, ?_, ?_⟩
  · intro n z
    have hstep : ∀ k ∈ Finset.range (n + 1),
        HasSum (fun l : ℤ ↦ (∑' j : ℤ, c₁ k j * c₂ (n - k) (l - j)) *
          exp (2 * π * I * (l : ℂ) * z)) (f₁ k z * f₂ (n - k) z) :=
      fun k _ ↦ hasSum_int_exp_convolution (hf₁ k) (hf₂ (n - k)) z
    have hfin := hasSum_sum hstep
    refine hfin.congr_fun fun l ↦ ?_
    rw [Finset.sum_mul]
  · intro τ z
    have hs₁ := summable_norm_qSeries_aux (fun ξ ↦ hq₁ ξ z) τ
    have hs₂ := summable_norm_qSeries_aux (fun ξ ↦ hq₂ ξ z) τ
    have hprod := hasSum_sum_range_mul_of_summable_norm hs₁ hs₂
    rw [(hq₁ τ z).tsum_eq, (hq₂ τ z).tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : 𝕢 (1 : ℝ) (τ : ℂ) ^ n =
        𝕢 (1 : ℝ) (τ : ℂ) ^ k * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk']
    rw [hpow]
    ring

/-- Pointwise multiplication of weak Jacobi forms is graded in both weight and index
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isWeakJacobiForm_mul {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : TauCeti.IsWeakJacobiForm k₁ m₁ φ₁) (h₂ : TauCeti.IsWeakJacobiForm k₂ m₂ φ₂) :
    TauCeti.IsWeakJacobiForm (k₁ + k₂) (m₁ + m₂) (fun τ z ↦ φ₁ τ z * φ₂ τ z) := by
  obtain ⟨hτ₁, hz₁, hmod₁, hell₁, c₁, hc₁⟩ := h₁
  obtain ⟨hτ₂, hz₂, hmod₂, hell₂, c₂, hc₂⟩ := h₂
  refine ⟨fun z ↦ (hτ₁ z).mul (hτ₂ z), fun τ ↦ (hz₁ τ).mul (hz₂ τ), ?_, ?_,
    ⟨_, isWeakJacobiExpansion_mul hc₁ hc₂⟩⟩
  · intro γ τ z
    dsimp only
    have hden : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
    rw [hmod₁ γ τ z, hmod₂ γ τ z]
    have hzpow : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ (k₁ + k₂) =
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k₁ *
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k₂ :=
      zpow_add₀ hden k₁ k₂
    have hexp : exp (2 * π * I * (m₁ : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) *
        exp (2 * π * I * (m₂ : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
        exp (2 * π * I * ((m₁ + m₂ : ℕ) : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hzpow, ← hexp]
    ring
  · intro lam mu τ z
    dsimp only
    rw [hell₁ lam mu τ z, hell₂ lam mu τ z]
    have hexp : exp (-2 * π * I * (m₁ : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) *
        exp (-2 * π * I * (m₂ : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) =
        exp (-2 * π * I * ((m₁ + m₂ : ℕ) : ℂ) *
          ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring

/-- Graded power closure for weak Jacobi forms (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isWeakJacobiForm_pow {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (B : ℕ) :
    TauCeti.IsWeakJacobiForm ((B : ℤ) * k) (B * m) (fun τ z ↦ φ τ z ^ B) := by
  induction B with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact (isHolomorphicJacobiForm_const 1).isWeakJacobiForm
  | succ B ih =>
    have hmul := isWeakJacobiForm_mul ih hφ
    have hk : ((B : ℤ) * k + k) = (((B + 1 : ℕ) : ℤ) * k) := by
      push_cast
      ring
    have hm : B * m + m = (B + 1) * m := by ring
    rw [hk, hm] at hmul
    simpa [pow_succ] using hmul

/-- `TauCeti.jacobiPhiNegTwo` lies in $J_{-2, 1}^{\mathrm{wk}}$
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem isWeakJacobiForm_jacobiPhiNegTwo :
    TauCeti.IsWeakJacobiForm (-2) 1 TauCeti.jacobiPhiNegTwo := by
  obtain ⟨c, hc⟩ := TauCeti.exists_hasJacobiSeries_jacobiPhiNegTwo
  exact ⟨TauCeti.differentiableOn_jacobiPhiNegTwo_tau,
    TauCeti.differentiable_jacobiPhiNegTwo_z,
    TauCeti.jacobiPhiNegTwo_mod,
    TauCeti.jacobiPhiNegTwo_elliptic,
    ⟨c, hc.isWeakJacobiExpansion⟩⟩

/-- Graded product closure $J_{k_1, m_1} \times J_{k_2, m_2} \to J_{k_1 + k_2, m_1 + m_2}$
for holomorphic Jacobi forms (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.mul {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k₁ m₁ φ₁) (h₂ : IsHolomorphicJacobiForm k₂ m₂ φ₂) :
    IsHolomorphicJacobiForm (k₁ + k₂) (m₁ + m₂) (fun τ z ↦ φ₁ τ z * φ₂ τ z) := by
  obtain ⟨hwk₁, c₁, hc₁, hsupp₁⟩ := h₁
  obtain ⟨hwk₂, c₂, hc₂, hsupp₂⟩ := h₂
  refine ⟨isWeakJacobiForm_mul hwk₁ hwk₂,
    fun n l ↦ ∑ k ∈ Finset.range (n + 1), ∑' j : ℤ, c₁ k j * c₂ (n - k) (l - j),
    isWeakJacobiExpansion_mul hc₁ hc₂, fun n r hlt ↦ ?_⟩
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm_zero : ∀ j : ℤ, c₁ k j * c₂ (n - k) (r - j) = 0 := by
    intro j
    by_cases hj₁ : 4 * (k : ℤ) * (m₁ : ℤ) < j ^ 2
    · rw [hsupp₁ k j hj₁, zero_mul]
    · push Not at hj₁
      have hj₂ : 4 * ((n - k : ℕ) : ℤ) * (m₂ : ℤ) < (r - j) ^ 2 := by
        by_contra hle₂
        push Not at hle₂
        have hd₁ : 0 ≤ jacobiDisc m₁ k j := by
          simp only [jacobiDisc]
          linarith
        have hd₂ : 0 ≤ jacobiDisc m₂ (n - k) (r - j) := by
          simp only [jacobiDisc]
          linarith
        have hsum := jacobiDisc_add_nonneg hd₁ hd₂
        rw [Nat.add_sub_cancel' hk_le, show j + (r - j) = r by ring] at hsum
        simp only [jacobiDisc] at hsum
        linarith
      rw [hsupp₂ (n - k) (r - j) hj₂, mul_zero]
  simp [hterm_zero]

/-- Graded product closure on `HasJacobiSeries` expansions
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.mul_of_hasJacobiSeries {k₁ k₂ : ℤ} {m₁ m₂ : ℕ}
    {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k₁ m₁ φ₁) (h₂ : IsHolomorphicJacobiForm k₂ m₂ φ₂)
    (hc₁ : TauCeti.HasJacobiSeries φ₁ c₁) (hc₂ : TauCeti.HasJacobiSeries φ₂ c₂) :
    IsHolomorphicJacobiForm (k₁ + k₂) (m₁ + m₂) (fun τ z ↦ φ₁ τ z * φ₂ τ z) ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.HasJacobiSeries (fun τ z ↦ φ₁ τ z * φ₂ τ z) c :=
  ⟨h₁.mul h₂, hc₁.mul hc₂⟩

/-- Ideal-type product closure $J_{k_1, m_1} \times J_{k_2, m_2}^{\mathrm{cusp}} \to
J_{k_1 + k_2, m_1 + m_2}^{\mathrm{cusp}}$ (`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.mul_cusp {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k₁ m₁ φ₁) (h₂ : IsJacobiCuspForm k₂ m₂ φ₂) :
    IsJacobiCuspForm (k₁ + k₂) (m₁ + m₂) (fun τ z ↦ φ₁ τ z * φ₂ τ z) := by
  obtain ⟨hwk₁, c₁, hc₁, hsupp₁⟩ := h₁
  obtain ⟨hwk₂, c₂, hc₂, hsupp₂⟩ := h₂
  refine ⟨isWeakJacobiForm_mul hwk₁ hwk₂,
    fun n l ↦ ∑ k ∈ Finset.range (n + 1), ∑' j : ℤ, c₁ k j * c₂ (n - k) (l - j),
    isWeakJacobiExpansion_mul hc₁ hc₂, fun n r hle ↦ ?_⟩
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm_zero : ∀ j : ℤ, c₁ k j * c₂ (n - k) (r - j) = 0 := by
    intro j
    by_cases hj₁ : 4 * (k : ℤ) * (m₁ : ℤ) < j ^ 2
    · rw [hsupp₁ k j hj₁, zero_mul]
    · push Not at hj₁
      have hj₂ : 4 * ((n - k : ℕ) : ℤ) * (m₂ : ℤ) ≤ (r - j) ^ 2 := by
        by_contra hlt₂
        push Not at hlt₂
        have hd₁ : 0 ≤ jacobiDisc m₁ k j := by
          simp only [jacobiDisc]
          linarith
        have hd₂ : 0 < jacobiDisc m₂ (n - k) (r - j) := by
          simp only [jacobiDisc]
          linarith
        have hsum := jacobiDisc_add_pos_right hd₁ hd₂
        rw [Nat.add_sub_cancel' hk_le, show j + (r - j) = r by ring] at hsum
        simp only [jacobiDisc] at hsum
        linarith
      rw [hsupp₂ (n - k) (r - j) hj₂, mul_zero]
  simp [hterm_zero]

/-- Ideal-type product closure on `HasJacobiSeries` expansions
(`\label{prop:holomorphic-jacobi-algebra}`). -/
theorem IsHolomorphicJacobiForm.mul_cusp_of_hasJacobiSeries {k₁ k₂ : ℤ} {m₁ m₂ : ℕ}
    {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : IsHolomorphicJacobiForm k₁ m₁ φ₁) (h₂ : IsJacobiCuspForm k₂ m₂ φ₂)
    (hc₁ : TauCeti.HasJacobiSeries φ₁ c₁) (hc₂ : TauCeti.HasJacobiSeries φ₂ c₂) :
    IsJacobiCuspForm (k₁ + k₂) (m₁ + m₂) (fun τ z ↦ φ₁ τ z * φ₂ τ z) ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.HasJacobiSeries (fun τ z ↦ φ₁ τ z * φ₂ τ z) c :=
  ⟨h₁.mul_cusp h₂, hc₁.mul hc₂⟩

/-! ### 4. Horizontal Fourier–Jacobi Extraction, Contour Shift & Shifted $q$-Series Uniqueness -/

/-- Orthogonality $\int_0^1 e^{2\pi i k x}\,dx = \delta_{k, 0}$ for $k \in \mathbb{Z}$
(`\label{lem:jacobi-fourier-integral}`). -/
theorem integral_exp_int_unit (k : ℤ) :
    ∫ x in (0 : ℝ)..1, exp (2 * π * I * (k : ℂ) * (x : ℂ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ite_false]
    have hc : (2 * π * I * (k : ℂ) : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, Int.cast_ne_zero.mpr hk]
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ)) hc
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero] at h
    have hexp1 : exp (2 * π * I * (k : ℂ)) = 1 := by
      rw [mul_comm (2 * π * I), exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self, zero_div] at h
    exact h

/-- Horizontal Fourier coefficient extraction along $\mathrm{Im}\,z = y$ for an
everywhere-convergent bilateral exponential series (`\label{lem:jacobi-fourier-integral}`). -/
theorem zFourier_coeff_integral {g : ℂ → ℂ} {a : ℤ → ℂ}
    (ha : ∀ z : ℂ, HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z)) (g z))
    (l : ℤ) (y : ℝ) :
    a l * (Real.exp (-2 * π * (l : ℝ) * y) : ℂ) =
      ∫ x in (0 : ℝ)..1, g ((x : ℂ) + (y : ℂ) * I) * exp (-2 * π * I * (l : ℂ) * (x : ℂ)) := by
  set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let H : ℤ → ℝ → ℂ := fun j x ↦
    (a j * exp (2 * π * I * (j : ℂ) * ((x : ℂ) + (y : ℂ) * I))) *
      exp (-2 * π * I * (l : ℂ) * (x : ℂ))
  have hH_int : ∀ j : ℤ, Integrable (H j) μ := by
    intro j
    have hcont : Continuous (H j) := by
      dsimp only [H]
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs_y := summable_norm_jacobiZSeries ha ((y : ℂ) * I)
  have hH_norm : ∀ (j : ℤ) (x : ℝ),
      ‖H j x‖ = ‖a j * exp (2 * π * I * (j : ℂ) * ((y : ℂ) * I))‖ := by
    intro j x
    simp only [H, norm_mul, Complex.norm_exp]
    have hre1 : (2 * (π : ℂ) * I * (j : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re =
        (2 * (π : ℂ) * I * (j : ℂ) * ((y : ℂ) * I)).re := by
      simp [Complex.mul_re]
    have hre2 : (-2 * (π : ℂ) * I * (l : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre1, hre2, Real.exp_zero, mul_one]
  have hH_sum : Summable fun j : ℤ ↦ ∫ x, ‖H j x‖ ∂μ := by
    simp_rw [hH_norm]
    have hconst : ∀ j : ℤ,
        ∫ _x, ‖a j * exp (2 * π * I * (j : ℂ) * ((y : ℂ) * I))‖ ∂μ =
          ‖a j * exp (2 * π * I * (j : ℂ) * ((y : ℂ) * I))‖ := by
      intro j
      simp [μ, Measure.real, Real.volume_Ioc]
    simp_rw [hconst]
    exact hs_y
  have hH_pt : ∀ x : ℝ, ∑' j : ℤ, H j x =
      g ((x : ℂ) + (y : ℂ) * I) * exp (-2 * π * I * (l : ℂ) * (x : ℂ)) :=
    fun x ↦ ((ha ((x : ℂ) + (y : ℂ) * I)).mul_right _).tsum_eq
  have hH_term : ∀ j : ℤ, ∫ x, H j x ∂μ =
      if j = l then a l * (Real.exp (-2 * π * (l : ℝ) * y) : ℂ) else 0 := by
    intro j
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hre : ∀ x : ℝ, H j x = (a j * (Real.exp (-2 * π * (j : ℝ) * y) : ℂ)) *
        exp (2 * π * I * ((j - l : ℤ) : ℂ) * (x : ℂ)) := by
      intro x
      calc H j x
          = a j * (exp (2 * π * I * (j : ℂ) * ((x : ℂ) + (y : ℂ) * I)) *
              exp (-2 * π * I * (l : ℂ) * (x : ℂ))) := by
            simp only [H]
            ring
        _ = a j * (exp ((-2 * π * (j : ℝ) * y : ℝ) : ℂ) *
              exp (2 * π * I * ((j - l : ℤ) : ℂ) * (x : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            linear_combination 2 * π * (j : ℂ) * (y : ℂ) * Complex.I_sq
        _ = (a j * (Real.exp (-2 * π * (j : ℝ) * y) : ℂ)) *
              exp (2 * π * I * ((j - l : ℤ) : ℂ) * (x : ℂ)) := by
            rw [Complex.ofReal_exp]
            ring
    simp_rw [hre]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_unit]
    by_cases hjl : j = l
    · subst hjl
      simp
    · simp [hjl, sub_eq_zero.not.mpr hjl]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum
  simp_rw [hH_term, hH_pt] at h1
  rw [tsum_ite_eq] at h1
  exact h1

/-- Term-by-term Fourier–Jacobi $q$-series extraction $\int_0^1 \varphi(\tau, x) e^{-2\pi i r x} dx
= \sum_{n=0}^\infty c(n, r) q^n$ on $\{R |q(\tau)| < 1\}$
(`\label{lem:jacobi-fourier-integral}`). -/
theorem integral_weakJacobi_tsum {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hc : TauCeti.IsWeakJacobiExpansion φ c) {C R : ℝ} (hR : 0 ≤ R)
    (hcsum : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖)
    (hcbd_sum : ∀ n : ℕ, ∑' l : ℤ, ‖c n l‖ ≤ C * R ^ n)
    (r : ℤ) (τ : ℍ) (hτ : R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1) :
    ∫ x in (0 : ℝ)..1, φ τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) =
      ∑' n : ℕ, c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
  obtain ⟨f, hf, hq⟩ := hc
  have hf_real_cont : ∀ n : ℕ, Continuous fun x : ℝ ↦ f n (x : ℂ) := by
    intro n
    have hcont : Continuous fun x : ℝ ↦
        ∑' j : ℤ, c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ)) :=
      continuous_tsum (fun _ ↦ by fun_prop) (hcsum n) fun j x ↦ by
        rw [norm_mul, Complex.norm_exp,
          show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
          Real.exp_zero, mul_one]
    exact hcont.congr fun x ↦ (hf n (x : ℂ)).tsum_eq
  set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (f n (x : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) * exp (-2 * π * I * (r : ℂ) * (x : ℂ))
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (((hf_real_cont n).mul continuous_const).mul (by fun_prop)).continuousOn.integrableOn_Icc
      |>.mono_set Set.Ioc_subset_Icc_self
  have hF_bd : ∀ (n : ℕ) (x : ℝ), ‖F n x‖ ≤ C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by
    intro n x
    simp only [F, norm_mul, norm_pow]
    have hexp2 : ‖exp (-2 * π * I * (r : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hexp2, mul_one]
    have hf_le : ‖f n (x : ℂ)‖ ≤ C * R ^ n := by
      have hsn : Summable fun j : ℤ ↦ ‖c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ :=
        (hcsum n).congr fun j ↦ by
          rw [norm_mul, Complex.norm_exp,
            show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
            Real.exp_zero, mul_one]
      calc ‖f n (x : ℂ)‖ = ‖∑' j : ℤ, c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ := by
            rw [(hf n (x : ℂ)).tsum_eq]
        _ ≤ ∑' j : ℤ, ‖c n j * exp (2 * π * I * (j : ℂ) * (x : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsn
        _ = ∑' j : ℤ, ‖c n j‖ := tsum_congr fun j ↦ by
            rw [norm_mul, Complex.norm_exp,
              show (2 * π * I * (j : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
              Real.exp_zero, mul_one]
        _ ≤ C * R ^ n := hcbd_sum n
    calc ‖f n (x : ℂ)‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n
        ≤ (C * R ^ n) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n :=
          mul_le_mul_of_nonneg_right hf_le (by positivity)
      _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by
          rw [mul_pow]
          ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hτ).mul_left C)
    calc ∫ x, ‖F n x‖ ∂μ ≤ ∫ _x, C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n ∂μ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_bd n)
      _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by simp [μ, Measure.real, Real.volume_Ioc]
  have htsum_pt : ∀ x : ℝ, ∑' n : ℕ, F n x =
      φ τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) :=
    fun x ↦ ((hq τ (x : ℂ)).mul_right _).tsum_eq
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ = c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h0 := zFourier_coeff_integral (hf n) r 0
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
      zero_mul, add_zero] at h0
    have hpull : (∫ x in (0 : ℝ)..1, F n x) =
        𝕢 (1 : ℝ) (τ : ℂ) ^ n * ∫ x in (0 : ℝ)..1,
          f n (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [F]
        ring
    rw [hpull, ← h0, mul_comm]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [hterm, htsum_pt] at h1
  exact h1.symm

/-- Rectangular Cauchy contour shift for entire $1$-periodic functions
(`\label{lem:jacobi-fourier-integral}`). -/
theorem integral_periodic_shift_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hper : ∀ z : ℂ, g (z + 1) = g z) (w : ℂ) :
    ∫ x in (0 : ℝ)..1, g ((x : ℂ) + w) = ∫ x in (0 : ℝ)..1, g (x : ℂ) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    (1 + (w.im : ℂ) * I) (hg.differentiableOn.mono (Set.subset_univ _))
  have hw_re : (1 + (w.im : ℂ) * I).re = 1 := by simp
  have hw_im : (1 + (w.im : ℂ) * I).im = w.im := by simp
  rw [Complex.zero_re, Complex.zero_im, hw_re, hw_im] at hrect
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero, zero_add] at hrect
  have hvert : (∫ y in (0 : ℝ)..w.im, g (1 + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..w.im, g ((y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      rw [add_comm (1 : ℂ), hper ((y : ℂ) * I)]
  rw [hvert, add_sub_cancel_right] at hrect
  have him : (∫ x in (0 : ℝ)..1, g ((x : ℂ) + (w.im : ℂ) * I)) =
      ∫ x in (0 : ℝ)..1, g (x : ℂ) := (sub_eq_zero.mp hrect).symm
  have hperR : Function.Periodic (fun x : ℝ ↦ g ((x : ℂ) + (w.im : ℂ) * I)) 1 := by
    intro x
    simp only [Complex.ofReal_add, Complex.ofReal_one]
    rw [show (x : ℂ) + 1 + (w.im : ℂ) * I = ((x : ℂ) + (w.im : ℂ) * I) + 1 by ring, hper]
  have hre : (∫ x in (0 : ℝ)..1, g ((x : ℂ) + w)) =
      ∫ x in (0 : ℝ)..1, g ((x : ℂ) + (w.im : ℂ) * I) := by
    have h1 : (fun x : ℝ ↦ g ((x : ℂ) + w)) =
        fun x : ℝ ↦ g (((x + w.re : ℝ) : ℂ) + (w.im : ℂ) * I) := funext fun x ↦ by
      congr 1
      apply Complex.ext
      · simp
      · simp
    rw [h1, intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ ↦ g ((x : ℂ) + (w.im : ℂ) * I)) w.re]
    simpa [add_comm] using hperR.intervalIntegral_add_eq w.re 0
  rw [hre, him]

private lemma eq_of_qSeries_eq_large_im {a b : ℕ → ℂ} {C R : ℝ} (hR : 1 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ C * R ^ n) (hb : ∀ n, ‖b n‖ ≤ C * R ^ n)
    (heq : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n = ∑' n : ℕ, b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) :
    a = b := by
  let s : ℝ := Real.exp (-2 * π * R)
  have hs_pos : 0 < s := Real.exp_pos _
  have hRs_lt1 : R * s < 1 := by
    have hlt : R < Real.exp (2 * π * R) := by
      have h1 := Real.add_one_le_exp (2 * π * R)
      nlinarith [Real.two_le_pi]
    calc R * s < Real.exp (2 * π * R) * Real.exp (-2 * π * R) :=
          mul_lt_mul_of_pos_right hlt hs_pos
      _ = 1 := by
          rw [← Real.exp_add]
          norm_num
  let shift : ℍ → ℍ := fun τ ↦ ⟨(τ : ℂ) + (R : ℂ) * I, by
    have hpos := τ.2
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith⟩
  have hq_shift : ∀ τ : ℍ, 𝕢 (1 : ℝ) (shift τ : ℂ) = (s : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) := by
    intro τ
    dsimp only [Function.Periodic.qParam, shift, s]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_one, div_one]
    push_cast
    linear_combination 2 * π * (R : ℂ) * Complex.I_sq
  have hnorm_shift : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (shift τ : ℂ)‖ < 1 := by
    intro τ
    rw [hq_shift, norm_mul, Complex.norm_of_nonneg hs_pos.le]
    have hq_lt1 : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
      simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    calc R * (s * ‖𝕢 (1 : ℝ) (τ : ℂ)‖)
        ≤ R * (s * 1) := by gcongr
      _ = R * s := by ring
      _ < 1 := hRs_lt1
  have hhasSum : ∀ (u : ℕ → ℂ), (∀ n, ‖u n‖ ≤ C * R ^ n) →
      ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (u n * (s : ℂ) ^ n) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        (∑' n : ℕ, u n * 𝕢 (1 : ℝ) (shift τ : ℂ) ^ n) := by
    intro u hu τ
    have hterm : (fun n : ℕ ↦ (u n * (s : ℂ) ^ n) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) =
        fun n : ℕ ↦ u n * 𝕢 (1 : ℝ) (shift τ : ℂ) ^ n := funext fun n ↦ by
      rw [hq_shift, mul_pow]
      ring
    rw [hterm]
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) (hnorm_shift τ)).mul_left C)).of_norm.hasSum
    rw [norm_mul, norm_pow]
    calc ‖u n‖ * ‖𝕢 (1 : ℝ) (shift τ : ℂ)‖ ^ n
        ≤ (C * R ^ n) * ‖𝕢 (1 : ℝ) (shift τ : ℂ)‖ ^ n :=
          mul_le_mul_of_nonneg_right (hu n) (by positivity)
      _ = C * (R * ‖𝕢 (1 : ℝ) (shift τ : ℂ)‖) ^ n := by
          rw [mul_pow]
          ring
  let g : ℍ → ℂ := fun τ ↦ ∑' n : ℕ, a n * 𝕢 (1 : ℝ) (shift τ : ℂ) ^ n
  have hexp_a : TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ g τ)
      (fun n l ↦ if l = 0 then a n * (s : ℂ) ^ n else 0) := by
    refine ⟨fun n _ ↦ a n * (s : ℂ) ^ n, fun n z ↦ ?_, fun τ _ ↦ hhasSum a ha τ⟩
    convert hasSum_single (f := fun l : ℤ ↦ (if l = 0 then a n * (s : ℂ) ^ n else 0) *
      exp (2 * π * I * (l : ℂ) * z)) (0 : ℤ) (fun l hl ↦ by simp [hl]) using 1
    simp
  have hexp_b : TauCeti.IsWeakJacobiExpansion (fun τ _ ↦ g τ)
      (fun n l ↦ if l = 0 then b n * (s : ℂ) ^ n else 0) := by
    refine ⟨fun n _ ↦ b n * (s : ℂ) ^ n, fun n z ↦ ?_, fun τ _ ↦ ?_⟩
    · convert hasSum_single (f := fun l : ℤ ↦ (if l = 0 then b n * (s : ℂ) ^ n else 0) *
        exp (2 * π * I * (l : ℂ) * z)) (0 : ℤ) (fun l hl ↦ by simp [hl]) using 1
      simp
    · simpa only [g, heq (shift τ) (hnorm_shift τ)] using hhasSum b hb τ
  have huniq := hexp_a.unique hexp_b
  funext n
  have hn := congrFun (congrFun huniq n) 0
  simp only [ite_true] at hn
  exact mul_right_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hs_pos.ne')) hn

/-- Shifted $q$-series coefficient identification on $\{R |q(\tau)| < 1\}$ via weak Jacobi
expansion uniqueness (`\label{lem:jacobi-fourier-integral}`). -/
theorem shifted_qSeries_eq_of_eq {u v : ℕ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hu : ∀ n, ‖u n‖ ≤ C * R ^ n) (hv : ∀ n, ‖v n‖ ≤ C * R ^ n) (d : ℕ)
    (heq : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, u n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n =
        𝕢 (1 : ℝ) (τ : ℂ) ^ d * ∑' n : ℕ, v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) :
    (∀ n < d, u n = 0) ∧ (∀ n : ℕ, u (n + d) = v n) := by
  let b : ℕ → ℂ := fun n ↦ if d ≤ n then v (n - d) else 0
  have hb_bd : ∀ n : ℕ, ‖b n‖ ≤ C * R ^ n := by
    intro n
    simp only [b]
    split_ifs with hdn
    · exact (hv (n - d)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (Nat.sub_le n d)) hC)
    · rw [norm_zero]
      positivity
  have hub : u = b := by
    refine eq_of_qSeries_eq_large_im hR hu hb_bd fun τ hτ ↦ ?_
    rw [heq τ hτ]
    have hsum_v : Summable fun n : ℕ ↦ v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_mul, norm_pow]
        calc ‖v n‖ * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n ≤ (C * R ^ n) * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ ^ n :=
              mul_le_mul_of_nonneg_right (hv n) (by positivity)
          _ = C * (R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖) ^ n := by
              rw [mul_pow]
              ring)
        ((summable_geometric_of_lt_one (by positivity) hτ).mul_left C)).of_norm
    have hshift : HasSum (fun n : ℕ ↦ b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        (𝕢 (1 : ℝ) (τ : ℂ) ^ d * ∑' n : ℕ, v n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) := by
      rw [← hasSum_nat_add_iff' d]
      have hzero : ∑ i ∈ Finset.range d, b i * 𝕢 (1 : ℝ) (τ : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [b, Finset.mem_range] at hi ⊢
          simp only [show ¬ (d ≤ i) by omega, ite_false, zero_mul]
      rw [hzero, sub_zero]
      refine (hsum_v.hasSum.mul_left (𝕢 (1 : ℝ) (τ : ℂ) ^ d)).congr_fun fun n ↦ ?_
      simp only [b, show d ≤ n + d by omega, ite_true, Nat.add_sub_cancel, pow_add]
      ring
    exact hshift.tsum_eq.symm
  refine ⟨fun n hlt ↦ ?_, fun n ↦ ?_⟩
  · have h := congrFun hub n
    simp only [b, show ¬ (d ≤ n) by omega, ite_false] at h
    exact h
  · have h := congrFun hub (n + d)
    simp only [b, show d ≤ n + d by omega, ite_true, Nat.add_sub_cancel] at h
    exact h

end JacobiForm
