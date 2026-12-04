module

public import PaperLib.NumberTheory.ModularForms.JacobiForms.HeisenbergJacobiGroup
public import PaperLib.NumberTheory.ModularForms.JacobiForms.JacobiSlashAction
public import PaperLib.NumberTheory.ModularForms.JacobiForms.JacobiCoeffPeriodicity
public import PaperLib.NumberTheory.ModularForms.JacobiForms.IndexThetaSeries
public import PaperLib.NumberTheory.ModularForms.JacobiForms.ThetaDecomposition

import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiEquiv
import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiGenerators
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Eichler–Zagier Theory of Jacobi Forms and Analytic Theta Decomposition

Synthesis of M. Eichler and D. Zagier (*The Theory of Jacobi Forms*, Progress in Mathematics,
Vol. 55, Birkhäuser, 1985, Ch. I, §§1–2, §5 and Ch. II, §5): the bigraded right slash action of
$G^J(\mathbb{Z}) = \mathrm{SL}_2(\mathbb{Z}) \ltimes H^{\mathrm{pol}}(\mathbb{Z})$ and its Klingen
embedding into $\mathrm{Sp}_4(\mathbb{Z})$, semidirect characterizations of $J_{k,m}^{\mathrm{wk}}$,
$J_{k,m}$, and $J_{k,m}^{\mathrm{cusp}}$, sub-exponential $\ell^1$ Fourier bounds across arbitrary
cusp heights $H > 0$, Eichler–Zagier Theorem 5.1 (`jacobiThetaExpansion`,
`holomorphicThetaComponents`), Kohnen plus-space reduction, and higher-index sharpness.
-/

@[expose] public noncomputable section

open Complex Filter Finset Function MeasureTheory Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace JacobiForm

/-! ### 1. Integral Jacobi Group Right Slash Action (`\label{subsec:ez-jacobi-group-slash}`) -/

/-- Weight-$k$, index-$m$ right slash operator $\varphi \mid_{k, m} g$ of $G^J(\mathbb{Z})$ on
$\mathbb{H} \to \mathbb{C} \to \mathbb{C}$, retaining the central phase $e(m\kappa)$
(`\label{def:ez-jacobi-group-slash}`). -/
def jacobiGroupSlash (k m : ℤ) (g : JacobiGroup ℤ) (φ : ℍ → ℂ → ℂ) : ℍ → ℂ → ℂ :=
  fun τ z ↦ jacobiExp ((m : ℂ) * (g.kap : ℂ)) *
    ellipticSlash m g.lam g.mu (modularSlash k m g.mat φ) τ z

/-- Pointwise evaluation of `jacobiGroupSlash` (`\label{def:ez-jacobi-group-slash}`). -/
@[simp]
theorem jacobiGroupSlash_apply (k m : ℤ) (g : JacobiGroup ℤ) (φ : ℍ → ℂ → ℂ) (τ : ℍ) (z : ℂ) :
    jacobiGroupSlash k m g φ τ z = jacobiExp ((m : ℂ) * (g.kap : ℂ)) *
      ellipticSlash m g.lam g.mu (modularSlash k m g.mat φ) τ z := rfl

/-- Reduction of `jacobiGroupSlash` via $e(m\kappa) = 1$ (`\label{def:ez-jacobi-group-slash}`). -/
theorem jacobiGroupSlash_eq_elliptic_modular (k m : ℤ) (g : JacobiGroup ℤ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m g φ = ellipticSlash m g.lam g.mu (modularSlash k m g.mat φ) := by
  ext τ z
  rw [jacobiGroupSlash_apply, ← Int.cast_mul, jacobiExp_intCast, one_mul]

/-- Action of `JacobiGroup.ofSL2` (`\label{def:ez-jacobi-group-slash}`). -/
@[simp]
theorem jacobiGroupSlash_ofSL2 (k m : ℤ) (M : SL(2, ℤ)) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m (JacobiGroup.ofSL2 M) φ = modularSlash k m M φ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, JacobiGroup.ofSL2_mat, JacobiGroup.ofSL2_lam,
    JacobiGroup.ofSL2_mu, ellipticSlash_zero]

/-- Action of `JacobiGroup.ofHeisenberg` (`\label{def:ez-jacobi-group-slash}`). -/
@[simp]
theorem jacobiGroupSlash_ofHeisenberg (k m : ℤ) (h : PolarizedHeisenberg ℤ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m (JacobiGroup.ofHeisenberg h) φ = ellipticSlash m h.lam h.mu φ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, JacobiGroup.ofHeisenberg_mat,
    JacobiGroup.ofHeisenberg_lam, JacobiGroup.ofHeisenberg_mu, modularSlash_one]

/-- Trivial action of `PolarizedHeisenberg.centerEmb` (`\label{def:ez-jacobi-group-slash}`). -/
theorem jacobiGroupSlash_centerEmb (k m : ℤ) (x : Multiplicative ℤ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m (JacobiGroup.ofHeisenberg (PolarizedHeisenberg.centerEmb x)) φ = φ := by
  rw [jacobiGroupSlash_ofHeisenberg, PolarizedHeisenberg.centerEmb_lam,
    PolarizedHeisenberg.centerEmb_mu, ellipticSlash_zero]

/-- Identity law $\varphi \mid_{k, m} 1 = \varphi$ (`\label{thm:ez-jacobi-group-right-action}`). -/
@[simp]
theorem jacobiGroupSlash_one (k m : ℤ) (φ : ℍ → ℂ → ℂ) : jacobiGroupSlash k m 1 φ = φ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, JacobiGroup.one_mat, JacobiGroup.one_lam,
    JacobiGroup.one_mu, modularSlash_one, ellipticSlash_zero]

/-- Right-action composition law $\varphi \mid_{k, m} (g_1 g_2) =
(\varphi \mid_{k, m} g_1) \mid_{k, m} g_2$ (`\label{thm:ez-jacobi-group-right-action}`). -/
theorem jacobiGroupSlash_mul (k m : ℤ) (g₁ g₂ : JacobiGroup ℤ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m (g₁ * g₂) φ = jacobiGroupSlash k m g₂ (jacobiGroupSlash k m g₁ φ) := by
  rw [jacobiGroupSlash_eq_elliptic_modular, jacobiGroupSlash_eq_elliptic_modular,
    jacobiGroupSlash_eq_elliptic_modular, JacobiGroup.mul_mat, JacobiGroup.mul_lam,
    JacobiGroup.mul_mu, modularSlash_mul, ellipticSlash_comp]
  congr 1
  exact modularSlash_ellipticSlash_intertwine k m g₂.mat g₁.lam g₁.mu (modularSlash k m g₁.mat φ)

/-- Right-action inverse cancellation (`\label{thm:ez-jacobi-group-right-action}`). -/
@[simp]
theorem jacobiGroupSlash_inv_cancel (k m : ℤ) (g : JacobiGroup ℤ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m g⁻¹ (jacobiGroupSlash k m g φ) = φ := by
  rw [← jacobiGroupSlash_mul, mul_inv_cancel, jacobiGroupSlash_one]

/-- Zero preservation under `jacobiGroupSlash` (`\label{thm:ez-jacobi-group-right-action}`). -/
@[simp]
theorem jacobiGroupSlash_zero (k m : ℤ) (g : JacobiGroup ℤ) : jacobiGroupSlash k m g 0 = 0 := by
  rw [jacobiGroupSlash_eq_elliptic_modular, modularSlash_zero, ellipticSlash_zero_fn]

/-- Additivity of `jacobiGroupSlash` (`\label{thm:ez-jacobi-group-right-action}`). -/
@[simp]
theorem jacobiGroupSlash_add (k m : ℤ) (g : JacobiGroup ℤ) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m g (φ₁ + φ₂) = jacobiGroupSlash k m g φ₁ + jacobiGroupSlash k m g φ₂ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, jacobiGroupSlash_eq_elliptic_modular,
    jacobiGroupSlash_eq_elliptic_modular, modularSlash_add, ellipticSlash_add_fn]

/-- Scalar homogeneity of `jacobiGroupSlash` (`\label{thm:ez-jacobi-group-right-action}`). -/
@[simp]
theorem jacobiGroupSlash_smul (k m : ℤ) (g : JacobiGroup ℤ) (α : ℂ) (φ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash k m g (α • φ) = α • jacobiGroupSlash k m g φ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, jacobiGroupSlash_eq_elliptic_modular,
    modularSlash_smul, ellipticSlash_smul]

/-- Bigraded multiplicativity of `jacobiGroupSlash` (`\label{thm:ez-jacobi-group-right-action}`). -/
theorem jacobiGroupSlash_graded_mul (k₁ k₂ m₁ m₂ : ℤ) (g : JacobiGroup ℤ) (φ₁ φ₂ : ℍ → ℂ → ℂ) :
    jacobiGroupSlash (k₁ + k₂) (m₁ + m₂) g (φ₁ * φ₂) =
      jacobiGroupSlash k₁ m₁ g φ₁ * jacobiGroupSlash k₂ m₂ g φ₂ := by
  rw [jacobiGroupSlash_eq_elliptic_modular, jacobiGroupSlash_eq_elliptic_modular,
    jacobiGroupSlash_eq_elliptic_modular, modularSlash_graded_mul, ellipticSlash_graded_mul]

/-- Klingen parabolic embedding of $G^J(\mathbb{Z})$ as a proper subgroup of unit-similitude
elements in $\mathrm{GSp}_4(\mathbb{Z})$ (`\label{thm:ez-jacobi-group-right-action}`). -/
theorem jacobiGroup_klingen_sp4_embedding :
    Injective (jacobiToGSp4 (R := ℤ)) ∧
      (∀ g : JacobiGroup ℤ, SiegelGSp4.similitude (jacobiToGSp4 g) = 1) ∧
      ∃ h : SiegelGSp4.GSp4 ℤ, SiegelGSp4.similitude h = 1 ∧
        h ∉ (jacobiToGSp4 (R := ℤ)).range :=
  ⟨jacobiToGSp4_injective, similitude_jacobiToGSp4, exists_sp4_notMem_range_jacobiToGSp4_int⟩

/-- Order sharpness on $\iota(S)\iota(T)$ (`\label{thm:ez-jacobi-group-right-action}`). -/
theorem jacobiGroupSlash_right_order_sharp_ST :
    jacobiGroupSlash 0 1
        (JacobiGroup.ofSL2 ModularGroup.S * JacobiGroup.ofSL2 ModularGroup.T) (fun _ _ ↦ 1) ≠
      jacobiGroupSlash 0 1 (JacobiGroup.ofSL2 ModularGroup.S)
        (jacobiGroupSlash 0 1 (JacobiGroup.ofSL2 ModularGroup.T) (fun _ _ ↦ 1)) := by
  rw [← map_mul JacobiGroup.ofSL2 ModularGroup.S ModularGroup.T, jacobiGroupSlash_ofSL2,
    jacobiGroupSlash_ofSL2, jacobiGroupSlash_ofSL2]
  exact modularSlash_not_left_mul_ST

/-! ### 2. Jacobi Group Invariance Characterization (`\label{subsec:ez-group-char}`) -/

/-- Invariance on $G^J(\mathbb{Z})$ (`\label{def:ez-jacobi-group-invariance}`). -/
def IsJacobiGroupInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  ∀ g : JacobiGroup ℤ, jacobiGroupSlash k (m : ℤ) g φ = φ

/-- Unfolding iff for `IsJacobiGroupInvariant` (`\label{def:ez-jacobi-group-invariance}`). -/
@[simp]
theorem isJacobiGroupInvariant_iff (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiGroupInvariant k m φ ↔ ∀ g : JacobiGroup ℤ, jacobiGroupSlash k (m : ℤ) g φ = φ :=
  Iff.rfl

/-- Equivalence with `IsJacobiSlashInvariant` (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiGroupInvariant_iff_isJacobiSlashInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiGroupInvariant k m φ ↔ IsJacobiSlashInvariant k m φ := by
  rw [isJacobiGroupInvariant_iff, isJacobiSlashInvariant_iff]
  refine ⟨fun h ↦ ⟨fun γ ↦ ?_, fun lam mu ↦ ?_⟩, fun ⟨hmod, hell⟩ g ↦ ?_⟩
  · simpa only [jacobiGroupSlash_ofSL2] using h (JacobiGroup.ofSL2 γ)
  · simpa only [jacobiGroupSlash_ofHeisenberg] using h (JacobiGroup.ofHeisenberg ⟨lam, mu, 0⟩)
  · rw [jacobiGroupSlash_eq_elliptic_modular, hmod g.mat, hell g.lam g.mu]

/-- Zero is $G^J(\mathbb{Z})$-invariant (`\label{def:ez-jacobi-group-invariance}`). -/
theorem isJacobiGroupInvariant_zero (k : ℤ) (m : ℕ) : IsJacobiGroupInvariant k m 0 :=
  (isJacobiGroupInvariant_iff_isJacobiSlashInvariant k m 0).mpr (isJacobiSlashInvariant_zero k m)

/-- Constants are $G^J(\mathbb{Z})$-invariant (`\label{def:ez-jacobi-group-invariance}`). -/
theorem isJacobiGroupInvariant_const (a : ℂ) : IsJacobiGroupInvariant 0 0 (fun _ _ ↦ a) :=
  (isJacobiGroupInvariant_iff_isJacobiSlashInvariant 0 0 _).mpr (isJacobiSlashInvariant_const a)

/-- Additive closure of `IsJacobiGroupInvariant` (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem IsJacobiGroupInvariant.add {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiGroupInvariant k m φ₁) (h₂ : IsJacobiGroupInvariant k m φ₂) :
    IsJacobiGroupInvariant k m (φ₁ + φ₂) :=
  fun g ↦ by rw [jacobiGroupSlash_add, h₁ g, h₂ g]

/-- Scalar closure of `IsJacobiGroupInvariant` (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem IsJacobiGroupInvariant.smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsJacobiGroupInvariant k m φ) (α : ℂ) : IsJacobiGroupInvariant k m (α • φ) :=
  fun g ↦ by rw [jacobiGroupSlash_smul, h g]

/-- Bigraded multiplicative closure (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem IsJacobiGroupInvariant.mul {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsJacobiGroupInvariant k₁ m₁ φ₁) (h₂ : IsJacobiGroupInvariant k₂ m₂ φ₂) :
    IsJacobiGroupInvariant (k₁ + k₂) (m₁ + m₂) (φ₁ * φ₂) :=
  fun g ↦ by rw [Nat.cast_add, jacobiGroupSlash_graded_mul, h₁ g, h₂ g]

/-- Weak Jacobi forms are $G^J(\mathbb{Z})$-invariant (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem IsJacobiGroupInvariant.of_isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : TauCeti.IsWeakJacobiForm k m φ) : IsJacobiGroupInvariant k m φ :=
  (isJacobiGroupInvariant_iff_isJacobiSlashInvariant k m φ).mpr
    (IsJacobiSlashInvariant.of_isWeakJacobiForm h)

/-- $G^J(\mathbb{Z})$-invariance characterization of $J_{k, m}^{\mathrm{wk}}$
(`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isWeakJacobiForm_iff_jacobiGroupInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    TauCeti.IsWeakJacobiForm k m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧ IsJacobiGroupInvariant k m φ ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ c := by
  rw [isWeakJacobiForm_iff_isJacobiSlashInvariant,
    isJacobiGroupInvariant_iff_isJacobiSlashInvariant]

/-- $G^J(\mathbb{Z})$-invariance characterization of $J_{k, m}$
(`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isHolomorphicJacobiForm_iff_jacobiGroupInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsHolomorphicJacobiForm k m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧ IsJacobiGroupInvariant k m φ ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ c ∧
        ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0 := by
  refine ⟨fun ⟨hwk, c, hc, hs⟩ ↦ ?_, fun ⟨hτ, hz, hi, c, hc, hs⟩ ↦
    ⟨(isWeakJacobiForm_iff_jacobiGroupInvariant k m φ).mpr ⟨hτ, hz, hi, c, hc⟩, c, hc, hs⟩⟩
  obtain ⟨hτ, hz, hi, _⟩ := (isWeakJacobiForm_iff_jacobiGroupInvariant k m φ).mp hwk
  exact ⟨hτ, hz, hi, c, hc, hs⟩

/-- $G^J(\mathbb{Z})$-invariance characterization of $J_{k, m}^{\mathrm{cusp}}$
(`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiCuspForm_iff_jacobiGroupInvariant (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsJacobiCuspForm k m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧
      (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧ IsJacobiGroupInvariant k m φ ∧
      ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion φ c ∧
        ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2 → c n r = 0 := by
  refine ⟨fun ⟨hwk, c, hc, hs⟩ ↦ ?_, fun ⟨hτ, hz, hi, c, hc, hs⟩ ↦
    ⟨(isWeakJacobiForm_iff_jacobiGroupInvariant k m φ).mpr ⟨hτ, hz, hi, c, hc⟩, c, hc, hs⟩⟩
  obtain ⟨hτ, hz, hi, _⟩ := (isWeakJacobiForm_iff_jacobiGroupInvariant k m φ).mp hwk
  exact ⟨hτ, hz, hi, c, hc, hs⟩

/-- $G^J(\mathbb{Z})$-invariance of $\varphi_{0, 1}$ (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiGroupInvariant_jacobiPhiZero : IsJacobiGroupInvariant 0 1 TauCeti.jacobiPhiZero :=
  (isJacobiGroupInvariant_iff_isJacobiSlashInvariant 0 1 _).mpr isJacobiSlashInvariant_jacobiPhiZero

/-- $G^J(\mathbb{Z})$-invariance of $\varphi_{-2, 1}$ (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiGroupInvariant_jacobiPhiNegTwo :
    IsJacobiGroupInvariant (-2) 1 TauCeti.jacobiPhiNegTwo :=
  (isJacobiGroupInvariant_iff_isJacobiSlashInvariant (-2) 1 _).mpr
    isJacobiSlashInvariant_jacobiPhiNegTwo

/-- $G^J(\mathbb{Z})$-invariance of $\varphi_{10, 1}$ (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiGroupInvariant_phiTenOne : IsJacobiGroupInvariant 10 1 jacobiPhiTenOne :=
  IsJacobiGroupInvariant.of_isWeakJacobiForm isHolomorphicJacobiForm_phiTenOne.isWeakJacobiForm

/-- $G^J(\mathbb{Z})$-invariance of $\varphi_{12, 1}$ (`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem isJacobiGroupInvariant_phiTwelveOne : IsJacobiGroupInvariant 12 1 jacobiPhiTwelveOne :=
  IsJacobiGroupInvariant.of_isWeakJacobiForm
    isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm.isWeakJacobiForm

/-- Vanishing of $\mathrm{ev}_0(\varphi_{10, 1})$ (`\label{thm:ez-jacobi-forms-group-char}`). -/
@[simp]
theorem evalAtZeroModularForm_phiTenOne :
    evalAtZeroModularForm isHolomorphicJacobiForm_phiTenOne.isWeakJacobiForm = 0 := by
  ext τ
  rw [evalAtZeroModularForm_apply, jacobiPhiTenOne_apply, TauCeti.jacobiPhiNegTwo_zero, mul_zero]
  rfl

/-- Origin specialization $\mathrm{ev}_0(\varphi_{12, 1}) = 12 \cdot \Delta$
(`\label{thm:ez-jacobi-forms-group-char}`). -/
theorem evalAtZeroModularForm_phiTwelveOne :
    evalAtZeroModularForm isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm.isWeakJacobiForm =
      (12 : ℂ) • evalAtZeroModularForm isHolomorphicJacobiForm_discriminant.isWeakJacobiForm := by
  ext τ
  rw [evalAtZeroModularForm_apply, jacobiPhiTwelveOne_zero]
  change 12 * ModularForm.discriminant τ =
    12 * evalAtZeroModularForm isHolomorphicJacobiForm_discriminant.isWeakJacobiForm τ
  rw [evalAtZeroModularForm_apply]

/-! ### 3. Cusp-Height Bounds & Periodicity Bridge (`\label{subsec:ez-periodicity-bridge}`) -/

/-- Uniqueness of weak expansions (`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem eq_of_isWeakJacobiExpansion {φ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (hc₁ : TauCeti.IsWeakJacobiExpansion φ c₁) (hc₂ : TauCeti.IsWeakJacobiExpansion φ c₂) :
    c₁ = c₂ :=
  hc₁.unique hc₂

/-- Every weak Jacobi expansion of $\varphi \in J_{k, m}$ vanishes on $4 n m < r^2$
(`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem IsHolomorphicJacobiForm.coeff_eq_zero_of_lt {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    {c : ℕ → ℤ → ℂ} (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) {n : ℕ} {r : ℤ}
    (hlt : 4 * (n : ℤ) * (m : ℤ) < r ^ 2) : c n r = 0 := by
  obtain ⟨_, c₀, hc₀, hsupp₀⟩ := hφ
  rw [eq_of_isWeakJacobiExpansion hc hc₀]
  exact hsupp₀ n r hlt

/-- Every weak Jacobi expansion of $\varphi \in J_{k, m}^{\mathrm{cusp}}$ vanishes on $4 n m \le
r^2$ (`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem IsJacobiCuspForm.coeff_eq_zero_of_le {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    {c : ℕ → ℤ → ℂ} (hφ : IsJacobiCuspForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) {n : ℕ} {r : ℤ}
    (hle : 4 * (n : ℤ) * (m : ℤ) ≤ r ^ 2) : c n r = 0 := by
  obtain ⟨_, c₀, hc₀, hcusp₀⟩ := hφ
  rw [eq_of_isWeakJacobiExpansion hc hc₀]
  exact hcusp₀ n r hle

private lemma norm_qParam_one (w : ℂ) : ‖𝕢 (1 : ℝ) w‖ = Real.exp (-2 * π * w.im) := by
  simp only [Function.Periodic.qParam, Complex.norm_exp, Complex.ofReal_one, div_one]
  congr 1
  simp [Complex.mul_re]

private lemma norm_qParam_height (t H : ℝ) :
    ‖𝕢 (1 : ℝ) ((t : ℂ) + (H : ℂ) * I)‖ = Real.exp (-2 * π * H) := by
  rw [norm_qParam_one]
  simp

private lemma norm_exp_neg_two_pi_I_real (a t : ℝ) :
    ‖exp (-2 * π * I * (a : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private lemma norm_exp_two_pi_I_strip {x y B : ℝ} (hy : |y| ≤ B) :
    ‖exp (2 * π * I * ((x : ℂ) + (y : ℂ) * I))‖ ≤ Real.exp (2 * π * B) ∧
      ‖(exp (2 * π * I * ((x : ℂ) + (y : ℂ) * I)))⁻¹‖ ≤ Real.exp (2 * π * B) := by
  have hy_abs := abs_le.mp hy
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp, show (2 * π * I * ((x : ℂ) + (y : ℂ) * I)).re = -2 * π * y by
      simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.1, Real.pi_pos])
  · rw [← Complex.exp_neg, Complex.norm_exp,
      show (-(2 * π * I * ((x : ℂ) + (y : ℂ) * I))).re = 2 * π * y by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.2, Real.pi_pos])

private lemma exists_bound_summable_ez {ι : Type*} {u : ι → ℂ} (hu : Summable u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ι, ‖u i‖ ≤ K := by
  have ht := hu.tendsto_cofinite_zero.norm
  rw [norm_zero] at ht
  have hev : ∀ᶠ i : ι in cofinite, ‖u i‖ ≤ 1 :=
    (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  rw [Filter.eventually_cofinite] at hev
  let S : Finset ι := hev.toFinset
  refine ⟨1 + ∑ i ∈ S, ‖u i‖, by positivity, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · linarith [Finset.single_le_sum (f := fun j ↦ ‖u j‖) (fun _ _ ↦ norm_nonneg _) hi]
  · have hnot : ¬ (¬ ‖u i‖ ≤ 1) := by simpa [S, Set.Finite.mem_toFinset] using hi
    push Not at hnot
    linarith [Finset.sum_nonneg (s := S) (f := fun j ↦ ‖u j‖) fun _ _ ↦ norm_nonneg _]

private lemma continuous_on_line_height_min {g : ℂ → ℂ} {H : ℝ} (hH : 0 < H)
    (hg : DifferentiableOn ℂ g {τ : ℂ | 0 < τ.im})
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g ((t : ℂ) + (H : ℂ) * I) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖g ((t : ℂ) + (H : ℂ) * I)‖ := by
  have hline : Continuous fun t : ℝ ↦ (t : ℂ) + (H : ℂ) * I := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖g ((t : ℂ) + (H : ℂ) * I)‖) (Set.Icc (0 : ℝ) 1) :=
    (hg.continuousOn.comp hline.continuousOn fun t _ ↦ by simp [hH]).norm
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hcont
  exact ⟨‖g ((t₀ : ℂ) + (H : ℂ) * I)‖, norm_pos_iff.mpr (hne t₀ ht₀), fun t ht ↦ hmin ht⟩

private lemma exists_pos_le_norm_tprod_one_sub {r W : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hW0 : 0 ≤ W) (hrW1 : r * W < 1) :
    ∃ Elow : ℝ, 0 < Elow ∧
      ∀ (q w : ℂ), ‖q‖ ≤ r → ‖w‖ ≤ W → Elow ≤ ‖∏' k : ℕ, (1 - q ^ (k + 1) * w)‖ := by
  have hden_pos : (0 : ℝ) < 2 * (r * W + 1) := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hden_pos) hr1
  have hrK_half : r ^ K₀ * (r * W) ≤ 1 / 2 := by
    have hmul : r ^ K₀ * (2 * (r * W + 1)) < 1 := (lt_div_iff₀ hden_pos).mp hK₀
    nlinarith [pow_nonneg hr0 K₀, mul_nonneg hr0 hW0]
  have hgap : 0 < 1 - r * W := sub_pos.mpr hrW1
  set Elow : ℝ := (1 - r * W) ^ K₀ * Real.exp (-2 * ((r * W) / (1 - r)))
  refine ⟨Elow, by positivity, fun q w hq hw ↦ ?_⟩
  let u : ℕ → ℂ := fun k ↦ -(q ^ (k + 1) * w)
  have hu_bd : ∀ k : ℕ, ‖u k‖ ≤ (r * W) * r ^ k := fun k ↦ by
    simp only [u, norm_neg, norm_mul, norm_pow, pow_succ']
    exact (mul_le_mul (mul_le_mul hq (pow_le_pow_left₀ (norm_nonneg _) hq k) (by positivity) hr0)
      hw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hg : Summable fun k : ℕ ↦ (r * W) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (r * W)
  have hsum : Summable fun k : ℕ ↦ ‖u k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_bd hg
  have hM : ∑' k : ℕ, ‖u k‖ ≤ (r * W) / (1 - r) :=
    (hsum.tsum_le_tsum hu_bd hg).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv])
  have hm : Multipliable fun k : ℕ ↦ 1 + u k := multipliable_one_add_of_summable hsum
  have hpref : ∀ k : ℕ, 1 - r * W ≤ ‖1 + u k‖ := fun k ↦ by
    have hk : ‖u k‖ ≤ r * W := (hu_bd k).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le) (mul_nonneg hr0 hW0)).trans_eq
        (mul_one _))
    have h1 : 1 - ‖u k‖ ≤ ‖1 + u k‖ := by
      simpa [sub_neg_eq_add, norm_neg, norm_one] using norm_sub_norm_le (1 : ℂ) (-u k)
    linarith
  have htail : ∀ j : ℕ, Real.exp (-2 * ‖u (K₀ + j)‖) ≤ ‖1 + u (K₀ + j)‖ := fun j ↦ by
    have hj : ‖u (K₀ + j)‖ ≤ 1 / 2 := (hu_bd (K₀ + j)).trans (by
      rw [pow_add, show r * W * (r ^ K₀ * r ^ j) = (r ^ K₀ * (r * W)) * r ^ j by ring]
      exact (mul_le_mul hrK_half (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 j)
        (by norm_num)).trans_eq (mul_one _))
    have h1 : 1 - ‖u (K₀ + j)‖ ≤ ‖1 + u (K₀ + j)‖ := by
      simpa [sub_neg_eq_add, norm_neg, norm_one] using norm_sub_norm_le (1 : ℂ) (-u (K₀ + j))
    have hprod : 1 ≤ (1 - ‖u (K₀ + j)‖) * Real.exp (2 * ‖u (K₀ + j)‖) :=
      (by nlinarith [norm_nonneg (u (K₀ + j))] :
        1 ≤ (1 - ‖u (K₀ + j)‖) * (1 + 2 * ‖u (K₀ + j)‖)).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * ‖u (K₀ + j)‖)])
          (by linarith))
    have h2 : Real.exp (-2 * ‖u (K₀ + j)‖) ≤ 1 - ‖u (K₀ + j)‖ := by
      rw [show -2 * ‖u (K₀ + j)‖ = -(2 * ‖u (K₀ + j)‖) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (hprod.trans_eq (mul_comm _ _))
    exact h2.trans h1
  have htend : Tendsto (fun N : ℕ ↦ ‖∏ k ∈ Finset.range (N + K₀), (1 + u k)‖) atTop
      (𝓝 ‖∏' k : ℕ, (1 + u k)‖) :=
    (hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat K₀)).norm
  have hgoal := ge_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ by
    have hsum_part : ∑ j ∈ Finset.range N, ‖u (K₀ + j)‖ ≤ (r * W) / (1 - r) := by
      have htot := (hsum.sum_le_tsum (Finset.range (K₀ + N)) fun _ _ ↦ norm_nonneg _).trans hM
      rw [Finset.sum_range_add] at htot
      linarith [Finset.sum_nonneg (s := Finset.range K₀) (f := fun k ↦ ‖u k‖)
        fun _ _ ↦ norm_nonneg _]
    have hp_le : (1 - r * W) ^ K₀ ≤ ∏ k ∈ Finset.range K₀, ‖1 + u k‖ := by
      simpa using Finset.prod_le_prod₀ (s := Finset.range K₀) (fun _ _ ↦ hgap.le) fun k _ ↦ hpref k
    calc Elow
        ≤ (∏ k ∈ Finset.range K₀, ‖1 + u k‖) *
            Real.exp (-2 * ∑ j ∈ Finset.range N, ‖u (K₀ + j)‖) :=
          mul_le_mul hp_le (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (∏ k ∈ Finset.range K₀, ‖1 + u k‖) *
            (∏ j ∈ Finset.range N, Real.exp (-2 * ‖u (K₀ + j)‖)) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ (∏ k ∈ Finset.range K₀, ‖1 + u k‖) * (∏ j ∈ Finset.range N, ‖1 + u (K₀ + j)‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ htail j)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = ‖∏ k ∈ Finset.range (N + K₀), (1 + u k)‖ := by
          rw [← Finset.prod_range_add (fun k ↦ ‖1 + u k‖) K₀ N, add_comm K₀ N, norm_prod])
  simpa only [u, sub_eq_add_neg] using hgoal

private lemma jacobiPhiNegTwo_height_upper {H : ℝ} (hH : 0 < H) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (t x y : ℝ), |y| ≤ 3 * H / 4 →
      ‖TauCeti.jacobiPhiNegTwo ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
        ((x : ℂ) + (y : ℂ) * I)‖ ≤ B₁ := by
  set r : ℝ := Real.exp (-2 * π * H) with hr_def
  set W : ℝ := Real.exp (2 * π * (3 * H / 4))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hW_pos : 0 < W := Real.exp_pos _
  obtain ⟨Elow, hElow_pos, hElow⟩ :=
    exists_pos_le_norm_tprod_one_sub hr_pos.le hr_lt1 zero_le_one (by simpa using hr_lt1)
  set Ptop : ℝ := Real.exp (r * W / (1 - r))
  refine ⟨W * ((1 + W) * Ptop * Ptop) ^ 2 / Elow ^ 4, by positivity, fun t x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hqn : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = r := norm_qParam_height t H
  have hq_lt : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := hqn.trans_lt hr_lt1
  obtain ⟨hw1, hw2⟩ := norm_exp_two_pi_I_strip hy
  have hw_pre : ‖exp (-2 * π * I * z)‖ ≤ W := by
    rw [show -2 * π * I * z = -(2 * π * I * z) by ring]
    simpa [Complex.exp_neg] using hw2
  have h1w : ‖1 - exp (2 * π * I * z)‖ ≤ 1 + W := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hp1 : ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * exp (2 * π * I * z))‖ ≤ Ptop :=
    (TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt _).trans (Real.exp_le_exp.mpr (by
      rw [hqn]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 hr_pos.le) (by linarith)))
  have hp2 :
      ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * (exp (2 * π * I * z))⁻¹)‖ ≤ Ptop :=
    (TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt _).trans (Real.exp_le_exp.mpr (by
      rw [hqn]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hr_pos.le) (by linarith)))
  have hden : Elow ≤ ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ :=
    (hElow _ 1 hqn.le norm_one.le).trans_eq (by simp)
  have htheta : ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ ≤
      (1 + W) * Ptop * Ptop := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq_lt, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1w hp1 (norm_nonneg _) (by positivity)) hp2
      (norm_nonneg _) (by positivity)
  rw [TauCeti.jacobiPhiNegTwo_def, norm_div, norm_mul, norm_pow, norm_pow]
  exact div_le_div₀ (by positivity)
    (mul_le_mul hw_pre (pow_le_pow_left₀ (norm_nonneg _) htheta 2) (by positivity) hW_pos.le)
    (by positivity) (pow_le_pow_left₀ hElow_pos.le hden 4)

private lemma jacobiPhiZero_height_quarter_upper {H : ℝ} (hH : 0 < H) :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| ≤ H / 4 →
      ‖TauCeti.jacobiPhiZero ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
        ((x : ℂ) + (y : ℂ) * I)‖ ≤ B₂ := by
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := jacobiPhiNegTwo_height_upper hH
  have hne_half : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.jacobiPhiNegTwo (UpperHalfPlane.ofComplex ((t : ℂ) + (H : ℂ) * I)) (1 / 2) ≠ 0 := by
    intro t _ h0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH])] at h0
    obtain ⟨a, b, hab⟩ := (TauCeti.jacobiPhiNegTwo_eq_zero_iff _ _).mp h0
    have him' : (0 : ℝ) = (a : ℝ) * H := by
      simpa [one_div, Complex.inv_im, Complex.add_im, Complex.mul_im] using congrArg Complex.im hab
    have ha0 : a = 0 := by exact_mod_cast ((mul_eq_zero.mp him'.symm).resolve_right hH.ne')
    subst ha0
    have hre := congrArg Complex.re hab
    have h12 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
    have hbZ : (1 : ℤ) = 2 * b := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (b : ℝ))
    omega
  have hne_tau_k : ∀ (k : ℤ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.jacobiPhiNegTwo (UpperHalfPlane.ofComplex ((t : ℂ) + (H : ℂ) * I))
        ((1 / 2 : ℂ) * ((t : ℂ) + (H : ℂ) * I) + (k : ℂ) / 2) ≠ 0 := by
    intro k t _ h0
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH])] at h0
    obtain ⟨a, _, hab⟩ := (TauCeti.jacobiPhiNegTwo_eq_zero_iff _ _).mp h0
    have him : (2 : ℝ)⁻¹ = (a : ℝ) ∨ H = 0 := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hab
    have haZ : (1 : ℤ) = 2 * a := by
      exact_mod_cast (by linarith [him.resolve_right hH.ne'] : (1 : ℝ) = 2 * (a : ℝ))
    omega
  obtain ⟨δ₂, hδ₂, hlow₂⟩ := continuous_on_line_height_min hH
    (TauCeti.differentiableOn_jacobiPhiNegTwo_tau (1 / 2)) hne_half
  obtain ⟨δ₃, hδ₃, hlow₃⟩ := continuous_on_line_height_min hH
    (TauCeti.differentiableOn_jacobiPhiNegTwo_line (1 / 2) (1 / 2))
    fun t ht ↦ by simpa [add_div] using hne_tau_k 1 t ht
  obtain ⟨δ₄, hδ₄, hlow₄⟩ := continuous_on_line_height_min hH
    (TauCeti.differentiableOn_jacobiPhiNegTwo_line (1 / 2) 0)
    fun t ht ↦ by simpa using hne_tau_k 0 t ht
  set W₀ : ℝ := Real.exp (2 * π * (H / 4))
  have hW₀_pos : 0 < W₀ := Real.exp_pos _
  refine ⟨4 * (B₁ / δ₂ + W₀ * B₁ / δ₃ + W₀ * B₁ / δ₄), by positivity, fun t ht x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hof : UpperHalfPlane.ofComplex ((t : ℂ) + (H : ℂ) * I) = τ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH])
  have hy_abs := abs_le.mp hy
  have hw : ‖exp (2 * π * I * z)‖ ≤ W₀ := (norm_exp_two_pi_I_strip hy).1
  have h1 : ‖TauCeti.jacobiPhiNegTwo τ (z + 1 / 2)‖ ≤ B₁ := by
    rw [show z + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I by
      simp only [z]
      push_cast
      ring]
    exact hB₁ t (x + 1 / 2) y (hy.trans (by linarith))
  have h2 : ‖TauCeti.jacobiPhiNegTwo τ (z + ((τ : ℂ) + 1) / 2)‖ ≤ B₁ := by
    rw [show z + ((τ : ℂ) + 1) / 2 =
        ((x + (t + 1) / 2 : ℝ) : ℂ) + ((y + H / 2 : ℝ) : ℂ) * I by
      simp only [z, τ]
      push_cast
      ring]
    exact hB₁ t (x + (t + 1) / 2) (y + H / 2)
      (abs_le.mpr ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩)
  have h3 : ‖TauCeti.jacobiPhiNegTwo τ (z + (τ : ℂ) / 2)‖ ≤ B₁ := by
    rw [show z + (τ : ℂ) / 2 = ((x + t / 2 : ℝ) : ℂ) + ((y + H / 2 : ℝ) : ℂ) * I by
      simp only [z, τ]
      push_cast
      ring]
    exact hB₁ t (x + t / 2) (y + H / 2)
      (abs_le.mpr ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩)
  have hd₂ : δ₂ ≤ ‖TauCeti.jacobiPhiNegTwo τ (1 / 2)‖ := by simpa only [hof] using hlow₂ t ht
  have hd₃ : δ₃ ≤ ‖TauCeti.jacobiPhiNegTwo τ (((τ : ℂ) + 1) / 2)‖ := by
    have harg : (1 / 2 : ℂ) * ((t : ℂ) + (H : ℂ) * I) + (1 / 2 : ℂ) = ((τ : ℂ) + 1) / 2 := by
      simp only [τ]
      ring
    simpa only [hof, harg] using hlow₃ t ht
  have hd₄ : δ₄ ≤ ‖TauCeti.jacobiPhiNegTwo τ ((τ : ℂ) / 2)‖ := by
    have harg : (1 / 2 : ℂ) * ((t : ℂ) + (H : ℂ) * I) + 0 = (τ : ℂ) / 2 := by
      simp only [τ]
      ring
    simpa only [hof, harg] using hlow₄ t ht
  rw [TauCeti.jacobiPhiZero_def, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_div]
    exact div_le_div₀ hB₁_nn h1 hδ₂ hd₂
  · rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul hw h2 (norm_nonneg _) hW₀_pos.le) hδ₃ hd₃
  · rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul hw h3 (norm_nonneg _) hW₀_pos.le) hδ₄ hd₄

private lemma weakJacobiZero_height_quarter_bounded {m : ℕ} (Ψ : TauCeti.weakJacobiSubmodule m)
    {H : ℝ} (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| ≤ H / 4 →
      ‖Ψ.1 ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let g := TauCeti.weakJacobiEquiv m Ψ
  have hline : Continuous fun t : ℝ ↦ (t : ℂ) + (H : ℂ) * I := by fun_prop
  have hg_bd : ∀ j : Fin (m + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g j ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩‖ ≤ Cj := fun j ↦ by
    have hcont : Continuous fun t : ℝ ↦ g j ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ :=
      ((UpperHalfPlane.mdifferentiable_iff.mp (g j).holo').continuousOn.comp_continuous
        hline fun t ↦ by simp [hH]).congr fun t ↦
        congrArg (g j) (UpperHalfPlane.ext
          (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH]))))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hg_bd
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := jacobiPhiNegTwo_height_upper hH
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := jacobiPhiZero_height_quarter_upper hH
  refine ⟨∑ j : Fin (m + 1), Cg j * B₁ ^ (j : ℕ) * B₂ ^ (m - (j : ℕ)),
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hCg0 j) (pow_nonneg hB₁_nn _))
      (pow_nonneg hB₂_nn _), fun t ht x y hy ↦ ?_⟩
  have hdecomp : Ψ.1 = (TauCeti.eichlerZagierMap m g).1 := by
    change Ψ.1 = (TauCeti.eichlerZagierMap m (TauCeti.weakJacobiEquiv m Ψ)).1
    rw [TauCeti.eichlerZagierMap_weakJacobiEquiv]
  rw [hdecomp, TauCeti.eichlerZagierMap_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_mul
    (mul_le_mul (hCg j t ht)
      (pow_le_pow_left₀ (norm_nonneg _) (hB₁ t x y (hy.trans (by linarith))) (j : ℕ))
      (by positivity) (hCg0 j))
    (pow_le_pow_left₀ (norm_nonneg _) (hB₂ t ht x y hy) (m - (j : ℕ)))
    (by positivity) (mul_nonneg (hCg0 j) (pow_nonneg hB₁_nn _))

private lemma jacobiPhiNegTwo_height_quarter_lower {H : ℝ} (hH : 0 < H) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (t x y : ℝ), |y| = H / 4 →
      δ₁ ≤ ‖TauCeti.jacobiPhiNegTwo ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
        ((x : ℂ) + (y : ℂ) * I)‖ := by
  set r : ℝ := Real.exp (-2 * π * H) with hr_def
  set W : ℝ := Real.exp (2 * π * (H / 4)) with hW_def
  set wmin : ℝ := Real.exp (-(2 * π * (H / 4))) with hwmin_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hW_pos : 0 < W := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show -2 * π * H = -(2 * π * H) by ring]
    exact neg_neg_of_pos (by positivity))
  have hwmin_lt1 : wmin < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hrW_lt1 : r * W < 1 := by
    rw [show r * W = Real.exp (-(3 * π * H / 2)) by
      simp only [hr_def, hW_def, ← Real.exp_add]
      congr 1
      ring]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  obtain ⟨Plow, hPlow_pos, hPlow⟩ :=
    exists_pos_le_norm_tprod_one_sub hr_pos.le hr_lt1 hW_pos.le hrW_lt1
  set gap : ℝ := 1 - wmin with hgap_def
  have hgap_pos : 0 < gap := sub_pos.mpr hwmin_lt1
  set Etop : ℝ := Real.exp (r / (1 - r))
  refine ⟨wmin * (gap * Plow * Plow) ^ 2 / Etop ^ 4, by positivity, fun t x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hqn : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = r := norm_qParam_height t H
  have hq_lt : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := hqn.trans_lt hr_lt1
  have hy_abs := abs_le.mp hy.le
  obtain ⟨hw1, hw2⟩ := norm_exp_two_pi_I_strip hy.le
  have hw_pre : wmin ≤ ‖exp (-2 * π * I * z)‖ := by
    rw [Complex.norm_exp, show (-2 * π * I * z).re = 2 * π * y by simp [z, Complex.mul_re],
      hwmin_def, show -(2 * π * (H / 4)) = 2 * π * -(H / 4) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_abs.1 (by positivity))
  have h1w : gap ≤ ‖1 - exp (2 * π * I * z)‖ := by
    have hnorm_w : ‖exp (2 * π * I * z)‖ = Real.exp (-2 * π * y) := by
      rw [Complex.norm_exp]
      congr 1
      simp [z, Complex.mul_re]
    rcases abs_cases y with ⟨hy_eq, _⟩ | ⟨hy_eq, _⟩
    · have h1 : 1 - ‖exp (2 * π * I * z)‖ ≤ ‖1 - exp (2 * π * I * z)‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (exp (2 * π * I * z))
      rwa [hnorm_w, hy_eq.symm.trans hy, show -2 * π * (H / 4) = -(2 * π * (H / 4)) by ring,
        ← hwmin_def] at h1
    · have h1 : ‖exp (2 * π * I * z)‖ - 1 ≤ ‖1 - exp (2 * π * I * z)‖ := by
        rw [norm_sub_rev]
        simpa using norm_sub_norm_le (exp (2 * π * I * z)) (1 : ℂ)
      rw [hnorm_w, neg_eq_iff_eq_neg.mp (hy_eq.symm.trans hy),
        show -2 * π * -(H / 4) = 2 * π * (H / 4) by ring, ← hW_def] at h1
      have hmul : wmin * W = 1 := by
        simp only [hwmin_def, hW_def, ← Real.exp_add]
        norm_num
      have hprod : 0 ≤ (W - (2 - wmin)) * wmin := by
        rw [show (W - (2 - wmin)) * wmin = (1 - wmin) ^ 2 by linear_combination hmul]
        exact sq_nonneg (1 - wmin)
      have hW_gt : 2 - wmin ≤ W :=
        sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod (Real.exp_pos _))
      exact ((show gap = 2 - wmin - 1 by linear_combination hgap_def).trans_le
        (sub_le_sub_right hW_gt 1)).trans h1
  have hden : ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ ≤ Etop := by
    simpa only [mul_one, norm_one, hqn] using TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt (1 : ℂ)
  have htheta : gap * Plow * Plow ≤
      ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq_lt, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1w (hPlow _ _ hqn.le hw1) (by positivity) (norm_nonneg _))
      (hPlow _ _ hqn.le hw2) (by positivity) (by positivity)
  rw [TauCeti.jacobiPhiNegTwo_def, norm_div, norm_mul, norm_pow, norm_pow]
  exact div_le_div₀ (by positivity)
    (mul_le_mul hw_pre (pow_le_pow_left₀ (by positivity) htheta 2) (by positivity) (norm_nonneg _))
    (pow_pos (norm_pos_iff.mpr (TauCeti.tprod_one_sub_pow_ne_zero hq_lt)) 4)
    (pow_le_pow_left₀ (norm_nonneg _) hden 4)

private lemma weakJacobiForm_height_quarter_bounded {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) {H : ℝ} (hH : 0 < H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| = H / 4 →
      ‖φ ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let u : ℕ := (-k).toNat
  let B : ℕ := (k + 6 * (u : ℤ)).toNat
  have hwt : 2 * k + (u : ℤ) * 12 + (B : ℤ) * (-2 : ℤ) = 0 := by omega
  have hφ2 : TauCeti.IsWeakJacobiForm (2 * k) (2 * m) (fun τ z ↦ φ τ z * φ τ z) := by
    simpa only [show k + k = 2 * k by ring, show m + m = 2 * m by ring] using
      isWeakJacobiForm_mul hφ hφ
  have hP := isWeakJacobiForm_mul
    (isWeakJacobiForm_pow isHolomorphicJacobiForm_discriminant.isWeakJacobiForm u)
    (isWeakJacobiForm_pow isWeakJacobiForm_jacobiPhiNegTwo B)
  simp only [mul_zero, zero_add, mul_one] at hP
  let Ψfun : ℍ → ℂ → ℂ := fun τ z ↦
    (φ τ z * φ τ z) * (ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B)
  have hΨ_wk : TauCeti.IsWeakJacobiForm 0 (2 * m + B) Ψfun := by
    have h := isWeakJacobiForm_mul hφ2 hP
    rwa [show 2 * k + ((u : ℤ) * 12 + (B : ℤ) * (-2)) = 0 by linear_combination hwt] at h
  let Ψ : TauCeti.weakJacobiSubmodule (2 * m + B) :=
    ⟨Ψfun, TauCeti.mem_weakJacobiSubmodule_iff.mpr
      ((TauCeti.isWeakJacobiForm_zero_iff (2 * m + B) Ψfun).mp hΨ_wk)⟩
  obtain ⟨MΨ, _, hMΨ⟩ := weakJacobiZero_height_quarter_bounded Ψ hH
  obtain ⟨δ₁, hδ₁, hlow₁⟩ := jacobiPhiNegTwo_height_quarter_lower hH
  obtain ⟨δΔ, hδΔ, hlowΔ⟩ := continuous_on_line_height_min hH
    (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo')
    fun t _ ↦ by
      change CuspForm.discriminant (UpperHalfPlane.ofComplex ((t : ℂ) + (H : ℂ) * I)) ≠ 0
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH]), CuspForm.coe_discriminant]
      exact ModularForm.discriminant_ne_zero _
  set den : ℝ := δΔ ^ u * δ₁ ^ B
  have hden_pos : 0 < den := by positivity
  refine ⟨Real.sqrt (MΨ / den), Real.sqrt_nonneg _, fun t ht x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hdΔ : δΔ ≤ ‖ModularForm.discriminant τ‖ := by
    have h := hlowΔ t ht
    change δΔ ≤ ‖CuspForm.discriminant (UpperHalfPlane.ofComplex ((t : ℂ) + (H : ℂ) * I))‖ at h
    rwa [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hH]), CuspForm.coe_discriminant] at h
  have hP_low : den ≤ ‖ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ hδΔ.le hdΔ u)
      (pow_le_pow_left₀ hδ₁.le (hlow₁ t x y hy) B) (by positivity) (by positivity)
  have hsq_le : ‖φ τ z‖ ^ 2 ≤ MΨ / den := by
    rw [le_div_iff₀ hden_pos]
    calc ‖φ τ z‖ ^ 2 * den
        ≤ ‖φ τ z‖ ^ 2 * ‖ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B‖ :=
          mul_le_mul_of_nonneg_left hP_low (sq_nonneg _)
      _ = ‖Ψfun τ z‖ := by simp only [Ψfun, norm_mul, sq]
      _ ≤ MΨ := hMΨ t ht x y hy.le
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le

/-- Sub-exponential $\ell^1$ bound on the Fourier coefficients of every weak Jacobi form across
arbitrary cusp heights $H > 0$: $\sum_{\ell \in \mathbb{Z}} \|c(n, \ell)\| \le C_H e^{2\pi H n}$
(`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem weakJacobiCoeff_l1_bound_of_pos {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖) ∧
      (∀ n : ℕ, ∑' l : ℤ, ‖c n l‖ ≤ C * (Real.exp (2 * Real.pi * H)) ^ n) := by
  obtain ⟨f, hf, hq⟩ := (TauCeti.isWeakJacobiExpansion_iff φ c).mp hc
  have hf_int : ∀ (n : ℕ) (z : ℂ),
      f n z * Real.exp (-2 * π * H * (n : ℝ)) =
        ∫ t in (0 : ℝ)..1, φ ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ z *
          exp (-2 * π * I * (n : ℂ) * (t : ℂ)) := fun n z ↦ by
    let τhalf : ℍ := ⟨((0 : ℝ) : ℂ) + ((H / 2 : ℝ) : ℂ) * I, by simp [hH]⟩
    have hqhalf : ‖𝕢 (1 : ℝ) (τhalf : ℂ)‖ = Real.exp (-(π * H)) := by
      rw [show (τhalf : ℂ) = ((0 : ℝ) : ℂ) + ((H / 2 : ℝ) : ℂ) * I from rfl, norm_qParam_height]
      congr 1
      ring
    obtain ⟨K, _, hKbd⟩ := exists_bound_summable_ez (hq τhalf z).summable
    set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let G : ℕ → ℝ → ℂ := fun j t ↦
      (f j z * 𝕢 (1 : ℝ) ((t : ℂ) + (H : ℂ) * I) ^ j) * exp (-2 * π * I * (n : ℂ) * (t : ℂ))
    have hG_int : ∀ j : ℕ, Integrable (G j) μ := fun j ↦ by
      have hcont : Continuous (G j) := by
        dsimp only [G, Function.Periodic.qParam]
        fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hG_bd : ∀ (j : ℕ) (t : ℝ), ‖G j t‖ ≤ K * (Real.exp (-(π * H))) ^ j := fun j t ↦ by
      simp only [G, norm_mul, norm_pow, norm_qParam_height]
      have hexp1 : ‖exp (-2 * π * I * (n : ℂ) * (t : ℂ))‖ = 1 :=
        by simpa using norm_exp_neg_two_pi_I_real n t
      have hsplit : Real.exp (-2 * π * H) = Real.exp (-(π * H)) * Real.exp (-(π * H)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp1, mul_one, hsplit, mul_pow, ← mul_assoc]
      have hj := hKbd j
      rw [norm_mul, norm_pow, hqhalf] at hj
      exact mul_le_mul_of_nonneg_right hj (by positivity)
    have hG_sum : Summable fun j : ℕ ↦ ∫ t, ‖G j t‖ ∂μ := by
      have hlt1 : Real.exp (-(π * H)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left K)
      calc ∫ t, ‖G j t‖ ∂μ ≤ ∫ _t, K * (Real.exp (-(π * H))) ^ j ∂μ :=
            integral_mono (hG_int j).norm (integrable_const _) (hG_bd j)
        _ = K * (Real.exp (-(π * H))) ^ j := by simp [μ, Measure.real, Real.volume_Ioc]
    have hG_pt : ∀ t : ℝ, ∑' j : ℕ, G j t =
        φ ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ z * exp (-2 * π * I * (n : ℂ) * (t : ℂ)) :=
      fun t ↦ ((hq ⟨(t : ℂ) + (H : ℂ) * I, by simp [hH]⟩ z).mul_right _).tsum_eq
    have hG_term : ∀ j : ℕ, ∫ t, G j t ∂μ =
        if j = n then f n z * Real.exp (-2 * π * H * (n : ℝ)) else 0 := fun j ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre : ∀ t : ℝ, G j t = (f j z * (Real.exp (-2 * π * H * (j : ℝ)) : ℂ)) *
          exp (2 * π * I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := fun t ↦ by
        simp only [G, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
          Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        linear_combination 2 * π * (H : ℂ) * (j : ℂ) * Complex.I_sq
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_unit]
      by_cases hjn : j = n
      · subst hjn
        simp
      · simp [hjn, show (j : ℤ) - (n : ℤ) ≠ 0 by omega]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    simp_rw [hG_term, hG_pt] at h1
    rwa [tsum_ite_eq] at h1
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := weakJacobiForm_height_quarter_bounded hφ hH
  have hf_bd : ∀ (n : ℕ) (x y : ℝ), |y| = H / 4 →
      ‖f n ((x : ℂ) + (y : ℂ) * I)‖ ≤ M₁ * (Real.exp (2 * π * H)) ^ n := fun n x y hy ↦ by
    set x₀ : ℝ := x - Int.floor x
    have hper_f : f n ((x₀ : ℂ) + (y : ℂ) * I) = f n ((x : ℂ) + (y : ℂ) * I) := by
      rw [← (hf n _).tsum_eq, ← (hf n _).tsum_eq]
      refine tsum_congr fun l ↦ congrArg (c n l * ·) ?_
      have harg : 2 * π * I * (l : ℂ) * ((x₀ : ℂ) + (y : ℂ) * I) =
          2 * π * I * (l : ℂ) * ((x : ℂ) + (y : ℂ) * I) +
            ((-l * Int.floor x : ℤ) : ℂ) * (2 * π * I) := by
        dsimp only [x₀]
        push_cast
        ring
      rw [harg, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hper_f]
    have h1 := congrArg norm (hf_int n ((x₀ : ℂ) + (y : ℂ) * I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hint_le : ‖f n ((x₀ : ℂ) + (y : ℂ) * I)‖ * Real.exp (-2 * π * H * (n : ℝ)) ≤ M₁ := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁) fun t ht ↦ ?_).trans_eq
        (by norm_num)
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, show ‖exp (-2 * π * I * (n : ℂ) * (t : ℂ))‖ = 1 by
        simpa using norm_exp_neg_two_pi_I_real n t, mul_one]
      exact hM₁ t ⟨ht.1.le, ht.2⟩ x₀ y hy
    have hexp_inv : (Real.exp (-2 * π * H * (n : ℝ)))⁻¹ = (Real.exp (2 * π * H)) ^ n := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul,
        show -(-2 * π * H * (n : ℝ)) = n * (2 * π * H) by ring]
    rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * H * (n : ℝ))).ne' ‖f n _‖]
    exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  have hlt_geom : Real.exp (-(π * H / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_geomZ : Summable fun l : ℤ ↦ (Real.exp (-(π * H / 2))) ^ l.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt_geom,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le hlt_geom⟩
  have hc_decay : ∀ (n : ℕ) (l : ℤ),
      ‖c n l‖ ≤ M₁ * (Real.exp (2 * π * H)) ^ n * (Real.exp (-(π * H / 2))) ^ l.natAbs :=
    fun n l ↦ by
      let y : ℝ := if 0 ≤ l then -(H / 4) else H / 4
      have hy_eq : |y| = H / 4 := by
        simp only [y]
        split_ifs
        · rw [abs_neg, abs_of_pos (by positivity)]
        · exact abs_of_pos (by positivity)
      have h1 := congrArg norm (zFourier_coeff_integral (hf n) l y)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      have hint_le : ‖c n l‖ * Real.exp (-2 * π * (l : ℝ) * y) ≤
          M₁ * (Real.exp (2 * π * H)) ^ n := by
        rw [h1]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M₁ * (Real.exp (2 * π * H)) ^ n) fun x _ ↦ ?_).trans_eq (by norm_num)
        rw [norm_mul, show ‖exp (-2 * π * I * (l : ℂ) * (x : ℂ))‖ = 1 by
          simpa using norm_exp_neg_two_pi_I_real l x, mul_one]
        exact hf_bd n x y hy_eq
      have hexp_inv : (Real.exp (-2 * π * (l : ℝ) * y))⁻¹ =
          (Real.exp (-(π * H / 2))) ^ l.natAbs := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        simp only [y]
        split_ifs with hl
        · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hl]
          ring
        · rw [← Int.cast_natCast, show (l.natAbs : ℤ) = -l by omega, Int.cast_neg]
          ring
      rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * (l : ℝ) * y)).ne' ‖c n l‖]
      exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  let Sgeom : ℝ := ∑' l : ℤ, (Real.exp (-(π * H / 2))) ^ l.natAbs
  have hsn : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hc_decay n) (hsum_geomZ.mul_left _)
  refine ⟨M₁ * Sgeom, mul_nonneg hM₁_nn (tsum_nonneg fun _ ↦ by positivity), hsn, fun n ↦ ?_⟩
  refine ((hsn n).tsum_le_tsum (hc_decay n) (hsum_geomZ.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]
  ring

/-- Unconditional Fourier-$z$ integral formula on the entire upper half-plane $\mathbb{H}$
(`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem integral_weakJacobi_tsum_all {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (r : ℤ) (τ : ℍ) :
    ∫ x in (0 : ℝ)..1, φ τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * (x : ℂ)) =
      ∑' n : ℕ, c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
  obtain ⟨C, _, hcsum, hcbd⟩ := weakJacobiCoeff_l1_bound_of_pos hφ hc (half_pos τ.im_pos)
  refine integral_weakJacobi_tsum hc (Real.exp_pos _).le hcsum hcbd r τ ?_
  rw [norm_qParam_one, UpperHalfPlane.coe_im, ← Real.exp_add]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])

/-- Analytic-to-algebraic bridge (`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem IsEllipticPeriodicCoeff.isDiscPeriodicCoeff {k : ℤ} {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hm : 0 < m) (hc : IsEllipticPeriodicCoeff k m c)
    (hhol : ∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0) :
    IsDiscPeriodicCoeff m c := by
  rw [isDiscPeriodicCoeff_iff]
  refine ⟨hhol, fun n n' r r' hD hdvd ↦ hc.eq_of_jacobiDisc_eq hm ?_ hdvd⟩
  rw [jacobiDisc_def, jacobiDisc_def]
  exact hD

/-- Every weak Jacobi expansion of $\varphi \in J_{k, m}$ ($m > 0$) satisfies
`IsDiscPeriodicCoeff m c` (`\label{thm:ez-subexponential-and-periodicity-bridge}`). -/
theorem isDiscPeriodicCoeff_of_isHolomorphicJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    {c : ℕ → ℤ → ℂ} (hm : 0 < m) (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) : IsDiscPeriodicCoeff m c :=
  (isEllipticPeriodicCoeff_of_isWeakJacobiForm hφ.isWeakJacobiForm hc).isDiscPeriodicCoeff hm
    fun _ _ hlt ↦ hφ.coeff_eq_zero_of_lt hc hlt

/-! ### 4. Master Analytic Theta Decomposition (`\label{subsec:ez-theta-5-1}`) -/

/-- Canonical Jacobi theta expansion $\mathcal{T}_m(h)(\tau, z) =
\sum_{\mu \in \mathbb{Z}/2m\mathbb{Z}} h_\mu(\tau)\,\vartheta_{m, \mu}(\tau, z)$
(`\label{def:ez-theta-expansion-and-components}`). -/
def jacobiThetaExpansion (m : ℕ) [NeZero m] (h : ZMod (2 * m) → ℍ → ℂ) : ℍ → ℂ → ℂ :=
  thetaLinearComb m (indexThetaClass m) h

/-- Evaluation of `jacobiThetaExpansion` (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem jacobiThetaExpansion_apply (m : ℕ) [NeZero m] (h : ZMod (2 * m) → ℍ → ℂ)
    (τ : ℍ) (z : ℂ) :
    jacobiThetaExpansion m h τ z = ∑ μ : ZMod (2 * m), h μ τ * indexThetaClass m μ τ z := rfl

/-- Zero mapping of `jacobiThetaExpansion` (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem jacobiThetaExpansion_zero (m : ℕ) [NeZero m] : jacobiThetaExpansion m 0 = 0 :=
  thetaLinearComb_zero m (indexThetaClass m)

/-- Additivity of `jacobiThetaExpansion` (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem jacobiThetaExpansion_add (m : ℕ) [NeZero m] (h₁ h₂ : ZMod (2 * m) → ℍ → ℂ) :
    jacobiThetaExpansion m (h₁ + h₂) = jacobiThetaExpansion m h₁ + jacobiThetaExpansion m h₂ :=
  thetaLinearComb_add m (indexThetaClass m) h₁ h₂

/-- Homogeneity of `jacobiThetaExpansion` (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem jacobiThetaExpansion_smul (m : ℕ) [NeZero m] (α : ℂ) (h : ZMod (2 * m) → ℍ → ℂ) :
    jacobiThetaExpansion m (α • h) = α • jacobiThetaExpansion m h :=
  thetaLinearComb_smul m (indexThetaClass m) α h

/-- Bundled $\mathbb{C}$-linear theta operator (`\label{def:ez-theta-expansion-and-components}`). -/
def jacobiThetaExpansionLinearMap (m : ℕ) [NeZero m] :
    (ZMod (2 * m) → ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ → ℂ) :=
  thetaLinearCombLinearMap m (indexThetaClass m)

/-- Apply $\mathcal{T}_m^{\mathrm{lin}}$ (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem jacobiThetaExpansionLinearMap_apply (m : ℕ) [NeZero m] (h : ZMod (2 * m) → ℍ → ℂ) :
    jacobiThetaExpansionLinearMap m h = jacobiThetaExpansion m h := rfl

/-- Canonical holomorphic theta component series $\mathcal{H}_m(c)(\mu, \tau)$
(`\label{def:ez-theta-expansion-and-components}`). -/
def holomorphicThetaComponents (m : ℕ) (c : ℕ → ℤ → ℂ) : ZMod (2 * m) → ℍ → ℂ :=
  thetaComponentSeries m (discCoeffExtract m c)

/-- Evaluation of `holomorphicThetaComponents` (`\label{def:ez-theta-expansion-and-components}`). -/
theorem holomorphicThetaComponents_apply (m : ℕ) (c : ℕ → ℤ → ℂ) (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m c μ τ = thetaComponentSeries m (discCoeffExtract m c) μ τ := rfl

/-- Zero table gives zero components (`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem holomorphicThetaComponents_zero (m : ℕ) (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m 0 μ τ = 0 := by
  rw [holomorphicThetaComponents_apply, discCoeffExtract_zero, thetaComponentSeries_zero]

/-- Scalar homogeneity of `holomorphicThetaComponents`
(`\label{def:ez-theta-expansion-and-components}`). -/
@[simp]
theorem holomorphicThetaComponents_smul (m : ℕ) (α : ℂ) (c : ℕ → ℤ → ℂ)
    (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m (α • c) μ τ = α * holomorphicThetaComponents m c μ τ := by
  rw [holomorphicThetaComponents_apply, holomorphicThetaComponents_apply, discCoeffExtract_smul,
    thetaComponentSeries_smul]

/-- Pointwise uniqueness at $\tau \in \mathbb{H}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem jacobiThetaExpansion_eq_at_tau (m : ℕ) [NeZero m] {h₁ h₂ : ZMod (2 * m) → ℍ → ℂ} {τ : ℍ}
    (hEq : jacobiThetaExpansion m h₁ τ = jacobiThetaExpansion m h₂ τ) (μ : ZMod (2 * m)) :
    h₁ μ τ = h₂ μ τ :=
  thetaLinearComb_eq_at_tau m (linearIndependent_indexThetaClass (NeZero.pos m) τ) hEq μ

/-- Global injectivity of `jacobiThetaExpansion m` (`\label{thm:eichler-zagier-5-1}`). -/
theorem jacobiThetaExpansion_injective (m : ℕ) [NeZero m] : Injective (jacobiThetaExpansion m) :=
  thetaLinearComb_injective m fun τ ↦ linearIndependent_indexThetaClass (NeZero.pos m) τ

/-- Triviality of kernel of $\mathcal{T}_m^{\mathrm{lin}}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem ker_jacobiThetaExpansion (m : ℕ) [NeZero m] :
    LinearMap.ker (jacobiThetaExpansionLinearMap m) = ⊥ :=
  ker_thetaLinearCombLinearMap m fun τ ↦ linearIndependent_indexThetaClass (NeZero.pos m) τ

/-- Unconditional absolute double Fourier–Jacobi summability on $\mathbb{N} \times \mathbb{Z}$ for
every holomorphic Jacobi form $\varphi \in J_{k, m}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem summable_norm_holomorphicJacobi_double {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsHolomorphicJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (τ : ℍ) (z : ℂ) :
    Summable fun p : ℕ × ℤ ↦
      ‖c p.1 p.2 *
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))‖ := by
  obtain ⟨C, _, hcsum, hcbd⟩ :=
    weakJacobiCoeff_l1_bound_of_pos hφ.isWeakJacobiForm hc (by linarith [τ.im_pos] : 0 < τ.im / 4)
  set ε : ℝ := Real.pi * τ.im / (8 * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := div_pos (mul_pos Real.pi_pos τ.im_pos) (by positivity)
  set B : ℝ := (Real.pi * z.im) ^ 2 / ε
  let F : ℕ × ℤ → ℝ := fun p ↦
    ‖c p.1 p.2 * Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))‖
  have hterm_le : ∀ (n : ℕ) (r : ℤ),
      F (n, r) ≤ ‖c n r‖ * (Real.exp B * Real.exp (-(3 * Real.pi * τ.im / 2) * (n : ℝ))) :=
    fun n r ↦ by
      by_cases hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
      · have hleR : (r : ℝ) ^ 2 ≤ 4 * (n : ℝ) * (m : ℝ) := by exact_mod_cast hle
        have hre : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (τ : ℂ) + (r : ℂ) * z)).re =
            -2 * Real.pi * (n : ℝ) * τ.im - 2 * Real.pi * (r : ℝ) * z.im := by
          simp [Complex.mul_re]
          ring
        have hdiv : -2 * Real.pi * (r : ℝ) * z.im * ε ≤
            ε ^ 2 * (r : ℝ) ^ 2 + (Real.pi * z.im) ^ 2 := by
          nlinarith [sq_nonneg (ε * (r : ℝ) + Real.pi * z.im)]
        have hcs : -2 * Real.pi * (r : ℝ) * z.im ≤ ε * (r : ℝ) ^ 2 + B := by
          rw [← mul_div_cancel_right₀ (-2 * Real.pi * (r : ℝ) * z.im) hε_pos.ne']
          refine (div_le_div_of_nonneg_right hdiv hε_pos.le).trans_eq ?_
          rw [add_div, sq, mul_assoc, mul_div_cancel_left₀ _ hε_pos.ne']
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hleR1 : (r : ℝ) ^ 2 ≤ 4 * (n : ℝ) * ((m : ℝ) + 1) :=
          hleR.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hεr : ε * (r : ℝ) ^ 2 ≤ (Real.pi * τ.im / 2) * (n : ℝ) := by
          refine (mul_le_mul_of_nonneg_left hleR1 hε_pos.le).trans_eq ?_
          dsimp only [ε]
          field_simp [hm1.ne']
          ring
        simp only [F, norm_mul, Complex.norm_exp, hre]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      · push Not at hle
        simp [F, hφ.coeff_eq_zero_of_lt hc hle]
  have hrow : ∀ n : ℕ, Summable fun r : ℤ ↦ F (n, r) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le n) ((hcsum n).mul_right _)
  have hcol_le : ∀ n : ℕ,
      ∑' r : ℤ, F (n, r) ≤ (C * Real.exp B) * (Real.exp (-(Real.pi * τ.im))) ^ n := fun n ↦ by
    calc ∑' r : ℤ, F (n, r)
        ≤ (∑' r : ℤ, ‖c n r‖) * (Real.exp B * Real.exp (-(3 * Real.pi * τ.im / 2) * (n : ℝ))) :=
          ((hrow n).tsum_le_tsum (hterm_le n) ((hcsum n).mul_right _)).trans_eq tsum_mul_right
      _ ≤ (C * (Real.exp (2 * Real.pi * (τ.im / 4))) ^ n) *
            (Real.exp B * Real.exp (-(3 * Real.pi * τ.im / 2) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (hcbd n) (by positivity)
      _ = (C * Real.exp B) * (Real.exp (-(Real.pi * τ.im))) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have hexp : Real.exp ((n : ℝ) * (2 * Real.pi * (τ.im / 4))) *
              Real.exp (-(3 * Real.pi * τ.im / 2) * (n : ℝ)) =
              Real.exp ((n : ℝ) * (-(Real.pi * τ.im))) := by
            rw [← Real.exp_add]
            congr 1
            ring
          linear_combination C * Real.exp B * hexp
  have hlt1 : Real.exp (-(Real.pi * τ.im)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, τ.im_pos])
  have hcol : Summable fun n : ℕ ↦ ∑' r : ℤ, F (n, r) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hcol_le
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left (C * Real.exp B))
  exact (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hrow, hcol⟩

/-- Double Fourier–Jacobi summability on $J_{k, m}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem summable_holomorphicJacobi_double {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsHolomorphicJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (τ : ℍ) (z : ℂ) :
    Summable fun p : ℕ × ℤ ↦
      c p.1 p.2 *
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z)) :=
  (summable_norm_holomorphicJacobi_double hφ hc τ z).of_norm

/-- Double Fourier sum on $\mathbb{H} \times \mathbb{C}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem tsum_holomorphicJacobi_double {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsHolomorphicJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (τ : ℍ) (z : ℂ) :
    (∑' p : ℕ × ℤ, c p.1 p.2 *
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))) = φ τ z := by
  obtain ⟨f, hf, hq⟩ := (TauCeti.isWeakJacobiExpansion_iff φ c).mp hc
  rw [(summable_holomorphicJacobi_double hφ hc τ z).tsum_prod, ← (hq τ z).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← (hf n z).tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun r ↦ ?_
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Eichler–Zagier Theorem 5.1 (global analytic theta decomposition): every $\varphi \in J_{k, m}$
($m \ge 1$) with expansion $c$ satisfies $\varphi = \mathcal{T}_m(\mathcal{H}_m(c))$
(`\label{thm:eichler-zagier-5-1}`). -/
theorem eichlerZagier_theta_decomposition {k : ℤ} (m : ℕ) [NeZero m]
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    φ = jacobiThetaExpansion m (holomorphicThetaComponents m c) := by
  have hm : 0 < m := NeZero.pos m
  have hdisc := isDiscPeriodicCoeff_of_isHolomorphicJacobiForm hm hφ hc
  ext τ z
  rw [jacobiThetaExpansion_apply, ← tsum_holomorphicJacobi_double hφ hc τ z,
    (summable_holomorphicJacobi_double hφ hc τ z).tsum_prod,
    ← thetaComponentSeries_fourier_eq m hdisc τ z (summable_holomorphicJacobi_double hφ hc τ z)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [holomorphicThetaComponents_apply, indexThetaClass_def, indexTheta_def]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [indexThetaTerm_def]
  push_cast
  rfl

/-- Pointwise form of Eichler–Zagier Theorem 5.1 (`\label{thm:eichler-zagier-5-1}`). -/
theorem eichlerZagier_theta_decomposition_apply {k : ℤ} (m : ℕ) [NeZero m]
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) (τ : ℍ) (z : ℂ) :
    φ τ z = ∑ μ : ZMod (2 * m), holomorphicThetaComponents m c μ τ * indexThetaClass m μ τ z :=
  congrFun (congrFun (eichlerZagier_theta_decomposition m hφ hc) τ) z

/-- Eichler–Zagier Theorem 5.1 (unique component theorem): `holomorphicThetaComponents m c` is the
unique tuple $h$ with $\varphi = \mathcal{T}_m(h)$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem existsUnique_jacobiThetaExpansion {k : ℤ} (m : ℕ) [NeZero m]
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    ∃! h : ZMod (2 * m) → ℍ → ℂ, φ = jacobiThetaExpansion m h := by
  refine ⟨holomorphicThetaComponents m c, eichlerZagier_theta_decomposition m hφ hc, fun h hh ↦ ?_⟩
  apply jacobiThetaExpansion_injective m
  rw [← hh, ← eichlerZagier_theta_decomposition m hφ hc]

/-- Theta decomposition witness for $\varphi_{10, 1}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem exists_holomorphicThetaComponents_phiTenOne :
    ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion jacobiPhiTenOne c ∧
      holomorphicThetaComponents 1 c ≠ 0 ∧
      jacobiPhiTenOne = jacobiThetaExpansion 1 (holomorphicThetaComponents 1 c) := by
  obtain ⟨_, c, hc, _⟩ := isHolomorphicJacobiForm_phiTenOne
  have hdec := eichlerZagier_theta_decomposition 1 isHolomorphicJacobiForm_phiTenOne hc
  refine ⟨c, hc, fun hzero ↦ jacobiPhiTenOne_ne_zero ?_, hdec⟩
  rw [hdec, hzero, jacobiThetaExpansion_zero]

/-- Theta decomposition witness for $\varphi_{12, 1}$ (`\label{thm:eichler-zagier-5-1}`). -/
theorem exists_holomorphicThetaComponents_phiTwelveOne :
    ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion jacobiPhiTwelveOne c ∧
      holomorphicThetaComponents 1 c ≠ 0 ∧
      jacobiPhiTwelveOne = jacobiThetaExpansion 1 (holomorphicThetaComponents 1 c) := by
  have hhol := isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm
  obtain ⟨_, c, hc, _⟩ := isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm
  have hdec := eichlerZagier_theta_decomposition 1 hhol hc
  refine ⟨c, hc, fun hzero ↦ jacobiPhiTwelveOne_ne_zero ?_, hdec⟩
  rw [hdec, hzero, jacobiThetaExpansion_zero]

/-! ### 5. Symmetries, Heat/Weil & Kohnen (`\label{subsec:ez-symmetries-kohnen}`) -/

/-- Elliptic invariance of $\mathcal{T}_m(h)$ (`\label{prop:ez-theta-components-properties}`). -/
@[simp]
theorem ellipticSlash_jacobiThetaExpansion (m : ℕ) [NeZero m]
    (h : ZMod (2 * m) → ℍ → ℂ) (lam nu : ℤ) :
    ellipticSlash (m : ℤ) lam nu (jacobiThetaExpansion m h) = jacobiThetaExpansion m h := by
  have hm : 0 < m := NeZero.pos m
  rw [ellipticSlash_eq_self_iff]
  intro τ z
  rw [jacobiThetaExpansion_apply, jacobiThetaExpansion_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [indexThetaClass_add_elliptic hm μ lam nu τ z]
  push_cast
  ring

/-- Entireness in $z$ of `jacobiThetaExpansion` (`\label{prop:ez-theta-components-properties}`). -/
theorem differentiable_jacobiThetaExpansion_z (m : ℕ) [NeZero m]
    (h : ZMod (2 * m) → ℍ → ℂ) (τ : ℍ) : Differentiable ℂ (jacobiThetaExpansion m h τ) :=
  Differentiable.fun_sum fun μ _ ↦
    (differentiable_indexThetaClass_z (NeZero.pos m) μ τ).const_mul (h μ τ)

/-- Modular $T$-shift eigenphase of `holomorphicThetaComponents` under $\tau \mapsto
1 +_{\mathbb{R}} \tau$ (`\label{prop:ez-theta-components-properties}`). -/
theorem holomorphicThetaComponents_vadd_one (m : ℕ) [NeZero m] (c : ℕ → ℤ → ℂ)
    (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m c μ ((1 : ℝ) +ᵥ τ) =
      Complex.exp (-2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        holomorphicThetaComponents m c μ τ :=
  thetaComponentSeries_vadd_one (NeZero.pos m) (isDiscExtractSupported_discCoeffExtract m c) μ τ

/-- Termwise $\tau \mapsto 1 +_{\mathbb{R}} \tau$ phase cancellation between
`holomorphicThetaComponents` and `indexThetaClass`
(`\label{prop:ez-theta-components-properties}`). -/
@[simp]
theorem holomorphicThetaComponents_mul_indexThetaClass_vadd_one (m : ℕ) [NeZero m]
    (c : ℕ → ℤ → ℂ) (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) :
    holomorphicThetaComponents m c μ ((1 : ℝ) +ᵥ τ) * indexThetaClass m μ ((1 : ℝ) +ᵥ τ) z =
      holomorphicThetaComponents m c μ τ * indexThetaClass m μ τ z := by
  have hvadd : (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  rw [holomorphicThetaComponents_vadd_one m c μ τ,
    indexThetaClass_tau_add_one (NeZero.pos m) μ hvadd z]
  have hcancel :
      Complex.exp (-2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        Complex.exp (2 * Real.pi * Complex.I * (((μ.val : ℕ) : ℂ) ^ 2 / (4 * (m : ℂ)))) = 1 := by
    rw [← Complex.exp_add, show -2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ))) +
      2 * Real.pi * Complex.I * (((μ.val : ℕ) : ℂ) ^ 2 / (4 * (m : ℂ))) = 0 by ring,
      Complex.exp_zero]
  linear_combination holomorphicThetaComponents m c μ τ * indexThetaClass m μ τ z * hcancel

private lemma neg_one_zpow_eq_pow_natAbs (k : ℤ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k.natAbs := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonneg hk]
  · set n : ℕ := k.natAbs
    have hk_eq : k = -(n : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]

/-- Integer-weight parity symmetry $\mathcal{H}_m(c)(-\mu, \tau) = (-1)^k \mathcal{H}_m(c)(\mu,
\tau)$ (`\label{prop:ez-theta-components-properties}`). -/
theorem holomorphicThetaComponents_neg {m : ℕ} (hm : 0 < m) {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) {k : ℤ}
    (hsign : ∀ (n : ℕ) (r : ℤ), c n (-r) = (-1 : ℂ) ^ k * c n r) (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m c (-μ) τ = (-1 : ℂ) ^ k * holomorphicThetaComponents m c μ τ := by
  rw [holomorphicThetaComponents_apply, holomorphicThetaComponents_apply,
    neg_one_zpow_eq_pow_natAbs k]
  refine thetaComponentSeries_neg hm hc (fun n r ↦ ?_) μ τ
  rw [← neg_one_zpow_eq_pow_natAbs k]
  exact hsign n r

/-- Parity symmetry on $J_{k, m}$ (`\label{prop:ez-theta-components-properties}`). -/
theorem holomorphicThetaComponents_neg_of_isHolomorphicJacobiForm {k : ℤ} {m : ℕ} (hm : 0 < m)
    {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} (hφ : IsHolomorphicJacobiForm k m φ)
    (hc : TauCeti.IsWeakJacobiExpansion φ c) (μ : ZMod (2 * m)) (τ : ℍ) :
    holomorphicThetaComponents m c (-μ) τ = (-1 : ℂ) ^ k * holomorphicThetaComponents m c μ τ :=
  holomorphicThetaComponents_neg hm (isDiscPeriodicCoeff_of_isHolomorphicJacobiForm hm hφ hc)
    (isEllipticPeriodicCoeff_of_isWeakJacobiForm hφ.isWeakJacobiForm hc).1 μ τ

/-- Heat PDE and Weil unitarity (`\label{prop:ez-theta-components-properties}`). -/
theorem eichlerZagier_theta_heat_and_weil_unitary (m : ℕ) [NeZero m] :
    (∀ (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ),
      8 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
          deriv (fun w : ℂ ↦ indexThetaClass m μ (UpperHalfPlane.ofComplex w) z) (τ : ℂ) =
        deriv (deriv (indexThetaClass m μ τ)) z) ∧
      weilDftMatrix m ∈ Matrix.unitaryGroup (ZMod (2 * m)) ℂ := by
  have hm : 0 < m := NeZero.pos m
  have _ : NeZero (2 * m) := ⟨by omega⟩
  exact ⟨fun μ τ z ↦ heat_eq_indexThetaClass hm μ τ z, weilDftMatrix_mem_unitaryGroup⟩

/-- Kohnen contraction on $J_{k, 1}$ (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem kohnenTheta_isKohnenPlusSupport_and_inv {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsHolomorphicJacobiForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    IsKohnenPlusSupport (kohnenScalarMap c) ∧ kohnenScalarInv (kohnenScalarMap c) = c ∧
      (kohnenScalarLinearEquiv ⟨c, (mem_discPeriodicCoeffSubmodule).mpr
        (isDiscPeriodicCoeff_of_isHolomorphicJacobiForm Nat.one_pos hφ hc)⟩ : ℕ → ℂ) =
        kohnenScalarMap c :=
  ⟨isKohnenPlusSupport_kohnenScalarMap c,
    kohnenScalarInv_kohnenScalarMap
      (isDiscPeriodicCoeff_of_isHolomorphicJacobiForm Nat.one_pos hφ hc),
    kohnenScalarLinearEquiv_apply _⟩

/-- Cusp vanishing at $D = 0, 1, 2$ (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem kohnenTheta_cusp_zero {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : IsJacobiCuspForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    kohnenScalarMap c 0 = 0 ∧ kohnenScalarMap c 1 = 0 ∧ kohnenScalarMap c 2 = 0 := by
  refine ⟨?_, kohnenScalarMap_of_ne c (by decide) (by decide),
    kohnenScalarMap_of_ne c (by decide) (by decide)⟩
  rw [kohnenScalarMap_of_mod_zero c (by decide : 0 % 4 = 0)]
  exact hφ.coeff_eq_zero_of_le hc (by norm_num)

/-- Kohnen witness on $\varphi_{10, 1}$ (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem kohnenTheta_phiTenOne_ne_zero :
    ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion jacobiPhiTenOne c ∧
      IsKohnenPlusSupport (kohnenScalarMap c) ∧
      kohnenScalarMap c 0 = 0 ∧ kohnenScalarMap c ≠ 0 := by
  obtain ⟨_, c, hc, _⟩ := isHolomorphicJacobiForm_phiTenOne
  refine ⟨c, hc, isKohnenPlusSupport_kohnenScalarMap c,
    (kohnenTheta_cusp_zero isJacobiCuspForm_phiTenOne hc).1, fun hk0 ↦ jacobiPhiTenOne_ne_zero ?_⟩
  have hc0 : c = 0 := by
    rw [← kohnenScalarInv_kohnenScalarMap (isDiscPeriodicCoeff_of_isHolomorphicJacobiForm
      Nat.one_pos isHolomorphicJacobiForm_phiTenOne hc), hk0, kohnenScalarInv_zero]
  ext τ z
  rw [← tsum_holomorphicJacobi_double isHolomorphicJacobiForm_phiTenOne hc τ z, hc0]
  simp

/-- Kohnen witness on $\varphi_{12, 1}$ (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem kohnenTheta_phiTwelveOne_ne_zero :
    ∃ c : ℕ → ℤ → ℂ, TauCeti.IsWeakJacobiExpansion jacobiPhiTwelveOne c ∧
      IsKohnenPlusSupport (kohnenScalarMap c) ∧
      kohnenScalarMap c 0 = 0 ∧ kohnenScalarMap c ≠ 0 := by
  have hhol := isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm
  obtain ⟨_, c, hc, _⟩ := isJacobiCuspForm_phiTwelveOne.isHolomorphicJacobiForm
  refine ⟨c, hc, isKohnenPlusSupport_kohnenScalarMap c,
    (kohnenTheta_cusp_zero isJacobiCuspForm_phiTwelveOne hc).1,
    fun hk0 ↦ jacobiPhiTwelveOne_ne_zero ?_⟩
  have hc0 : c = 0 := by
    rw [← kohnenScalarInv_kohnenScalarMap
      (isDiscPeriodicCoeff_of_isHolomorphicJacobiForm Nat.one_pos hhol hc),
      hk0, kohnenScalarInv_zero]
  ext τ z
  rw [← tsum_holomorphicJacobi_double hhol hc τ z, hc0]
  simp

/-- Higher-index multi-residue collision sharpness at $m = 2$ ($D = 7$) and even-symmetric square
index $m = 4$ ($D = 16$) (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem eichlerZagier_higher_index_multi_residue_sharpness :
    (∃ c : ℕ → ℤ → ℂ, IsDiscPeriodicCoeff 2 c ∧
      discCoeffExtract 2 c (1 : ZMod (2 * 2)) 7 = 1 ∧
      discCoeffExtract 2 c (3 : ZMod (2 * 2)) 7 = 0) ∧
    ∃ c : ℕ → ℤ → ℂ, IsDiscPeriodicCoeff 4 c ∧ (∀ (n : ℕ) (r : ℤ), c n (-r) = c n r) ∧
      discCoeffExtract 4 c (0 : ZMod (2 * 4)) 16 = 1 ∧
      discCoeffExtract 4 c (4 : ZMod (2 * 4)) 16 = 0 :=
  ⟨discCoeffExtract_index_two_multi_residue.2.2.2,
    discCoeffExtract_index_four_even_multi_residue.2.2.2⟩

/-- Odd-weight index-$1$ vanishing contrasted with non-zero odd-weight elliptic-periodic
coefficients at index $m = 2$ (`\label{cor:ez-kohnen-index-one-and-sharpness}`). -/
theorem eichlerZagier_odd_weight_index_sharpness :
    (∀ {k : ℤ} {φ : ℍ → ℂ → ℂ}, Odd k → IsHolomorphicJacobiForm k 1 φ → φ = 0) ∧
      IsEllipticPeriodicCoeff 1 2 oddIndexTwoCoeff ∧
      jacobiDisc 2 1 1 = jacobiDisc 2 1 (-1) ∧ oddIndexTwoCoeff 1 1 ≠ oddIndexTwoCoeff 1 (-1) :=
  ⟨fun hk hφ ↦ eq_zero_of_odd_isHolomorphicJacobiForm_one hk hφ,
    isEllipticPeriodicCoeff_oddIndexTwo,
    oddIndexTwoCoeff_one_ne_neg_one.1, oddIndexTwoCoeff_one_ne_neg_one.2⟩

end JacobiForm
