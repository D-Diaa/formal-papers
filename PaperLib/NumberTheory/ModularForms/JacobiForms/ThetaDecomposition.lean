module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Theta Decomposition of Jacobi Forms and Kohnen Plus Support

This module develops the algebraic and analytic theta decomposition of Fourier–Jacobi expansions
following Eichler–Zagier (*The Theory of Jacobi Forms*, Chapter I, Section 5, Theorem 5.1) and the
index-$1$ Kohnen plus-space scalar correspondence (Chapter II, Section 5).

## Main declarations

- `JacobiForm.thetaLinearComb`, `JacobiForm.thetaLinearCombLinearMap`,
  `JacobiForm.thetaLinearComb_injective`: $\mathbb{C}$-bilinear synthesis of unary theta families
  indexed by $\mathbb{Z}/2m\mathbb{Z}$ and uniqueness under pointwise $\mathbb{C}$-linear
  independence.
- `JacobiForm.IsDiscPeriodicCoeff`, `JacobiForm.discCoeffExtract`,
  `JacobiForm.IsDiscExtractSupported`, `JacobiForm.jacobiCoeffFromDisc`,
  `JacobiForm.discCoeffExtractLinearEquiv`: discriminant-periodic Jacobi coefficient arrays,
  bijective discriminant extraction $C_\mu(D)$, and $\mathbb{C}$-linear equivalence with
  congruence-supported families ($D \equiv -\tilde{\mu}^2 \pmod{4m}$).
- `JacobiForm.thetaComponentSeries`, `JacobiForm.discCoeffExtractIdxEquiv`,
  `JacobiForm.thetaComponentSeries_t_shift`, `JacobiForm.thetaComponentSeries_neg`,
  `JacobiForm.thetaComponentSeries_fourier_eq`,
  `JacobiForm.thetaComponentSeries_fourier_eq_of_finite_support`: fractional-$q$ modular component
  series $h_\mu(\tau)$, $T$-shift eigenphases, parity symmetry, and the Eichler–Zagier Theorem 5.1
  analytic theta series decomposition.
- `JacobiForm.IsKohnenPlusSupport`, `JacobiForm.kohnenScalarMap`, `JacobiForm.kohnenScalarInv`,
  `JacobiForm.kohnenScalarLinearEquiv`, `JacobiForm.discCoeffExtract_index_two_multi_residue`,
  `JacobiForm.discCoeffExtract_index_four_even_multi_residue`: Kohnen plus-space support on
  $D \equiv 0, 3 \pmod{4}$, $\mathbb{C}$-linear scalar isomorphism at index $m = 1$, and higher
  index multi-residue discriminant collision witnesses.
-/

@[expose] public noncomputable section

open Complex Function
open scoped Real Topology UpperHalfPlane

namespace JacobiForm

/-! ### 1. Abstract Theta Linear Combinations and Uniqueness -/

/-- The finite linear combination $\sum_{\mu \in \mathbb{Z}/2m\mathbb{Z}} h_\mu(\tau)\,
\Theta_\mu(\tau, z)$ of an index-$m$ family $\Theta$ weighted by component functions $h$ on
$\mathbb{H}$ (`\label{def:theta-linear-comb}`). -/
def thetaLinearComb (m : ℕ) [NeZero m]
    (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) (h : ZMod (2 * m) → ℍ → ℂ) : ℍ → ℂ → ℂ :=
  fun τ z ↦ ∑ μ : ZMod (2 * m), h μ τ * Θ μ τ z

@[simp]
theorem thetaLinearComb_apply (m : ℕ) [NeZero m]
    (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) (h : ZMod (2 * m) → ℍ → ℂ) (τ : ℍ) (z : ℂ) :
    thetaLinearComb m Θ h τ z = ∑ μ : ZMod (2 * m), h μ τ * Θ μ τ z :=
  rfl

@[simp]
theorem thetaLinearComb_zero (m : ℕ) [NeZero m] (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) :
    thetaLinearComb m Θ 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb]

/-- Pointwise $\mathbb{C}$-additivity of `thetaLinearComb` in the component tuple $h$
(`\label{thm:theta-linear-comb-unique}`). -/
@[simp]
theorem thetaLinearComb_add (m : ℕ) [NeZero m] (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ)
    (h₁ h₂ : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m Θ (h₁ + h₂) = thetaLinearComb m Θ h₁ + thetaLinearComb m Θ h₂ :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb, add_mul, Finset.sum_add_distrib]

@[simp]
theorem thetaLinearComb_neg (m : ℕ) [NeZero m] (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ)
    (h : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m Θ (-h) = -thetaLinearComb m Θ h :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb, Finset.sum_neg_distrib]

@[simp]
theorem thetaLinearComb_sub (m : ℕ) [NeZero m] (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ)
    (h₁ h₂ : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m Θ (h₁ - h₂) = thetaLinearComb m Θ h₁ - thetaLinearComb m Θ h₂ :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb, sub_mul, Finset.sum_sub_distrib]

/-- Pointwise $\mathbb{C}$-homogeneity of `thetaLinearComb` in the component tuple $h$
(`\label{thm:theta-linear-comb-unique}`). -/
@[simp]
theorem thetaLinearComb_smul (m : ℕ) [NeZero m] (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ)
    (α : ℂ) (h : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m Θ (α • h) = α • thetaLinearComb m Θ h :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb, mul_assoc, Finset.mul_sum]

/-- Additivity of `thetaLinearComb` in the theta kernel family $\Theta$, completing
$\mathbb{C}$-bilinearity in $(h, \Theta)$ (`\label{thm:theta-linear-comb-unique}`). -/
theorem thetaLinearComb_theta_add (m : ℕ) [NeZero m]
    (Θ₁ Θ₂ : ZMod (2 * m) → ℍ → ℂ → ℂ) (h : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m (Θ₁ + Θ₂) h = thetaLinearComb m Θ₁ h + thetaLinearComb m Θ₂ h :=
  funext fun _ ↦ funext fun _ ↦ by simp [thetaLinearComb, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `thetaLinearComb` in the theta kernel family $\Theta$
(`\label{thm:theta-linear-comb-unique}`). -/
theorem thetaLinearComb_theta_smul (m : ℕ) [NeZero m]
    (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) (α : ℂ) (h : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearComb m (α • Θ) h = α • thetaLinearComb m Θ h := by
  ext τ z
  simp only [thetaLinearComb, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `thetaLinearComb` packaged as a $\mathbb{C}$-linear synthesis operator from component tuples
$h : (\mathbb{Z}/2m\mathbb{Z}) \to \mathbb{H} \to \mathbb{C}$ into two-variable functions
$\mathbb{H} \to \mathbb{C} \to \mathbb{C}$ (`\label{def:theta-linear-comb}`). -/
def thetaLinearCombLinearMap (m : ℕ) [NeZero m]
    (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) :
    (ZMod (2 * m) → ℍ → ℂ) →ₗ[ℂ] (ℍ → ℂ → ℂ) where
  toFun := thetaLinearComb m Θ
  map_add' := thetaLinearComb_add m Θ
  map_smul' := thetaLinearComb_smul m Θ

@[simp]
theorem thetaLinearCombLinearMap_apply (m : ℕ) [NeZero m]
    (Θ : ZMod (2 * m) → ℍ → ℂ → ℂ) (h : ZMod (2 * m) → ℍ → ℂ) :
    thetaLinearCombLinearMap m Θ h = thetaLinearComb m Θ h :=
  rfl

/-- Pointwise fiber uniqueness at a fixed $\tau \in \mathbb{H}$: if $(\Theta_\mu(\tau, \cdot))_\mu$
is $\mathbb{C}$-linearly independent in $\mathbb{C}^{\mathbb{C}}$, equality of synthesized theta
combinations at $\tau$ forces $h_1(\mu, \tau) = h_2(\mu, \tau)$ for all $\mu$
(`\label{thm:theta-linear-comb-unique}`). -/
theorem thetaLinearComb_eq_at_tau (m : ℕ) [NeZero m]
    {Θ : ZMod (2 * m) → ℍ → ℂ → ℂ} {h₁ h₂ : ZMod (2 * m) → ℍ → ℂ} {τ : ℍ}
    (hLI : LinearIndependent ℂ (fun μ : ZMod (2 * m) ↦ Θ μ τ))
    (hEq : thetaLinearComb m Θ h₁ τ = thetaLinearComb m Θ h₂ τ)
    (μ : ZMod (2 * m)) :
    h₁ μ τ = h₂ μ τ := by
  have hsum : ∑ ν : ZMod (2 * m), (h₁ ν τ - h₂ ν τ) • Θ ν τ = 0 := by
    ext z
    have hz := congr_fun hEq z
    simp only [thetaLinearComb_apply] at hz
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply, sub_eq_zero]
    exact hz
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hLI (fun ν ↦ h₁ ν τ - h₂ ν τ) hsum μ)

/-- Global uniqueness of theta linear combinations: if $(\Theta_\mu(\tau, \cdot))_\mu$ is
$\mathbb{C}$-linearly independent for every $\tau \in \mathbb{H}$, then `thetaLinearComb m Θ` is
injective (`\label{thm:theta-linear-comb-unique}`). -/
theorem thetaLinearComb_injective (m : ℕ) [NeZero m]
    {Θ : ZMod (2 * m) → ℍ → ℂ → ℂ}
    (hLI : ∀ τ : ℍ, LinearIndependent ℂ (fun μ : ZMod (2 * m) ↦ Θ μ τ)) :
    Injective (thetaLinearComb m Θ) := by
  intro h₁ h₂ hEq
  ext μ τ
  exact thetaLinearComb_eq_at_tau m (hLI τ) (congr_fun hEq τ) μ

/-- Vanishing of the kernel of `thetaLinearCombLinearMap` when $(\Theta_\mu(\tau, \cdot))_\mu$ is
$\mathbb{C}$-linearly independent at every $\tau \in \mathbb{H}$
(`\label{thm:theta-linear-comb-unique}`). -/
theorem ker_thetaLinearCombLinearMap (m : ℕ) [NeZero m]
    {Θ : ZMod (2 * m) → ℍ → ℂ → ℂ}
    (hLI : ∀ τ : ℍ, LinearIndependent ℂ (fun μ : ZMod (2 * m) ↦ Θ μ τ)) :
    LinearMap.ker (thetaLinearCombLinearMap m Θ) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (thetaLinearComb_injective m hLI)

/-- Concrete non-vacuity witness: Kronecker point-evaluation kernels at $z = \tilde{\mu}$ form a
$\mathbb{C}$-linearly independent family for every $\tau \in \mathbb{H}$, so `thetaLinearComb m Θ`
is injective (`\label{thm:theta-linear-comb-unique}`). -/
theorem exists_linearIndependent_thetaLinearComb_family (m : ℕ) [NeZero m] :
    ∃ Θ : ZMod (2 * m) → ℍ → ℂ → ℂ,
      (∀ τ : ℍ, LinearIndependent ℂ (fun μ : ZMod (2 * m) ↦ Θ μ τ)) ∧
      Injective (thetaLinearComb m Θ) := by
  let Θ : ZMod (2 * m) → ℍ → ℂ → ℂ := fun μ _ z ↦ if z = (μ.val : ℂ) then 1 else 0
  have hLI : ∀ τ : ℍ, LinearIndependent ℂ (fun μ : ZMod (2 * m) ↦ Θ μ τ) := by
    intro τ
    rw [Fintype.linearIndependent_iff]
    intro g hg μ
    have hval := congr_fun hg (μ.val : ℂ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single μ] at hval
    · dsimp only [Θ] at hval
      simpa using hval
    · intro ν _ hν
      simp only [Θ, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro hv
      have hv_nat : μ.val = ν.val := Nat.cast_injective hv
      exact absurd (ZMod.val_injective (2 * m) hv_nat.symm) hν
    · intro hmem
      exact absurd (Finset.mem_univ μ) hmem
  exact ⟨Θ, hLI, thetaLinearComb_injective m hLI⟩

/-! ### 2. Discriminant-Periodic Coefficients and Bijective Extraction -/

/-- Predicate capturing holomorphic discriminant support ($c(n, r) = 0$ for $4nm < r^2$) and
discriminant-residue invariance ($c(n', r') = c(n, r)$ whenever $4nm - r^2 = 4n'm - r'^2$ and
$2m \mid (r' - r)$) of an index-$m$ Fourier–Jacobi coefficient array
(`\label{def:disc-periodic-coeff}`). -/
def IsDiscPeriodicCoeff (m : ℕ) (c : ℕ → ℤ → ℂ) : Prop :=
  (∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0) ∧
  (∀ (n n' : ℕ) (r r' : ℤ),
    4 * (n : ℤ) * (m : ℤ) - r ^ 2 = 4 * (n' : ℤ) * (m : ℤ) - r' ^ 2 →
    (2 * (m : ℤ)) ∣ (r' - r) →
    c n' r' = c n r)

theorem isDiscPeriodicCoeff_iff {m : ℕ} {c : ℕ → ℤ → ℂ} :
    IsDiscPeriodicCoeff m c ↔
      (∀ (n : ℕ) (r : ℤ), 4 * (n : ℤ) * (m : ℤ) < r ^ 2 → c n r = 0) ∧
      (∀ (n n' : ℕ) (r r' : ℤ),
        4 * (n : ℤ) * (m : ℤ) - r ^ 2 = 4 * (n' : ℤ) * (m : ℤ) - r' ^ 2 →
        (2 * (m : ℤ)) ∣ (r' - r) →
        c n' r' = c n r) :=
  Iff.rfl

theorem IsDiscPeriodicCoeff.eq_zero_of_lt {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) {n : ℕ} {r : ℤ}
    (hlt : 4 * (n : ℤ) * (m : ℤ) < r ^ 2) :
    c n r = 0 :=
  hc.1 n r hlt

theorem IsDiscPeriodicCoeff.eq_of_disc_dvd {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) {n n' : ℕ} {r r' : ℤ}
    (hdisc : 4 * (n : ℤ) * (m : ℤ) - r ^ 2 = 4 * (n' : ℤ) * (m : ℤ) - r' ^ 2)
    (hdvd : (2 * (m : ℤ)) ∣ (r' - r)) :
    c n' r' = c n r :=
  hc.2 n n' r r' hdisc hdvd

@[simp]
theorem isDiscPeriodicCoeff_zero (m : ℕ) : IsDiscPeriodicCoeff m 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

theorem IsDiscPeriodicCoeff.add {m : ℕ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : IsDiscPeriodicCoeff m c₁) (h₂ : IsDiscPeriodicCoeff m c₂) :
    IsDiscPeriodicCoeff m (c₁ + c₂) :=
  ⟨fun n r hlt ↦ by simp [h₁.1 n r hlt, h₂.1 n r hlt],
   fun n n' r r' hdisc hdvd ↦ by simp [h₁.2 n n' r r' hdisc hdvd, h₂.2 n n' r r' hdisc hdvd]⟩

theorem IsDiscPeriodicCoeff.smul {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) (α : ℂ) :
    IsDiscPeriodicCoeff m (α • c) :=
  ⟨fun n r hlt ↦ by simp [hc.1 n r hlt],
   fun n n' r r' hdisc hdvd ↦ by simp [hc.2 n n' r r' hdisc hdvd]⟩

theorem IsDiscPeriodicCoeff.neg {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) :
    IsDiscPeriodicCoeff m (-c) := by
  simpa using hc.smul (-1 : ℂ)

theorem IsDiscPeriodicCoeff.sub {m : ℕ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : IsDiscPeriodicCoeff m c₁) (h₂ : IsDiscPeriodicCoeff m c₂) :
    IsDiscPeriodicCoeff m (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- The $\mathbb{C}$-submodule of index-$m$ discriminant-periodic Fourier–Jacobi coefficient arrays
(`\label{def:disc-periodic-coeff}`). -/
def discPeriodicCoeffSubmodule (m : ℕ) : Submodule ℂ (ℕ → ℤ → ℂ) where
  carrier := {c | IsDiscPeriodicCoeff m c}
  zero_mem' := isDiscPeriodicCoeff_zero m
  add_mem' := IsDiscPeriodicCoeff.add
  smul_mem' α _ hc := hc.smul α

@[simp]
theorem mem_discPeriodicCoeffSubmodule {m : ℕ} {c : ℕ → ℤ → ℂ} :
    c ∈ discPeriodicCoeffSubmodule m ↔ IsDiscPeriodicCoeff m c :=
  Iff.rfl

/-- Discriminant coefficient extraction $C_\mu(D)$ (Eichler–Zagier Chapter I, Section 5, eq.~(1)):
for $r_0 = \tilde{\mu} \in \mathbb{Z}$, extracts $c((D + r_0^2)/(4m), r_0)$ when
$4m \mid (D + r_0^2)$ and $0$ otherwise (`\label{def:disc-periodic-coeff}`). -/
def discCoeffExtract (m : ℕ) (c : ℕ → ℤ → ℂ) (μ : ZMod (2 * m)) (D : ℕ) : ℂ :=
  let r₀ : ℤ := (μ.val : ℤ)
  if (4 * (m : ℤ)) ∣ ((D : ℤ) + r₀ ^ 2) then
    c (Int.toNat (((D : ℤ) + r₀ ^ 2) / (4 * (m : ℤ)))) r₀
  else
    0

theorem discCoeffExtract_of_dvd {m : ℕ} (c : ℕ → ℤ → ℂ) {μ : ZMod (2 * m)} {D : ℕ}
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)) :
    discCoeffExtract m c μ D =
      c (Int.toNat (((D : ℤ) + (μ.val : ℤ) ^ 2) / (4 * (m : ℤ)))) (μ.val : ℤ) := by
  simp [discCoeffExtract, hdvd]

theorem discCoeffExtract_of_not_dvd {m : ℕ} (c : ℕ → ℤ → ℂ) {μ : ZMod (2 * m)} {D : ℕ}
    (hnd : ¬ ((4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2))) :
    discCoeffExtract m c μ D = 0 := by
  simp [discCoeffExtract, hnd]

@[simp]
theorem discCoeffExtract_zero (m : ℕ) : discCoeffExtract m 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [discCoeffExtract]

@[simp]
theorem discCoeffExtract_add (m : ℕ) (c₁ c₂ : ℕ → ℤ → ℂ) :
    discCoeffExtract m (c₁ + c₂) = discCoeffExtract m c₁ + discCoeffExtract m c₂ := by
  ext μ D
  by_cases hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)
  · simp [discCoeffExtract_of_dvd _ hdvd]
  · simp [discCoeffExtract_of_not_dvd _ hdvd]

@[simp]
theorem discCoeffExtract_smul (m : ℕ) (α : ℂ) (c : ℕ → ℤ → ℂ) :
    discCoeffExtract m (α • c) = α • discCoeffExtract m c := by
  ext μ D
  by_cases hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)
  · simp [discCoeffExtract_of_dvd _ hdvd]
  · simp [discCoeffExtract_of_not_dvd _ hdvd]

/-- Congruence support predicate on discriminant coefficient families $C_\mu(D)$: vanishing outside
$4m \mid (D + \tilde{\mu}^2)$, i.e., $D \equiv -\tilde{\mu}^2 \pmod{4m}$
(`\label{def:disc-periodic-coeff}`). -/
def IsDiscExtractSupported (m : ℕ) (C : ZMod (2 * m) → ℕ → ℂ) : Prop :=
  ∀ (μ : ZMod (2 * m)) (D : ℕ), ¬ ((4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)) → C μ D = 0

@[simp]
theorem isDiscExtractSupported_zero (m : ℕ) : IsDiscExtractSupported m 0 := fun _ _ _ ↦ rfl

theorem IsDiscExtractSupported.add {m : ℕ} {C₁ C₂ : ZMod (2 * m) → ℕ → ℂ}
    (h₁ : IsDiscExtractSupported m C₁) (h₂ : IsDiscExtractSupported m C₂) :
    IsDiscExtractSupported m (C₁ + C₂) :=
  fun μ D hnd ↦ by simp [h₁ μ D hnd, h₂ μ D hnd]

theorem IsDiscExtractSupported.smul {m : ℕ} {C : ZMod (2 * m) → ℕ → ℂ}
    (hC : IsDiscExtractSupported m C) (α : ℂ) :
    IsDiscExtractSupported m (α • C) :=
  fun μ D hnd ↦ by simp [hC μ D hnd]

/-- Every extracted discriminant coefficient family `discCoeffExtract m c` is congruence-supported
(`\label{thm:disc-coeff-bijection}`). -/
theorem isDiscExtractSupported_discCoeffExtract (m : ℕ) (c : ℕ → ℤ → ℂ) :
    IsDiscExtractSupported m (discCoeffExtract m c) :=
  fun _ _ hnd ↦ discCoeffExtract_of_not_dvd c hnd

/-- Concrete non-zero producer for `IsDiscExtractSupported`: the Kronecker family supported at
$(\mu, D) = (0, 0)$ satisfies $4m \mid (0 + 0^2)$ (`\label{thm:disc-coeff-bijection}`). -/
theorem exists_ne_zero_isDiscExtractSupported (m : ℕ) :
    ∃ C : ZMod (2 * m) → ℕ → ℂ, IsDiscExtractSupported m C ∧ C ≠ 0 := by
  let C : ZMod (2 * m) → ℕ → ℂ := fun μ D ↦ if μ = 0 ∧ D = 0 then 1 else 0
  refine ⟨C, fun μ D hnd ↦ ?_, fun hzero ↦ ?_⟩
  · simp only [C, ite_eq_right_iff, and_imp]
    rintro rfl rfl
    refine absurd ?_ hnd
    rw [ZMod.val_zero]
    simp
  · have h00 := congr_fun (congr_fun hzero 0) 0
    simp [C] at h00

private theorem modEq_neg_sq_iff_dvd (m D : ℕ) (r₀ : ℤ) :
    (D : ℤ) ≡ -r₀ ^ 2 [ZMOD 4 * (m : ℤ)] ↔ (4 * (m : ℤ)) ∣ ((D : ℤ) + r₀ ^ 2) := by
  rw [Int.modEq_iff_dvd, show -r₀ ^ 2 - (D : ℤ) = -((D : ℤ) + r₀ ^ 2) by ring, dvd_neg]

/-- Congruence vanishing of `discCoeffExtract`: $C_\mu(D) = 0$ unless
$D \equiv -\tilde{\mu}^2 \pmod{4m}$ (`\label{thm:disc-coeff-bijection}`). -/
theorem discCoeffExtract_eq_zero_of_not_modEq (m : ℕ) (c : ℕ → ℤ → ℂ)
    (μ : ZMod (2 * m)) (D : ℕ)
    (hmod : ¬ ((D : ℤ) ≡ -(μ.val : ℤ) ^ 2 [ZMOD 4 * (m : ℤ)])) :
    discCoeffExtract m c μ D = 0 :=
  discCoeffExtract_of_not_dvd c ((modEq_neg_sq_iff_dvd m D _).not.mp hmod)

/-- The $\mathbb{C}$-submodule of congruence-supported discriminant families of index $m$
(`\label{def:disc-periodic-coeff}`). -/
def discExtractSupportedSubmodule (m : ℕ) : Submodule ℂ (ZMod (2 * m) → ℕ → ℂ) where
  carrier := {C | IsDiscExtractSupported m C}
  zero_mem' := isDiscExtractSupported_zero m
  add_mem' := IsDiscExtractSupported.add
  smul_mem' α _ hC := hC.smul α

@[simp]
theorem mem_discExtractSupportedSubmodule {m : ℕ} {C : ZMod (2 * m) → ℕ → ℂ} :
    C ∈ discExtractSupportedSubmodule m ↔ IsDiscExtractSupported m C := Iff.rfl

/-- Inverse reconstruction of an index-$m$ Fourier–Jacobi coefficient array from a discriminant
family $C_\mu(D)$ (`\label{def:disc-periodic-coeff}`). -/
def jacobiCoeffFromDisc (m : ℕ) (C : ZMod (2 * m) → ℕ → ℂ) (n : ℕ) (r : ℤ) : ℂ :=
  if r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) then
    C (r : ZMod (2 * m)) (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2))
  else 0

theorem jacobiCoeffFromDisc_of_le {m : ℕ} (C : ZMod (2 * m) → ℕ → ℂ) {n : ℕ} {r : ℤ}
    (hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    jacobiCoeffFromDisc m C n r =
      C (r : ZMod (2 * m)) (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2)) := by
  simp [jacobiCoeffFromDisc, hle]

theorem jacobiCoeffFromDisc_of_not_le {m : ℕ} (C : ZMod (2 * m) → ℕ → ℂ) {n : ℕ} {r : ℤ}
    (hnle : ¬ (r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ))) :
    jacobiCoeffFromDisc m C n r = 0 := by
  simp [jacobiCoeffFromDisc, hnle]

@[simp]
theorem jacobiCoeffFromDisc_zero (m : ℕ) : jacobiCoeffFromDisc m 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [jacobiCoeffFromDisc]

@[simp]
theorem jacobiCoeffFromDisc_add (m : ℕ) (C₁ C₂ : ZMod (2 * m) → ℕ → ℂ) :
    jacobiCoeffFromDisc m (C₁ + C₂) =
      jacobiCoeffFromDisc m C₁ + jacobiCoeffFromDisc m C₂ := by
  ext n r
  by_cases hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · simp [jacobiCoeffFromDisc_of_le _ hle]
  · simp [jacobiCoeffFromDisc_of_not_le _ hle]

@[simp]
theorem jacobiCoeffFromDisc_smul (m : ℕ) (α : ℂ) (C : ZMod (2 * m) → ℕ → ℂ) :
    jacobiCoeffFromDisc m (α • C) = α • jacobiCoeffFromDisc m C := by
  ext n r
  by_cases hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · simp [jacobiCoeffFromDisc_of_le _ hle]
  · simp [jacobiCoeffFromDisc_of_not_le _ hle]

/-- Every reconstructed array `jacobiCoeffFromDisc m C` satisfies `IsDiscPeriodicCoeff m`
(`\label{thm:disc-coeff-bijection}`). -/
theorem isDiscPeriodicCoeff_jacobiCoeffFromDisc (m : ℕ) (C : ZMod (2 * m) → ℕ → ℂ) :
    IsDiscPeriodicCoeff m (jacobiCoeffFromDisc m C) := by
  refine ⟨fun n r hlt ↦ jacobiCoeffFromDisc_of_not_le C (not_le.mpr hlt),
    fun n n' r r' hdisc hdvd ↦ ?_⟩
  have hcast : (r : ZMod (2 * m)) = (r' : ZMod (2 * m)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact_mod_cast hdvd
  have hiff : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) ↔ r' ^ 2 ≤ 4 * (n' : ℤ) * (m : ℤ) := by omega
  by_cases hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · rw [jacobiCoeffFromDisc_of_le C hle, jacobiCoeffFromDisc_of_le C (hiff.mp hle), hcast, hdisc]
  · rw [jacobiCoeffFromDisc_of_not_le C hle,
      jacobiCoeffFromDisc_of_not_le C (fun h ↦ hle (hiff.mpr h))]

/-- Concrete non-zero producer for `IsDiscPeriodicCoeff m`: reconstructing the $(0, 0)$ Kronecker
discriminant family yields a non-zero discriminant-periodic Jacobi array with $c(0, 0) = 1$
(`\label{thm:disc-coeff-bijection}`). -/
theorem exists_ne_zero_isDiscPeriodicCoeff (m : ℕ) :
    ∃ c : ℕ → ℤ → ℂ, IsDiscPeriodicCoeff m c ∧ c ≠ 0 := by
  let C : ZMod (2 * m) → ℕ → ℂ := fun _ D ↦ if D = 0 then 1 else 0
  refine ⟨jacobiCoeffFromDisc m C, isDiscPeriodicCoeff_jacobiCoeffFromDisc m C, fun hzero ↦ ?_⟩
  have h00 := congr_fun (congr_fun hzero 0) 0
  simp [jacobiCoeffFromDisc, C] at h00

private theorem intCast_zmod_val {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) :
    ((μ.val : ℤ) : ZMod (2 * m)) = μ := by
  have hm2 : NeZero (2 * m) := ⟨by omega⟩
  rw [Int.cast_natCast]
  exact @ZMod.natCast_zmod_val (2 * m) hm2 μ

private theorem zmod_val_dvd_sub {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (2 * (m : ℤ)) ∣ (r - ((r : ZMod (2 * m)).val : ℤ)) := by
  have hcast := intCast_zmod_val hm (r : ZMod (2 * m))
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * m)).mp hcast

private theorem four_mul_toNat_ediv {m : ℕ} (hm : 0 < m) (D : ℕ) (r : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + r ^ 2)) :
    4 * (Int.toNat (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) =
      (D : ℤ) + r ^ 2 := by
  have hn : (Int.toNat (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) : ℤ) =
      ((D : ℤ) + r ^ 2) / (4 * (m : ℤ)) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) (by omega))
  calc
    4 * (Int.toNat (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) =
        4 * (m : ℤ) * (((D : ℤ) + r ^ 2) / (4 * (m : ℤ))) := by
      rw [hn]
      ring
    _ = (D : ℤ) + r ^ 2 := Int.mul_ediv_cancel' hdvd

private theorem dvd_add_two_mul_sq {m D : ℕ} {μ : ZMod (2 * m)} (s : ℤ)
    (hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)) :
    (4 * (m : ℤ)) ∣ ((D : ℤ) + (2 * (m : ℤ) * s + (μ.val : ℤ)) ^ 2) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k + (m : ℤ) * s ^ 2 + s * (μ.val : ℤ), ?_⟩
  calc
    (D : ℤ) + (2 * (m : ℤ) * s + (μ.val : ℤ)) ^ 2 =
        ((D : ℤ) + (μ.val : ℤ) ^ 2) +
          4 * (m : ℤ) * ((m : ℤ) * s ^ 2 + s * (μ.val : ℤ)) := by ring
    _ = 4 * (m : ℤ) * (k + (m : ℤ) * s ^ 2 + s * (μ.val : ℤ)) := by
      rw [hk]
      ring

/-- Exact recovery of discriminant-periodic Jacobi coefficients (Eichler–Zagier Chapter I,
Section 5, eq.~(1)): for $m > 0$ and $r^2 \le 4nm$, $c(n, r) = C_{r \bmod 2m}(4nm - r^2)$
(`\label{thm:disc-coeff-bijection}`). -/
theorem eq_discCoeffExtract_of_isDiscPeriodicCoeff {m : ℕ} (hm : 0 < m)
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c) {n : ℕ} {r : ℤ}
    (hr : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    c n r =
      discCoeffExtract m c (r : ZMod (2 * m))
        (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2)) := by
  have hD : (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2) : ℤ) =
      4 * (n : ℤ) * (m : ℤ) - r ^ 2 :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨s, hs⟩ := zmod_val_dvd_sub hm r
  set r₀ : ℤ := ((r : ZMod (2 * m)).val : ℤ)
  have hsq : r ^ 2 = (r₀ + 2 * (m : ℤ) * s) ^ 2 := by rw [show r = r₀ + 2 * (m : ℤ) * s by omega]
  have hdvd : (4 * (m : ℤ)) ∣ ((Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2) : ℤ) + r₀ ^ 2) := by
    refine ⟨(n : ℤ) - s * r₀ - (m : ℤ) * s ^ 2, ?_⟩
    rw [hD, hsq]
    ring
  have hmul := four_mul_toNat_ediv hm (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2))
    ((r : ZMod (2 * m)).val : ℤ) hdvd
  rw [discCoeffExtract_of_dvd c hdvd]
  exact hc.2 _ n _ r (by omega) ⟨s, hs⟩

/-- Left-inverse round-trip: reconstructing from `discCoeffExtract m c` recovers every
discriminant-periodic array $c$ (`\label{thm:disc-coeff-bijection}`). -/
theorem jacobiCoeffFromDisc_discCoeffExtract {m : ℕ} (hm : 0 < m)
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c) :
    jacobiCoeffFromDisc m (discCoeffExtract m c) = c := by
  ext n r
  by_cases hr : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · rw [jacobiCoeffFromDisc_of_le _ hr]
    exact (eq_discCoeffExtract_of_isDiscPeriodicCoeff hm hc hr).symm
  · rw [jacobiCoeffFromDisc_of_not_le _ hr, hc.1 n r (not_le.mp hr)]

/-- Injectivity of `discCoeffExtract m` on `{c | IsDiscPeriodicCoeff m c}`
(`\label{thm:disc-coeff-bijection}`). -/
theorem discCoeffExtract_injective {m : ℕ} (hm : 0 < m)
    {c₁ c₂ : ℕ → ℤ → ℂ}
    (hc₁ : IsDiscPeriodicCoeff m c₁) (hc₂ : IsDiscPeriodicCoeff m c₂)
    (hEq : discCoeffExtract m c₁ = discCoeffExtract m c₂) :
    c₁ = c₂ := by
  rw [← jacobiCoeffFromDisc_discCoeffExtract hm hc₁,
    ← jacobiCoeffFromDisc_discCoeffExtract hm hc₂, hEq]

/-- Right-inverse round-trip: extracting discriminant coefficients from `jacobiCoeffFromDisc m C`
recovers every congruence-supported family $C$ (`\label{thm:disc-coeff-bijection}`). -/
theorem discCoeffExtract_jacobiCoeffFromDisc {m : ℕ} (hm : 0 < m)
    {C : ZMod (2 * m) → ℕ → ℂ} (hC : IsDiscExtractSupported m C) :
    discCoeffExtract m (jacobiCoeffFromDisc m C) = C := by
  ext μ D
  by_cases hdvd : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)
  · have hmul := four_mul_toNat_ediv hm D (μ.val : ℤ) hdvd
    have hle :
        (μ.val : ℤ) ^ 2 ≤
          4 * (Int.toNat (((D : ℤ) + (μ.val : ℤ) ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) := by
      omega
    have htoNat :
        Int.toNat
          (4 * (Int.toNat (((D : ℤ) + (μ.val : ℤ) ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) -
            (μ.val : ℤ) ^ 2) = D := by
      have hsub :
          4 * (Int.toNat (((D : ℤ) + (μ.val : ℤ) ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) -
            (μ.val : ℤ) ^ 2 = (D : ℤ) := by omega
      rw [hsub, Int.toNat_natCast]
    rw [discCoeffExtract_of_dvd _ hdvd, jacobiCoeffFromDisc_of_le C hle,
      intCast_zmod_val hm μ, htoNat]
  · rw [discCoeffExtract_of_not_dvd _ hdvd, hC μ D hdvd]

/-- Canonical $\mathbb{C}$-linear isomorphism between index-$m$ discriminant-periodic Fourier–Jacobi
coefficient arrays and congruence-supported discriminant families
(`\label{thm:disc-coeff-bijection}`). -/
def discCoeffExtractLinearEquiv (m : ℕ) [NeZero m] :
    discPeriodicCoeffSubmodule m ≃ₗ[ℂ] discExtractSupportedSubmodule m where
  toFun c := ⟨discCoeffExtract m c.1, isDiscExtractSupported_discCoeffExtract m c.1⟩
  invFun C := ⟨jacobiCoeffFromDisc m C.1, isDiscPeriodicCoeff_jacobiCoeffFromDisc m C.1⟩
  map_add' _ _ := Subtype.ext (discCoeffExtract_add m _ _)
  map_smul' α _ := Subtype.ext (discCoeffExtract_smul m α _)
  left_inv c := Subtype.ext (jacobiCoeffFromDisc_discCoeffExtract (NeZero.pos m) c.2)
  right_inv C := Subtype.ext (discCoeffExtract_jacobiCoeffFromDisc (NeZero.pos m) C.2)

@[simp]
theorem discCoeffExtractLinearEquiv_apply (m : ℕ) [NeZero m]
    (c : discPeriodicCoeffSubmodule m) :
    (discCoeffExtractLinearEquiv m c : ZMod (2 * m) → ℕ → ℂ) = discCoeffExtract m c.1 :=
  rfl

@[simp]
theorem discCoeffExtractLinearEquiv_symm_apply (m : ℕ) [NeZero m]
    (C : discExtractSupportedSubmodule m) :
    ((discCoeffExtractLinearEquiv m).symm C : ℕ → ℤ → ℂ) = jacobiCoeffFromDisc m C.1 :=
  rfl

/-! ### 3. Fractional-$q$ Component Series and Eichler–Zagier Series Decomposition -/

/-- The $\mu$-th fractional-$q$ theta component series
$h_\mu(\tau) = \sum_{D = 0}^\infty C_\mu(D)\,\exp(2\pi i (D / (4m)) \tau)$ on the upper half-plane
(`\label{def:theta-component-series}`). -/
def thetaComponentSeries (m : ℕ) (C : ZMod (2 * m) → ℕ → ℂ)
    (μ : ZMod (2 * m)) (τ : ℍ) : ℂ :=
  ∑' D : ℕ,
    C μ D * Complex.exp (2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ))

@[simp]
theorem thetaComponentSeries_zero (m : ℕ) (μ : ZMod (2 * m)) (τ : ℍ) :
    thetaComponentSeries m 0 μ τ = 0 := by
  simp [thetaComponentSeries]

@[simp]
theorem thetaComponentSeries_smul (m : ℕ) (α : ℂ) (C : ZMod (2 * m) → ℕ → ℂ)
    (μ : ZMod (2 * m)) (τ : ℍ) :
    thetaComponentSeries m (α • C) μ τ = α * thetaComponentSeries m C μ τ := by
  simp only [thetaComponentSeries, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- When $C_\mu$ vanishes outside a finite set $S \subset \mathbb{N}$, `thetaComponentSeries`
reduces to a finite sum over $D \in S$ (`\label{def:theta-component-series}`). -/
theorem thetaComponentSeries_eq_sum_of_support (m : ℕ) (C : ZMod (2 * m) → ℕ → ℂ)
    (μ : ZMod (2 * m)) (τ : ℍ) (S : Finset ℕ)
    (hS : ∀ D : ℕ, D ∉ S → C μ D = 0) :
    thetaComponentSeries m C μ τ =
      ∑ D ∈ S,
        C μ D * Complex.exp (2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ)) := by
  simp only [thetaComponentSeries]
  exact tsum_eq_sum fun D hD ↦ by simp [hS D hD]

/-- Modular $T$-shift eigenphase of `thetaComponentSeries` under $\tau \mapsto \tau + 1$: when
$C_\mu(D) = 0$ outside $D \equiv -\tilde{\mu}^2 \pmod{4m}$, translating $\tau$ by $1$ multiplies
$h_\mu$ by $\exp(-2\pi i \tilde{\mu}^2 / (4m))$ (`\label{thm:theta-component-t-shift-symm}`). -/
theorem thetaComponentSeries_t_shift {m : ℕ} (hm : 0 < m)
    {C : ZMod (2 * m) → ℕ → ℂ} {μ : ZMod (2 * m)}
    (hC : ∀ D : ℕ, ¬ ((D : ℤ) ≡ -(μ.val : ℤ) ^ 2 [ZMOD 4 * (m : ℤ)]) → C μ D = 0)
    {τ τ' : ℍ} (hτ' : (τ' : ℂ) = (τ : ℂ) + 1) :
    thetaComponentSeries m C μ τ' =
      Complex.exp (-2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        thetaComponentSeries m C μ τ := by
  have hm_ne : (4 * (m : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne')
  simp only [thetaComponentSeries, hτ', ← tsum_mul_left]
  refine tsum_congr fun D ↦ ?_
  by_cases hmod : (D : ℤ) ≡ -(μ.val : ℤ) ^ 2 [ZMOD 4 * (m : ℤ)]
  · obtain ⟨k, hk⟩ := (modEq_neg_sq_iff_dvd m D (μ.val : ℤ)).mp hmod
    have hk_c : (D : ℂ) + (μ.val : ℂ) ^ 2 = 4 * (m : ℂ) * (k : ℂ) := by exact_mod_cast hk
    have hdiv : (D : ℂ) / (4 * (m : ℂ)) = (k : ℂ) - (μ.val : ℂ) ^ 2 / (4 * (m : ℂ)) := by
      rw [eq_sub_iff_add_eq, ← add_div, hk_c, mul_div_cancel_left₀ _ hm_ne]
    have hexp_split :
        2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * ((τ : ℂ) + 1) =
          (k : ℂ) * (2 * Real.pi * Complex.I) +
            (-2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ))) +
              2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ)) := by
      rw [show 2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * ((τ : ℂ) + 1) =
          2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) by ring, hdiv]
      ring
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
    ring
  · simp [hC D hmod]

/-- Specialization of `thetaComponentSeries_t_shift` to the additive `ℝ`-action `(1 : ℝ) +ᵥ τ` on
the upper half-plane $\mathbb{H}$ (`\label{thm:theta-component-t-shift-symm}`). -/
theorem thetaComponentSeries_vadd_one {m : ℕ} (hm : 0 < m)
    {C : ZMod (2 * m) → ℕ → ℂ} (hC : IsDiscExtractSupported m C)
    (μ : ZMod (2 * m)) (τ : ℍ) :
    thetaComponentSeries m C μ ((1 : ℝ) +ᵥ τ) =
      Complex.exp (-2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        thetaComponentSeries m C μ τ := by
  refine thetaComponentSeries_t_shift hm (fun D hmod ↦ ?_) ?_
  · rw [modEq_neg_sq_iff_dvd] at hmod
    exact hC μ D hmod
  · rw [UpperHalfPlane.coe_vadd]
    norm_num
    exact add_comm _ _

/-- Sign symmetry of extracted discriminant coefficients: if $c(n, -r) = (-1)^k c(n, r)$ for an
index-$m$ discriminant-periodic array $c$, then $C_{-\mu}(D) = (-1)^k C_\mu(D)$
(`\label{thm:theta-component-t-shift-symm}`). -/
theorem discCoeffExtract_neg {m : ℕ} (hm : 0 < m) {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) {k : ℕ}
    (hsign : ∀ (n : ℕ) (r : ℤ), c n (-r) = (-1 : ℂ) ^ k * c n r)
    (μ : ZMod (2 * m)) (D : ℕ) :
    discCoeffExtract m c (-μ) D = (-1 : ℂ) ^ k * discCoeffExtract m c μ D := by
  have hcast : (((-μ).val : ℤ) : ZMod (2 * m)) = ((-((μ.val : ℤ)) : ℤ) : ZMod (2 * m)) := by
    rw [intCast_zmod_val hm (-μ), Int.cast_neg, intCast_zmod_val hm μ]
  have hdvd_sum : (2 * (m : ℤ)) ∣ (((-μ).val : ℤ) + (μ.val : ℤ)) := by
    have hdvd_nat :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (-((μ.val : ℤ))) ((-μ).val : ℤ) (2 * m)).mp hcast.symm
    rw [sub_neg_eq_add] at hdvd_nat
    exact_mod_cast hdvd_nat
  obtain ⟨q, hq⟩ := hdvd_sum
  have hdvd_sq : (4 * (m : ℤ)) ∣ (((-μ).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) := by
    refine ⟨(m : ℤ) * q ^ 2 - q * (μ.val : ℤ), ?_⟩
    rw [show ((-μ).val : ℤ) = 2 * (m : ℤ) * q - (μ.val : ℤ) by omega]
    ring
  have hdvd_iff :
      (4 * (m : ℤ)) ∣ ((D : ℤ) + ((-μ).val : ℤ) ^ 2) ↔
        (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2) :=
    ⟨fun h₁ ↦ by
      simpa [show (D : ℤ) + ((-μ).val : ℤ) ^ 2 - (((-μ).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) =
        (D : ℤ) + (μ.val : ℤ) ^ 2 by ring] using dvd_sub h₁ hdvd_sq,
     fun h₀ ↦ by
      simpa [show (D : ℤ) + (μ.val : ℤ) ^ 2 + (((-μ).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) =
        (D : ℤ) + ((-μ).val : ℤ) ^ 2 by ring] using dvd_add h₀ hdvd_sq⟩
  by_cases hdvd₀ : (4 * (m : ℤ)) ∣ ((D : ℤ) + (μ.val : ℤ) ^ 2)
  · have hdvd₁ : (4 * (m : ℤ)) ∣ ((D : ℤ) + ((-μ).val : ℤ) ^ 2) := hdvd_iff.mpr hdvd₀
    have hn₀ := four_mul_toNat_ediv hm D (μ.val : ℤ) hdvd₀
    have hn₁ := four_mul_toNat_ediv hm D ((-μ).val : ℤ) hdvd₁
    have hdisc :
        4 * (Int.toNat (((D : ℤ) + (μ.val : ℤ) ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) -
            (-(μ.val : ℤ)) ^ 2 =
          4 * (Int.toNat (((D : ℤ) + ((-μ).val : ℤ) ^ 2) / (4 * (m : ℤ))) : ℤ) * (m : ℤ) -
            ((-μ).val : ℤ) ^ 2 := by
      rw [neg_sq]
      omega
    have hc_eq := hc.2 _ _ (-(μ.val : ℤ)) ((-μ).val : ℤ) hdisc ⟨q, by omega⟩
    rw [discCoeffExtract_of_dvd c hdvd₁, discCoeffExtract_of_dvd c hdvd₀, hc_eq, hsign]
  · have hdvd₁ : ¬ ((4 * (m : ℤ)) ∣ ((D : ℤ) + ((-μ).val : ℤ) ^ 2)) :=
      fun h ↦ hdvd₀ (hdvd_iff.mp h)
    rw [discCoeffExtract_of_not_dvd c hdvd₁, discCoeffExtract_of_not_dvd c hdvd₀, mul_zero]

/-- Sign symmetry of theta component series: if $c(n, -r) = (-1)^k c(n, r)$ for an index-$m$
discriminant-periodic array $c$, then $h_{-\mu}(\tau) = (-1)^k h_\mu(\tau)$
(`\label{thm:theta-component-t-shift-symm}`). -/
theorem thetaComponentSeries_neg {m : ℕ} (hm : 0 < m) {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) {k : ℕ}
    (hsign : ∀ (n : ℕ) (r : ℤ), c n (-r) = (-1 : ℂ) ^ k * c n r)
    (μ : ZMod (2 * m)) (τ : ℍ) :
    thetaComponentSeries m (discCoeffExtract m c) (-μ) τ =
      (-1 : ℂ) ^ k * thetaComponentSeries m (discCoeffExtract m c) μ τ := by
  simp only [thetaComponentSeries, ← tsum_mul_left]
  refine tsum_congr fun D ↦ ?_
  rw [discCoeffExtract_neg hm hc hsign μ D, mul_assoc]

/-- Exact coordinate bijection between the hyperbolic Fourier–Jacobi support
$\{(n, r) \in \mathbb{N} \times \mathbb{Z} : r^2 \le 4nm\}$ and the congruence-supported
discriminant-theta index set
$\{(\mu, D, s) \in (\mathbb{Z}/2m\mathbb{Z}) \times \mathbb{N} \times \mathbb{Z} :
4m \mid (D + \tilde{\mu}^2)\}$ (`\label{def:theta-component-series}`,
`\label{thm:eichler-zagier-theta-series-decomp}`). -/
def discCoeffExtractIdxEquiv (m : ℕ) [NeZero m] :
    {p : ℕ × ℤ // p.2 ^ 2 ≤ 4 * (p.1 : ℤ) * (m : ℤ)} ≃
      {q : ZMod (2 * m) × ℕ × ℤ // (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)} where
  toFun p :=
    ⟨((p.1.2 : ZMod (2 * m)),
      Int.toNat (4 * (p.1.1 : ℤ) * (m : ℤ) - p.1.2 ^ 2),
      (p.1.2 - ((p.1.2 : ZMod (2 * m)).val : ℤ)) / (2 * (m : ℤ))), by
      have hm : 0 < m := NeZero.pos m
      have hD : (Int.toNat (4 * (p.1.1 : ℤ) * (m : ℤ) - p.1.2 ^ 2) : ℤ) =
          4 * (p.1.1 : ℤ) * (m : ℤ) - p.1.2 ^ 2 :=
        Int.toNat_of_nonneg (sub_nonneg.mpr p.2)
      set r₀ : ℤ := ((p.1.2 : ZMod (2 * m)).val : ℤ)
      set s : ℤ := (p.1.2 - r₀) / (2 * (m : ℤ))
      have hrs : 2 * (m : ℤ) * s = p.1.2 - r₀ := Int.mul_ediv_cancel' (zmod_val_dvd_sub hm p.1.2)
      have hsq : p.1.2 ^ 2 = (2 * (m : ℤ) * s + r₀) ^ 2 := by
        rw [show p.1.2 = 2 * (m : ℤ) * s + r₀ by omega]
      refine ⟨(p.1.1 : ℤ) - (m : ℤ) * s ^ 2 - s * r₀, ?_⟩
      dsimp only
      rw [hD, hsq]
      ring⟩
  invFun q :=
    ⟨(Int.toNat
        (((q.1.2.1 : ℤ) + (2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) ^ 2) / (4 * (m : ℤ))),
      2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)), by
      have hmul := four_mul_toNat_ediv (NeZero.pos m) q.1.2.1
        (2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) (dvd_add_two_mul_sq q.1.2.2 q.2)
      dsimp only
      omega⟩
  left_inv p := by
    have hm : 0 < m := NeZero.pos m
    rcases p with ⟨⟨n, r⟩, hnr⟩
    have hD : (Int.toNat (4 * (n : ℤ) * (m : ℤ) - r ^ 2) : ℤ) = 4 * (n : ℤ) * (m : ℤ) - r ^ 2 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hnr)
    have hrs :
        2 * (m : ℤ) * ((r - ((r : ZMod (2 * m)).val : ℤ)) / (2 * (m : ℤ))) +
          ((r : ZMod (2 * m)).val : ℤ) = r := by
      have h := Int.mul_ediv_cancel' (zmod_val_dvd_sub hm r)
      omega
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      rw [hrs, hD, show 4 * (n : ℤ) * (m : ℤ) - r ^ 2 + r ^ 2 = (4 * (m : ℤ)) * (n : ℤ) by ring,
        Int.mul_ediv_cancel_left _ (by omega), Int.toNat_natCast]
    · dsimp only
      exact hrs
  right_inv q := by
    have hm : 0 < m := NeZero.pos m
    rcases q with ⟨⟨μ, D, s⟩, hdvd⟩
    set r : ℤ := 2 * (m : ℤ) * s + (μ.val : ℤ)
    have hmul := four_mul_toNat_ediv hm D r (dvd_add_two_mul_sq s hdvd)
    have hr_mod : (r : ZMod (2 * m)) = μ := by
      dsimp only [r]
      have h2m : ((2 * (m : ℤ) * s : ℤ) : ZMod (2 * m)) = 0 := by
        have hcast : ((2 * (m : ℤ) * s : ℤ) : ZMod (2 * m)) =
            (((2 * m : ℕ) : ZMod (2 * m)) * (s : ZMod (2 * m))) := by
          push_cast
          ring
        rw [hcast, ZMod.natCast_self, zero_mul]
      rw [Int.cast_add, h2m, zero_add, intCast_zmod_val hm μ]
    refine Subtype.ext (Prod.ext hr_mod (Prod.ext ?_ ?_))
    · dsimp only
      rw [hmul, show (D : ℤ) + r ^ 2 - r ^ 2 = (D : ℤ) by ring, Int.toNat_natCast]
    · dsimp only
      have hsub : r - (μ.val : ℤ) = (2 * (m : ℤ)) * s := by
        dsimp only [r]
        ring
      rw [hr_mod, hsub, Int.mul_ediv_cancel_left _ (by omega)]

theorem discCoeffExtractIdxEquiv_symm_snd (m : ℕ) [NeZero m]
    (q : {q : ZMod (2 * m) × ℕ × ℤ // (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)}) :
    ((discCoeffExtractIdxEquiv m).symm q).1.2 =
      2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ) :=
  rfl

theorem discCoeffExtractIdxEquiv_symm_four_mul (m : ℕ) [NeZero m]
    (q : {q : ZMod (2 * m) × ℕ × ℤ // (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)}) :
    4 * (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℤ) * (m : ℤ) =
      (q.1.2.1 : ℤ) + (2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) ^ 2 :=
  four_mul_toNat_ediv (NeZero.pos m) q.1.2.1 _ (dvd_add_two_mul_sq q.1.2.2 q.2)

/-- Absolute summability of each index-$m$ unary theta series $\vartheta_{m,\mu}(\tau, z)$ on
$\mathbb{H} \times \mathbb{C}$ (`\label{thm:eichler-zagier-theta-series-decomp}`). -/
theorem thetaComponentSeries_summable_unaryTheta (m : ℕ) [NeZero m]
    (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) :
    Summable fun s : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ((((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
          ((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) * z)) := by
  have hm : 0 < m := NeZero.pos m
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let z' : ℂ := 2 * (m : ℂ) * z + (μ.val : ℂ) * (τ : ℂ)
  let τ' : ℂ := 2 * (m : ℂ) * (τ : ℂ)
  have hτ'_im : 0 < τ'.im := by
    rw [show τ'.im = 2 * (m : ℝ) * τ.im by simp [τ', Complex.mul_im]]
    exact mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hm)) τ.im_pos
  have hsum := (hasSum_jacobiTheta₂_term z' hτ'_im).summable.mul_left
    (Complex.exp (2 * Real.pi * Complex.I *
      (((μ.val : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) + (μ.val : ℂ) * z)))
  refine hsum.congr fun s ↦ ?_
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  dsimp only [z', τ']
  push_cast
  field_simp [hm_ne]
  ring

private theorem jacobiTerm_symm_eq (m : ℕ) [NeZero m]
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c) (τ : ℍ) (z : ℂ)
    (q : {q : ZMod (2 * m) × ℕ × ℤ // (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)}) :
    c ((discCoeffExtractIdxEquiv m).symm q).1.1 ((discCoeffExtractIdxEquiv m).symm q).1.2 *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((discCoeffExtractIdxEquiv m).symm q).1.1 : ℂ) * (τ : ℂ) +
            (((discCoeffExtractIdxEquiv m).symm q).1.2 : ℂ) * z)) =
      (discCoeffExtract m c q.1.1 q.1.2.1 *
        Complex.exp (2 * Real.pi * Complex.I * ((q.1.2.1 : ℂ) / (4 * (m : ℂ))) * (τ : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
          ((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) * z)) := by
  have hm : 0 < m := NeZero.pos m
  have h4m_ne : (4 * (m : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm.ne')
  have hq_eq : discCoeffExtractIdxEquiv m ((discCoeffExtractIdxEquiv m).symm q) = q :=
    Equiv.apply_symm_apply _ q
  have hc_eq :
      c ((discCoeffExtractIdxEquiv m).symm q).1.1 ((discCoeffExtractIdxEquiv m).symm q).1.2 =
        discCoeffExtract m c q.1.1 q.1.2.1 := by
    have hrec := eq_discCoeffExtract_of_isDiscPeriodicCoeff hm hc
      ((discCoeffExtractIdxEquiv m).symm q).2
    have hfst : (((discCoeffExtractIdxEquiv m).symm q).1.2 : ZMod (2 * m)) = q.1.1 :=
      congr_arg (fun x : {q : ZMod (2 * m) × ℕ × ℤ //
        (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)} ↦ x.1.1) hq_eq
    have hsnd :
        Int.toNat
          (4 * (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℤ) * (m : ℤ) -
            ((discCoeffExtractIdxEquiv m).symm q).1.2 ^ 2) = q.1.2.1 :=
      congr_arg (fun x : {q : ZMod (2 * m) × ℕ × ℤ //
        (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)} ↦ x.1.2.1) hq_eq
    rw [hfst, hsnd] at hrec
    exact hrec
  have hfour_c :
      4 * (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℂ) * (m : ℂ) =
        (q.1.2.1 : ℂ) + ((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) ^ 2 := by
    exact_mod_cast discCoeffExtractIdxEquiv_symm_four_mul m q
  have hn_c :
      (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℂ) =
        ((q.1.2.1 : ℂ) + ((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) ^ 2) /
          (4 * (m : ℂ)) := by
    rw [eq_div_iff h4m_ne]
    calc
      (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℂ) * (4 * (m : ℂ)) =
          4 * (((discCoeffExtractIdxEquiv m).symm q).1.1 : ℂ) * (m : ℂ) := by ring
      _ = (q.1.2.1 : ℂ) + ((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) ^ 2 := hfour_c
  have hr_c :
      (((discCoeffExtractIdxEquiv m).symm q).1.2 : ℂ) =
        ((2 * (m : ℤ) * q.1.2.2 + (q.1.1.val : ℤ)) : ℂ) := by
    exact_mod_cast discCoeffExtractIdxEquiv_symm_snd m q
  rw [hc_eq, mul_assoc (discCoeffExtract m c q.1.1 q.1.2.1), ← Complex.exp_add]
  congr 2
  rw [hn_c, hr_c]
  ring

private theorem indicator_support_fourier (m : ℕ) {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff m c) (τ : ℍ) (z : ℂ) :
    {p : ℕ × ℤ | p.2 ^ 2 ≤ 4 * (p.1 : ℤ) * (m : ℤ)}.indicator
        (fun p ↦ c p.1 p.2 *
          Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))) =
      fun p ↦ c p.1 p.2 *
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z)) := by
  classical
  ext p
  by_cases hp : p ∈ {p : ℕ × ℤ | p.2 ^ 2 ≤ 4 * (p.1 : ℤ) * (m : ℤ)}
  · exact Set.indicator_of_mem hp _
  · rw [Set.indicator_of_notMem hp]
    simp [hc.1 p.1 p.2 (not_le.mp hp)]

/-- Eichler–Zagier Theorem 5.1 analytic theta series decomposition: for any jointly summable
index-$m$ discriminant-periodic Fourier–Jacobi expansion, grouping by residue modulo $2m$ expresses
the double Fourier–Jacobi series as $\sum_{\mu \in \mathbb{Z}/2m\mathbb{Z}} h_\mu(\tau)\,
\vartheta_{m,\mu}(\tau, z)$ (`\label{thm:eichler-zagier-theta-series-decomp}`). -/
theorem thetaComponentSeries_fourier_eq (m : ℕ) [NeZero m]
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c) (τ : ℍ) (z : ℂ)
    (hsum : Summable fun p : ℕ × ℤ ↦
      c p.1 p.2 * Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))) :
    ∑ μ : ZMod (2 * m),
      thetaComponentSeries m (discCoeffExtract m c) μ τ *
        (∑' s : ℤ, Complex.exp (2 * Real.pi * Complex.I *
          ((((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
            ((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) * z))) =
      ∑' n : ℕ, ∑' r : ℤ,
        c n r * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (τ : ℂ) + (r : ℂ) * z)) := by
  classical
  let F : ℕ × ℤ → ℂ := fun p ↦
    c p.1 p.2 * Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))
  let hT : ZMod (2 * m) → ℕ → ℂ := fun μ D ↦
    discCoeffExtract m c μ D *
      Complex.exp (2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ))
  let θT : ZMod (2 * m) → ℤ → ℂ := fun μ s ↦
    Complex.exp (2 * Real.pi * Complex.I *
      ((((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
        ((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) * z))
  let G : ZMod (2 * m) × ℕ × ℤ → ℂ := fun q ↦ hT q.1 q.2.1 * θT q.1 q.2.2
  let S_set : Set (ℕ × ℤ) := {p | p.2 ^ 2 ≤ 4 * (p.1 : ℤ) * (m : ℤ)}
  let T_set : Set (ZMod (2 * m) × ℕ × ℤ) :=
    {q | (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)}
  have hind_F : S_set.indicator F = F := indicator_support_fourier m hc τ z
  have hind_G : T_set.indicator G = G := by
    ext q
    by_cases hq : q ∈ T_set
    · exact Set.indicator_of_mem hq G
    · rw [Set.indicator_of_notMem hq]
      simp [G, hT, discCoeffExtract_of_not_dvd c hq]
  have hsum_S : Summable (F ∘ Subtype.val : S_set → ℂ) := by
    rwa [summable_subtype_iff_indicator, hind_F]
  have hcongr_T :
      (fun q : T_set ↦ F ((discCoeffExtractIdxEquiv m).symm q).1) = (G ∘ Subtype.val) :=
    funext fun q ↦ jacobiTerm_symm_eq m hc τ z q
  have hsum_G : Summable G := by
    rw [← hind_G, ← summable_subtype_iff_indicator, ← hcongr_T]
    exact ((discCoeffExtractIdxEquiv m).symm.summable_iff).mpr hsum_S
  have htsum_FG : (∑' q : ZMod (2 * m) × ℕ × ℤ, G q) = ∑' p : ℕ × ℤ, F p := by
    calc
      (∑' q : ZMod (2 * m) × ℕ × ℤ, G q) = ∑' q : T_set, G q.1 := by rw [tsum_subtype, hind_G]
      _ = ∑' q : T_set, F ((discCoeffExtractIdxEquiv m).symm q).1 :=
        tsum_congr fun q ↦ (jacobiTerm_symm_eq m hc τ z q).symm
      _ = ∑' p : S_set, F p.1 := (discCoeffExtractIdxEquiv m).symm.tsum_eq (fun p ↦ F p.1)
      _ = ∑' p : ℕ × ℤ, F p := by rw [tsum_subtype, hind_F]
  calc
    ∑ μ : ZMod (2 * m), thetaComponentSeries m (discCoeffExtract m c) μ τ * (∑' s : ℤ, θT μ s) =
        ∑ μ : ZMod (2 * m), ∑' D : ℕ, ∑' s : ℤ, hT μ D * θT μ s := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [show thetaComponentSeries m (discCoeffExtract m c) μ τ = ∑' D : ℕ, hT μ D from rfl,
        ← tsum_mul_right]
      exact tsum_congr fun _ ↦ tsum_mul_left.symm
    _ = ∑ μ : ZMod (2 * m), ∑' ds : ℕ × ℤ, G (μ, ds) :=
      Finset.sum_congr rfl fun μ _ ↦ (hsum_G.prod_factor μ).tsum_prod.symm
    _ = ∑' μ : ZMod (2 * m), ∑' ds : ℕ × ℤ, G (μ, ds) := (tsum_fintype _).symm
    _ = ∑' q : ZMod (2 * m) × ℕ × ℤ, G q := hsum_G.tsum_prod.symm
    _ = ∑' p : ℕ × ℤ, F p := htsum_FG
    _ = ∑' n : ℕ, ∑' r : ℤ, F (n, r) := hsum.tsum_prod

/-- Finite-discriminant-support Eichler–Zagier series decomposition: if `discCoeffExtract m c` is
supported on a finite set $S \subset \mathbb{N}$ of discriminants, joint summability holds
automatically on $\mathbb{H} \times \mathbb{C}$ and the theta decomposition identity holds without
any external summability hypothesis (`\label{thm:eichler-zagier-theta-series-decomp}`). -/
theorem thetaComponentSeries_fourier_eq_of_finite_support (m : ℕ) [NeZero m]
    {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff m c)
    {S : Finset ℕ} (hS : ∀ (μ : ZMod (2 * m)) (D : ℕ), D ∉ S → discCoeffExtract m c μ D = 0)
    (τ : ℍ) (z : ℂ) :
    ∑ μ : ZMod (2 * m),
      thetaComponentSeries m (discCoeffExtract m c) μ τ *
        (∑' s : ℤ, Complex.exp (2 * Real.pi * Complex.I *
          ((((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
            ((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) * z))) =
      ∑' n : ℕ, ∑' r : ℤ,
        c n r * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (τ : ℂ) + (r : ℂ) * z)) := by
  classical
  let hT : ZMod (2 * m) → ℕ → ℂ := fun μ D ↦
    discCoeffExtract m c μ D *
      Complex.exp (2 * Real.pi * Complex.I * ((D : ℂ) / (4 * (m : ℂ))) * (τ : ℂ))
  let θT : ZMod (2 * m) → ℤ → ℂ := fun μ s ↦
    Complex.exp (2 * Real.pi * Complex.I *
      ((((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
        ((2 * (m : ℤ) * s + (μ.val : ℤ)) : ℂ) * z))
  let G : ZMod (2 * m) × ℕ × ℤ → ℂ := fun q ↦ hT q.1 q.2.1 * θT q.1 q.2.2
  have hG_piece (μ₀ : ZMod (2 * m)) (D₀ : ℕ) :
      Summable (fun q : ZMod (2 * m) × ℕ × ℤ ↦
        if q.1 = μ₀ ∧ q.2.1 = D₀ then hT μ₀ D₀ * θT μ₀ q.2.2 else 0) := by
    let emb : ℤ → ZMod (2 * m) × ℕ × ℤ := fun s ↦ (μ₀, D₀, s)
    have hinj : Injective emb := fun _ _ h ↦ by simpa [emb] using h
    rw [← hinj.summable_iff]
    · refine ((thetaComponentSeries_summable_unaryTheta m μ₀ τ z).mul_left (hT μ₀ D₀)).congr
        fun s ↦ ?_
      simp [emb, θT]
    · intro q hq
      simp [show ¬ (q.1 = μ₀ ∧ q.2.1 = D₀) from fun h ↦
        hq ⟨q.2.2, Prod.ext h.1.symm (Prod.ext h.2.symm rfl)⟩]
  have hsum_G : Summable G := by
    refine (summable_sum (s := Finset.univ) fun μ₀ _ ↦
      summable_sum (s := S) fun D₀ _ ↦ hG_piece μ₀ D₀).congr fun q ↦ ?_
    rw [Finset.sum_eq_single q.1]
    · by_cases hmem : q.2.1 ∈ S
      · rw [Finset.sum_eq_single q.2.1]
        · simp [G]
        · exact fun _ _ hne ↦ by simp [hne.symm]
        · exact fun hnot ↦ absurd hmem hnot
      · rw [Finset.sum_eq_zero fun D₀ hD₀ ↦ by simp [show q.2.1 ≠ D₀ from fun e ↦ hmem (e ▸ hD₀)]]
        simp [G, hT, hS q.1 q.2.1 hmem]
    · exact fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
    · exact fun hnot ↦ absurd (Finset.mem_univ q.1) hnot
  let F : ℕ × ℤ → ℂ := fun p ↦
    c p.1 p.2 * Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) * z))
  let S_set : Set (ℕ × ℤ) := {p | p.2 ^ 2 ≤ 4 * (p.1 : ℤ) * (m : ℤ)}
  let T_set : Set (ZMod (2 * m) × ℕ × ℤ) :=
    {q | (4 * (m : ℤ)) ∣ ((q.2.1 : ℤ) + (q.1.val : ℤ) ^ 2)}
  have hcongr_S :
      (fun p : S_set ↦ G (discCoeffExtractIdxEquiv m p).1) = (F ∘ Subtype.val) := by
    ext p
    have heq := jacobiTerm_symm_eq m hc τ z (discCoeffExtractIdxEquiv m p)
    rw [Equiv.symm_apply_apply] at heq
    exact heq.symm
  have hsum_F : Summable F := by
    dsimp only [F]
    rw [← indicator_support_fourier m hc τ z, ← summable_subtype_iff_indicator, ← hcongr_S]
    exact ((discCoeffExtractIdxEquiv m).summable_iff).mpr
      (hsum_G.comp_injective Subtype.val_injective)
  exact thetaComponentSeries_fourier_eq m hc τ z hsum_F

/-! ### 4. Kohnen Plus-Space Scalar Isomorphism at Index $m = 1$ -/

/-- Kohnen plus-space support predicate on scalar Fourier sequences $a : \mathbb{N} \to \mathbb{C}$:
$a(D) = 0$ whenever $D \equiv 1 \pmod{4}$ or $D \equiv 2 \pmod{4}$, restricting support to
discriminants $D \equiv 0, 3 \pmod{4}$ (`\label{def:kohnen-plus-support}`). -/
def IsKohnenPlusSupport (a : ℕ → ℂ) : Prop :=
  ∀ D : ℕ, D % 4 = 1 ∨ D % 4 = 2 → a D = 0

theorem isKohnenPlusSupport_iff {a : ℕ → ℂ} :
    IsKohnenPlusSupport a ↔ ∀ D : ℕ, D % 4 = 1 ∨ D % 4 = 2 → a D = 0 :=
  Iff.rfl

/-- Equivalent residue characterization of `IsKohnenPlusSupport`: every non-zero coefficient lies at
$D \equiv 0 \pmod{4}$ or $D \equiv 3 \pmod{4}$ (`\label{def:kohnen-plus-support}`). -/
theorem isKohnenPlusSupport_iff_mod_four {a : ℕ → ℂ} :
    IsKohnenPlusSupport a ↔ ∀ D : ℕ, a D ≠ 0 → D % 4 = 0 ∨ D % 4 = 3 := by
  constructor
  · intro ha D hne
    have hnot : ¬ (D % 4 = 1 ∨ D % 4 = 2) := fun h ↦ hne (ha D h)
    omega
  · intro ha D h12
    by_contra hne
    have h03 := ha D hne
    omega

@[simp]
theorem isKohnenPlusSupport_zero : IsKohnenPlusSupport 0 :=
  fun _ _ ↦ rfl

theorem IsKohnenPlusSupport.add {a₁ a₂ : ℕ → ℂ}
    (h₁ : IsKohnenPlusSupport a₁) (h₂ : IsKohnenPlusSupport a₂) :
    IsKohnenPlusSupport (a₁ + a₂) :=
  fun D hD ↦ by simp [h₁ D hD, h₂ D hD]

theorem IsKohnenPlusSupport.smul {a : ℕ → ℂ}
    (ha : IsKohnenPlusSupport a) (α : ℂ) :
    IsKohnenPlusSupport (α • a) :=
  fun D hD ↦ by simp [ha D hD]

/-- Concrete non-zero producer for `IsKohnenPlusSupport` supported at discriminant $D = 3$
(`\label{def:kohnen-plus-support}`). -/
theorem isKohnenPlusSupport_single_three :
    IsKohnenPlusSupport (fun D : ℕ ↦ if D = 3 then 1 else 0) := by
  intro D hD
  have hne : D ≠ 3 := by omega
  simp [hne]

/-- Concrete non-zero producer for `IsKohnenPlusSupport` supported at discriminant $D = 4$
(`\label{def:kohnen-plus-support}`). -/
theorem isKohnenPlusSupport_single_four :
    IsKohnenPlusSupport (fun D : ℕ ↦ if D = 4 then 1 else 0) := by
  intro D hD
  have hne : D ≠ 4 := by omega
  simp [hne]

/-- The $\mathbb{C}$-submodule of Kohnen plus-supported sequences $a : \mathbb{N} \to \mathbb{C}$
(`\label{def:kohnen-plus-support}`). -/
def kohnenPlusSupportSubmodule : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | IsKohnenPlusSupport a}
  zero_mem' := isKohnenPlusSupport_zero
  add_mem' := IsKohnenPlusSupport.add
  smul_mem' α _ ha := ha.smul α

@[simp]
theorem mem_kohnenPlusSupportSubmodule {a : ℕ → ℂ} :
    a ∈ kohnenPlusSupportSubmodule ↔ IsKohnenPlusSupport a :=
  Iff.rfl

/-- Automatic $r$-evenness at index $m = 1$: every index-$1$ discriminant-periodic array satisfies
$c(n, -r) = c(n, r)$ (`\label{thm:kohnen-scalar-equiv}`). -/
theorem IsDiscPeriodicCoeff.even_of_index_one {c : ℕ → ℤ → ℂ}
    (hc : IsDiscPeriodicCoeff 1 c) (n : ℕ) (r : ℤ) :
    c n (-r) = c n r :=
  hc.2 n n r (-r) (by ring) ⟨-r, by ring⟩

/-- Kohnen scalar contraction $\mathcal{K}(c)(D)$ at index $m = 1$ (Eichler–Zagier Chapter II,
Section 5): sends $D \equiv 0 \pmod{4}$ to $c(D / 4, 0)$, $D \equiv 3 \pmod{4}$ to
$c((D + 1) / 4, 1)$, and $D \equiv 1, 2 \pmod{4}$ to $0$ (`\label{def:kohnen-plus-support}`). -/
def kohnenScalarMap (c : ℕ → ℤ → ℂ) (D : ℕ) : ℂ :=
  if D % 4 = 0 then c (D / 4) 0
  else if D % 4 = 3 then c ((D + 1) / 4) 1
  else 0

theorem kohnenScalarMap_of_mod_zero (c : ℕ → ℤ → ℂ) {D : ℕ} (h0 : D % 4 = 0) :
    kohnenScalarMap c D = c (D / 4) 0 := by
  simp [kohnenScalarMap, h0]

theorem kohnenScalarMap_of_mod_three (c : ℕ → ℤ → ℂ) {D : ℕ} (h3 : D % 4 = 3) :
    kohnenScalarMap c D = c ((D + 1) / 4) 1 := by
  simp [kohnenScalarMap, h3]

theorem kohnenScalarMap_of_ne (c : ℕ → ℤ → ℂ) {D : ℕ} (h0 : D % 4 ≠ 0) (h3 : D % 4 ≠ 3) :
    kohnenScalarMap c D = 0 := by
  simp [kohnenScalarMap, h0, h3]

@[simp]
theorem kohnenScalarMap_zero : kohnenScalarMap 0 = 0 :=
  funext fun _ ↦ by simp [kohnenScalarMap]

@[simp]
theorem kohnenScalarMap_add (c₁ c₂ : ℕ → ℤ → ℂ) :
    kohnenScalarMap (c₁ + c₂) = kohnenScalarMap c₁ + kohnenScalarMap c₂ := by
  ext D
  by_cases h0 : D % 4 = 0
  · simp [kohnenScalarMap_of_mod_zero _ h0]
  · by_cases h3 : D % 4 = 3
    · simp [kohnenScalarMap_of_mod_three _ h3]
    · simp [kohnenScalarMap_of_ne _ h0 h3]

@[simp]
theorem kohnenScalarMap_smul (α : ℂ) (c : ℕ → ℤ → ℂ) :
    kohnenScalarMap (α • c) = α • kohnenScalarMap c := by
  ext D
  by_cases h0 : D % 4 = 0
  · simp [kohnenScalarMap_of_mod_zero _ h0]
  · by_cases h3 : D % 4 = 3
    · simp [kohnenScalarMap_of_mod_three _ h3]
    · simp [kohnenScalarMap_of_ne _ h0 h3]

/-- Every scalar contraction `kohnenScalarMap c` has Kohnen plus-space support
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isKohnenPlusSupport_kohnenScalarMap (c : ℕ → ℤ → ℂ) :
    IsKohnenPlusSupport (kohnenScalarMap c) :=
  fun _ hD ↦ kohnenScalarMap_of_ne c (by omega) (by omega)

/-- At index $m = 1$, `kohnenScalarMap c D` equals the sum of the two disjointly supported
extracted residue components `discCoeffExtract 1 c 0 D + discCoeffExtract 1 c 1 D`
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem kohnenScalarMap_eq_discCoeffExtract_add (c : ℕ → ℤ → ℂ) (D : ℕ) :
    kohnenScalarMap c D = discCoeffExtract 1 c 0 D + discCoeffExtract 1 c 1 D := by
  have hval0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
  have hval1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  have hdvd0 : (4 * ((1 : ℕ) : ℤ)) ∣ ((D : ℤ) + ((0 : ZMod 2).val : ℤ) ^ 2) ↔ D % 4 = 0 := by
    rw [hval0]
    omega
  have hdvd1 : (4 * ((1 : ℕ) : ℤ)) ∣ ((D : ℤ) + ((1 : ZMod 2).val : ℤ) ^ 2) ↔ D % 4 = 3 := by
    rw [hval1]
    omega
  by_cases h0 : D % 4 = 0
  · have hn3 : D % 4 ≠ 3 := by omega
    rw [kohnenScalarMap_of_mod_zero c h0, discCoeffExtract_of_dvd c (hdvd0.mpr h0),
      discCoeffExtract_of_not_dvd c (fun h ↦ hn3 (hdvd1.mp h)), add_zero, hval0]
    exact congr_arg (fun k ↦ c k 0) (by omega)
  · by_cases h3 : D % 4 = 3
    · rw [kohnenScalarMap_of_mod_three c h3,
        discCoeffExtract_of_not_dvd c (fun h ↦ h0 (hdvd0.mp h)),
        discCoeffExtract_of_dvd c (hdvd1.mpr h3), zero_add, hval1]
      exact congr_arg (fun k ↦ c k 1) (by omega)
    · rw [kohnenScalarMap_of_ne c h0 h3,
        discCoeffExtract_of_not_dvd c (fun h ↦ h0 (hdvd0.mp h)),
        discCoeffExtract_of_not_dvd c (fun h ↦ h3 (hdvd1.mp h)), add_zero]

/-- Inverse Kohnen lift $\mathcal{K}^{-1}(a)(n, r) := a(4n - r^2)$ for $r^2 \le 4n$ and $0$
otherwise (`\label{def:kohnen-plus-support}`). -/
def kohnenScalarInv (a : ℕ → ℂ) (n : ℕ) (r : ℤ) : ℂ :=
  if r ^ 2 ≤ 4 * (n : ℤ) then a (Int.toNat (4 * (n : ℤ) - r ^ 2)) else 0

theorem kohnenScalarInv_of_le (a : ℕ → ℂ) {n : ℕ} {r : ℤ} (hr : r ^ 2 ≤ 4 * (n : ℤ)) :
    kohnenScalarInv a n r = a (Int.toNat (4 * (n : ℤ) - r ^ 2)) := by simp [kohnenScalarInv, hr]

theorem kohnenScalarInv_of_not_le (a : ℕ → ℂ) {n : ℕ} {r : ℤ} (hnr : ¬ (r ^ 2 ≤ 4 * (n : ℤ))) :
    kohnenScalarInv a n r = 0 := by simp [kohnenScalarInv, hnr]

@[simp]
theorem kohnenScalarInv_zero : kohnenScalarInv 0 = 0 :=
  funext fun _ ↦ funext fun _ ↦ by simp [kohnenScalarInv]

theorem kohnenScalarInv_eq_jacobiCoeffFromDisc (a : ℕ → ℂ) :
    kohnenScalarInv a = jacobiCoeffFromDisc 1 (fun _ D ↦ a D) :=
  funext fun _ ↦ funext fun _ ↦ by simp [kohnenScalarInv, jacobiCoeffFromDisc]

/-- Every inverse Kohnen lift `kohnenScalarInv a` is discriminant-periodic of index $1$
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isDiscPeriodicCoeff_kohnenScalarInv (a : ℕ → ℂ) :
    IsDiscPeriodicCoeff 1 (kohnenScalarInv a) := by
  rw [kohnenScalarInv_eq_jacobiCoeffFromDisc]
  exact isDiscPeriodicCoeff_jacobiCoeffFromDisc 1 (fun _ D ↦ a D)

/-- Concrete non-zero index-$1$ discriminant-periodic array supported at discriminant $D = 3$
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isDiscPeriodicCoeff_kohnen_single_three :
    IsDiscPeriodicCoeff 1 (kohnenScalarInv (fun D : ℕ ↦ if D = 3 then 1 else 0)) :=
  isDiscPeriodicCoeff_kohnenScalarInv _

/-- Concrete non-zero index-$1$ discriminant-periodic array supported at discriminant $D = 4$
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isDiscPeriodicCoeff_kohnen_single_four :
    IsDiscPeriodicCoeff 1 (kohnenScalarInv (fun D : ℕ ↦ if D = 4 then 1 else 0)) :=
  isDiscPeriodicCoeff_kohnenScalarInv _

/-- Concrete non-zero index-$1$ discriminant-extract family supported at discriminant $D = 3$
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isDiscExtractSupported_kohnen_single_three :
    IsDiscExtractSupported 1
      (discCoeffExtract 1 (kohnenScalarInv (fun D : ℕ ↦ if D = 3 then 1 else 0))) :=
  isDiscExtractSupported_discCoeffExtract 1 _

/-- Concrete non-zero index-$1$ discriminant-extract family supported at discriminant $D = 4$
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem isDiscExtractSupported_kohnen_single_four :
    IsDiscExtractSupported 1
      (discCoeffExtract 1 (kohnenScalarInv (fun D : ℕ ↦ if D = 4 then 1 else 0))) :=
  isDiscExtractSupported_discCoeffExtract 1 _

/-- Left-inverse property of `kohnenScalarMap` on `{c | IsDiscPeriodicCoeff 1 c}`
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem kohnenScalarInv_kohnenScalarMap {c : ℕ → ℤ → ℂ} (hc : IsDiscPeriodicCoeff 1 c) :
    kohnenScalarInv (kohnenScalarMap c) = c := by
  ext n r
  by_cases hr : r ^ 2 ≤ 4 * (n : ℤ)
  · rw [kohnenScalarInv_of_le _ hr]
    set D : ℕ := Int.toNat (4 * (n : ℤ) - r ^ 2)
    have hD : (D : ℤ) = 4 * (n : ℤ) - r ^ 2 := Int.toNat_of_nonneg (sub_nonneg.mpr hr)
    rcases Int.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hsq : (q + q) ^ 2 = 4 * q ^ 2 := by ring
      have hdisc : 4 * ((D / 4 : ℕ) : ℤ) * (1 : ℤ) - 0 ^ 2 = 4 * (n : ℤ) * (1 : ℤ) - (q + q) ^ 2 :=
        by omega
      rw [kohnenScalarMap_of_mod_zero c (by omega)]
      exact (hc.2 (D / 4) n 0 (q + q) hdisc ⟨q, by ring⟩).symm
    · have hsq : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      have hdisc :
          4 * (((D + 1) / 4 : ℕ) : ℤ) * (1 : ℤ) - 1 ^ 2 =
            4 * (n : ℤ) * (1 : ℤ) - (2 * q + 1) ^ 2 := by omega
      rw [kohnenScalarMap_of_mod_three c (by omega)]
      exact (hc.2 ((D + 1) / 4) n 1 (2 * q + 1) hdisc ⟨q, by ring⟩).symm
  · have hlt : 4 * (n : ℤ) * (1 : ℤ) < r ^ 2 := by omega
    rw [kohnenScalarInv_of_not_le _ hr, hc.1 n r hlt]

/-- Right-inverse property of `kohnenScalarMap` on `{a | IsKohnenPlusSupport a}`
(`\label{thm:kohnen-scalar-equiv}`). -/
theorem kohnenScalarMap_kohnenScalarInv {a : ℕ → ℂ} (ha : IsKohnenPlusSupport a) :
    kohnenScalarMap (kohnenScalarInv a) = a := by
  ext D
  by_cases h0 : D % 4 = 0
  · rw [kohnenScalarMap_of_mod_zero _ h0, kohnenScalarInv_of_le a (by omega)]
    exact congr_arg a (by omega)
  · by_cases h3 : D % 4 = 3
    · rw [kohnenScalarMap_of_mod_three _ h3, kohnenScalarInv_of_le a (by omega)]
      exact congr_arg a (by omega)
    · rw [kohnenScalarMap_of_ne _ h0 h3, ha D (by omega)]

/-- The $\mathbb{C}$-linear bijection (`LinearEquiv`) between index-$1$ discriminant-periodic
Jacobi coefficient arrays and Kohnen plus-supported scalar sequences (Eichler–Zagier Chapter II,
Section 5, `\label{thm:kohnen-scalar-equiv}`). -/
def kohnenScalarLinearEquiv :
    discPeriodicCoeffSubmodule 1 ≃ₗ[ℂ] kohnenPlusSupportSubmodule where
  toFun c := ⟨kohnenScalarMap c.1, isKohnenPlusSupport_kohnenScalarMap c.1⟩
  invFun a := ⟨kohnenScalarInv a.1, isDiscPeriodicCoeff_kohnenScalarInv a.1⟩
  map_add' _ _ := Subtype.ext (kohnenScalarMap_add _ _)
  map_smul' α _ := Subtype.ext (kohnenScalarMap_smul α _)
  left_inv c := Subtype.ext (kohnenScalarInv_kohnenScalarMap c.2)
  right_inv a := Subtype.ext (kohnenScalarMap_kohnenScalarInv a.2)

@[simp]
theorem kohnenScalarLinearEquiv_apply (c : discPeriodicCoeffSubmodule 1) :
    (kohnenScalarLinearEquiv c : ℕ → ℂ) = kohnenScalarMap c.1 :=
  rfl

@[simp]
theorem kohnenScalarLinearEquiv_symm_apply (a : kohnenPlusSupportSubmodule) :
    (kohnenScalarLinearEquiv.symm a : ℕ → ℤ → ℂ) = kohnenScalarInv a.1 :=
  rfl

theorem kohnenScalarLinearEquiv_bijective :
    Bijective kohnenScalarLinearEquiv :=
  kohnenScalarLinearEquiv.bijective

/-! ### 5. Higher-Index Multi-Residue Discriminant Collisions -/

/-- Sharpness of index $m = 1$ for `IsDiscPeriodicCoeff`: at index $m = 2$, discriminant $D = 7$
occurs simultaneously for the distinct residue classes $\mu_1 = 1$ ($n = 1, r = 1$) and $\mu_2 = 3$
($n = 2, r = 3$) in $\mathbb{Z}/4\mathbb{Z}$, yielding an index-$2$ discriminant-periodic array $c$
with $C_1(7) = 1$ and $C_3(7) = 0$ (`\label{prop:higher-index-disc-overlap}`). -/
theorem discCoeffExtract_index_two_multi_residue :
    (1 : ZMod (2 * 2)) ≠ (3 : ZMod (2 * 2)) ∧
      ((4 * (2 : ℤ)) ∣ ((7 : ℤ) + ((1 : ZMod (2 * 2)).val : ℤ) ^ 2)) ∧
      ((4 * (2 : ℤ)) ∣ ((7 : ℤ) + ((3 : ZMod (2 * 2)).val : ℤ) ^ 2)) ∧
      ∃ c : ℕ → ℤ → ℂ,
        IsDiscPeriodicCoeff 2 c ∧
          discCoeffExtract 2 c (1 : ZMod (2 * 2)) 7 = 1 ∧
          discCoeffExtract 2 c (3 : ZMod (2 * 2)) 7 = 0 := by
  have hne : (1 : ZMod (2 * 2)) ≠ (3 : ZMod (2 * 2)) := by decide
  have hd1 : (4 * (2 : ℤ)) ∣ ((7 : ℤ) + ((1 : ZMod (2 * 2)).val : ℤ) ^ 2) := ⟨1, rfl⟩
  have hd3 : (4 * (2 : ℤ)) ∣ ((7 : ℤ) + ((3 : ZMod (2 * 2)).val : ℤ) ^ 2) := ⟨2, rfl⟩
  let C : ZMod (2 * 2) → ℕ → ℂ := fun μ D ↦ if μ = 1 ∧ D = 7 then 1 else 0
  have hC : IsDiscExtractSupported 2 C := by
    intro μ D hnd
    simp only [C, ite_eq_right_iff, and_imp]
    rintro rfl rfl
    exact absurd hd1 hnd
  refine ⟨hne, hd1, hd3, jacobiCoeffFromDisc 2 C, isDiscPeriodicCoeff_jacobiCoeffFromDisc 2 C,
    ?_, ?_⟩
  · rw [discCoeffExtract_jacobiCoeffFromDisc (by decide : 0 < 2) hC]
    simp [C]
  · rw [discCoeffExtract_jacobiCoeffFromDisc (by decide : 0 < 2) hC]
    simp [C, hne.symm]

/-- Even-parity multi-residue collision at square index $m = 4$: discriminant $D = 16$ occurs
simultaneously for the distinct negation-invariant residues $\mu_1 = 0$ ($n = 1, r = 0$) and
$\mu_2 = 4$ ($n = 2, r = 4$) in $\mathbb{Z}/8\mathbb{Z}$, yielding an $r$-even index-$4$
discriminant-periodic array $c$ with $C_0(16) = 1$ and $C_4(16) = 0$
(`\label{prop:higher-index-disc-overlap}`). -/
theorem discCoeffExtract_index_four_even_multi_residue :
    (0 : ZMod (2 * 4)) ≠ (4 : ZMod (2 * 4)) ∧
      ((4 * (4 : ℤ)) ∣ ((16 : ℤ) + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2)) ∧
      ((4 * (4 : ℤ)) ∣ ((16 : ℤ) + ((4 : ZMod (2 * 4)).val : ℤ) ^ 2)) ∧
      ∃ c : ℕ → ℤ → ℂ,
        IsDiscPeriodicCoeff 4 c ∧
          (∀ (n : ℕ) (r : ℤ), c n (-r) = c n r) ∧
          discCoeffExtract 4 c (0 : ZMod (2 * 4)) 16 = 1 ∧
          discCoeffExtract 4 c (4 : ZMod (2 * 4)) 16 = 0 := by
  have hne : (0 : ZMod (2 * 4)) ≠ (4 : ZMod (2 * 4)) := by decide
  have hd0 : (4 * (4 : ℤ)) ∣ ((16 : ℤ) + ((0 : ZMod (2 * 4)).val : ℤ) ^ 2) := ⟨1, rfl⟩
  have hd4 : (4 * (4 : ℤ)) ∣ ((16 : ℤ) + ((4 : ZMod (2 * 4)).val : ℤ) ^ 2) := ⟨2, rfl⟩
  let C : ZMod (2 * 4) → ℕ → ℂ := fun μ D ↦ if μ = 0 ∧ D = 16 then 1 else 0
  have hC : IsDiscExtractSupported 4 C := by
    intro μ D hnd
    simp only [C, ite_eq_right_iff, and_imp]
    rintro rfl rfl
    exact absurd hd0 hnd
  have heven :
      ∀ (n : ℕ) (r : ℤ), jacobiCoeffFromDisc 4 C n (-r) = jacobiCoeffFromDisc 4 C n r := by
    intro n r
    have hzero_iff : ((-r : ℤ) : ZMod (2 * 4)) = 0 ↔ (r : ZMod (2 * 4)) = 0 := by
      rw [Int.cast_neg, neg_eq_zero]
    simp only [jacobiCoeffFromDisc, neg_sq, C, hzero_iff]
  refine ⟨hne, hd0, hd4, jacobiCoeffFromDisc 4 C, isDiscPeriodicCoeff_jacobiCoeffFromDisc 4 C,
    heven, ?_, ?_⟩
  · rw [discCoeffExtract_jacobiCoeffFromDisc (by decide : 0 < 4) hC]
    simp [C]
  · rw [discCoeffExtract_jacobiCoeffFromDisc (by decide : 0 < 4) hC]
    simp [C, hne.symm]

end JacobiForm
