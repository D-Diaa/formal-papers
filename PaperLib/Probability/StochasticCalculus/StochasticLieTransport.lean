module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Stochastic Advection by Lie Transport (SALT) and Lagrangian-Averaged SALT (LA-SALT)

This module develops the foundational algebraic and probabilistic operators underlying
Stochastic Advection by Lie Transport (SALT) and Lagrangian-Averaged SALT (LA-SALT):

1. **SALT Noise Families (`SaltNoiseFamily`)**: bundles a deterministic drift vector field
   `drift : V` with `m : ℕ` spatial noise vector fields `noise : Fin m → V`, together with
   scaling, deterministic-limit, and additive operations.
2. **Stratonovich-to-Itô Double Lie Derivative Operator (`stratToItoLieCorrection`)**:
   given a linear Lie-derivative representation `L : V →ₗ[ℝ] A →ₗ[ℝ] A` and noise vector fields
   `ξ : Fin m → V`, defines the second-order Stratonovich-to-Itô diffusion operator
   $$\frac{1}{2} \sum_{k=1}^{m} \mathcal{L}_{\xi_k}\bigl(\mathcal{L}_{\xi_k}\alpha\bigr),$$
   establishes linearity in the advected field, vanishing in the deterministic limit, quadratic
   scaling with noise amplitude, polarization under noise addition, and the second-order
   Itô–Stratonovich Leibniz product rule when each $\mathcal{L}_v$ is a derivation on a
   commutative $\mathbb{R}$-algebra.
3. **LA-SALT Reynolds Mean–Fluctuation Decomposition (`meanField`, `fluctuationField`)**:
   on a probability space $(\Omega, P)$ with values in a Banach space $E$, defines the expectation
   $\overline{Y} = \mathbb{E}_P[Y]$ and centered fluctuation $Y'(\omega) = Y(\omega) -
   \overline{Y}$,
   and establishes Reynolds decomposition, projection idempotence, linearity, and the
   $L^2(P)$ orthogonality / variance identity for scalar observables.
4. **Closed LA-SALT Mean Transport Commutation**: shows that continuous linear transport and
   Stratonovich-to-Itô double Lie derivative operators commute with `meanField` and
   `fluctuationField`, closing the linear mean transport dynamics.
5. **Non-Degenerate Witnesses**: explicit finite-space, differential-operator, and polynomial
   algebra witnesses verifying non-triviality under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.StochasticLieTransport.SaltNoiseFamily`
* `ProbabilityTheory.StochasticLieTransport.stratToItoLieCorrection`
* `ProbabilityTheory.StochasticLieTransport.lieDeriv_sq_mul_of_leibniz`
* `ProbabilityTheory.StochasticLieTransport.stratToItoLieCorrection_mul_of_leibniz`
* `ProbabilityTheory.StochasticLieTransport.meanField`
* `ProbabilityTheory.StochasticLieTransport.fluctuationField`
* `ProbabilityTheory.StochasticLieTransport.reynolds_decomp`
* `ProbabilityTheory.StochasticLieTransport.integral_sq_eq_meanField_sq_add_fluctuation_sq`
* `ProbabilityTheory.StochasticLieTransport.continuousLinearMap_meanField_comm`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory.StochasticLieTransport

/-! ### 1. SALT Noise Families -/

/-- A Stochastic Advection by Lie Transport (SALT) vector-field family on a state space `V`
with `m` stochastic noise modes, bundling a drift vector field `drift` and spatial correlation
vector fields `noise : Fin m → V`. -/
@[ext]
structure SaltNoiseFamily (V : Type*) (m : ℕ) where
  /-- Deterministic drift vector field. -/
  drift : V
  /-- Family of `m` spatial correlation vector fields driving the Stratonovich noise. -/
  noise : Fin m → V

section SaltNoiseFamily

variable {V : Type*} {m : ℕ}

@[simp]
theorem SaltNoiseFamily.mk_drift (u : V) (ξ : Fin m → V) :
    (SaltNoiseFamily.mk u ξ).drift = u := rfl

@[simp]
theorem SaltNoiseFamily.mk_noise (u : V) (ξ : Fin m → V) (k : Fin m) :
    (SaltNoiseFamily.mk u ξ).noise k = ξ k := rfl

/-- A deterministic SALT noise family with drift `u` and identically zero spatial noise modes. -/
def SaltNoiseFamily.deterministic [Zero V] (u : V) (m : ℕ) : SaltNoiseFamily V m where
  drift := u
  noise := fun _ ↦ 0

/-- Definitional characterization of `SaltNoiseFamily.deterministic`. -/
theorem SaltNoiseFamily.deterministic_def [Zero V] (u : V) (m : ℕ) :
    SaltNoiseFamily.deterministic u m = ⟨u, fun _ ↦ 0⟩ := by
  unfold SaltNoiseFamily.deterministic
  rfl

@[simp]
theorem SaltNoiseFamily.deterministic_drift [Zero V] (u : V) (m : ℕ) :
    (SaltNoiseFamily.deterministic u m).drift = u := by
  unfold SaltNoiseFamily.deterministic
  rfl

@[simp]
theorem SaltNoiseFamily.deterministic_noise [Zero V] (u : V) (m : ℕ) (k : Fin m) :
    (SaltNoiseFamily.deterministic u m).noise k = 0 := by
  unfold SaltNoiseFamily.deterministic
  rfl

/-- Rescaling all spatial noise vector fields of a SALT family by a real amplitude `c` while
leaving the drift field unchanged. -/
def SaltNoiseFamily.scaleNoise [SMul ℝ V] (c : ℝ) (Φ : SaltNoiseFamily V m) :
    SaltNoiseFamily V m where
  drift := Φ.drift
  noise := fun k ↦ c • Φ.noise k

/-- Definitional characterization of `SaltNoiseFamily.scaleNoise`. -/
theorem SaltNoiseFamily.scaleNoise_def [SMul ℝ V] (c : ℝ) (Φ : SaltNoiseFamily V m) :
    Φ.scaleNoise c = ⟨Φ.drift, fun k ↦ c • Φ.noise k⟩ := by
  unfold SaltNoiseFamily.scaleNoise
  rfl

@[simp]
theorem SaltNoiseFamily.scaleNoise_drift [SMul ℝ V] (c : ℝ) (Φ : SaltNoiseFamily V m) :
    (Φ.scaleNoise c).drift = Φ.drift := by
  unfold SaltNoiseFamily.scaleNoise
  rfl

@[simp]
theorem SaltNoiseFamily.scaleNoise_noise [SMul ℝ V] (c : ℝ) (Φ : SaltNoiseFamily V m) (k : Fin m) :
    (Φ.scaleNoise c).noise k = c • Φ.noise k := by
  unfold SaltNoiseFamily.scaleNoise
  rfl

/-- Pointwise sum of two SALT noise families with the same mode count. -/
def SaltNoiseFamily.add [Add V] (Φ Ψ : SaltNoiseFamily V m) : SaltNoiseFamily V m where
  drift := Φ.drift + Ψ.drift
  noise := fun k ↦ Φ.noise k + Ψ.noise k

/-- Definitional characterization of `SaltNoiseFamily.add`. -/
theorem SaltNoiseFamily.add_def [Add V] (Φ Ψ : SaltNoiseFamily V m) :
    Φ.add Ψ = ⟨Φ.drift + Ψ.drift, fun k ↦ Φ.noise k + Ψ.noise k⟩ := by
  unfold SaltNoiseFamily.add
  rfl

@[simp]
theorem SaltNoiseFamily.add_drift [Add V] (Φ Ψ : SaltNoiseFamily V m) :
    (Φ.add Ψ).drift = Φ.drift + Ψ.drift := by
  unfold SaltNoiseFamily.add
  rfl

@[simp]
theorem SaltNoiseFamily.add_noise [Add V] (Φ Ψ : SaltNoiseFamily V m) (k : Fin m) :
    (Φ.add Ψ).noise k = Φ.noise k + Ψ.noise k := by
  unfold SaltNoiseFamily.add
  rfl

end SaltNoiseFamily

/-! ### 2. Stratonovich-to-Itô Double Lie Derivative Operator -/

section StratToIto

variable {V A : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommGroup A] [Module ℝ A] {m : ℕ}

/-- The Stratonovich-to-Itô second-order Lie derivative correction operator
$$\frac{1}{2}\sum_{k=1}^m \mathcal{L}_{\xi_k}\bigl(\mathcal{L}_{\xi_k}\alpha\bigr)$$
associated with a linear Lie-derivative representation `L : V →ₗ[ℝ] A →ₗ[ℝ] A` and
`m` noise vector fields `ξ : Fin m → V`. -/
def stratToItoLieCorrection (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α : A) : A :=
  ((1 / 2 : ℝ)) • ∑ k : Fin m, L (ξ k) (L (ξ k) α)

@[simp]
theorem stratToItoLieCorrection_def (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α : A) :
    stratToItoLieCorrection L ξ α = ((1 / 2 : ℝ)) • ∑ k : Fin m, L (ξ k) (L (ξ k) α) := by
  unfold stratToItoLieCorrection
  rfl

/-- Unapplied function equality for `stratToItoLieCorrection`. -/
theorem stratToItoLieCorrection_eq (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) :
    stratToItoLieCorrection L ξ = fun α ↦ ((1 / 2 : ℝ)) • ∑ k : Fin m, L (ξ k) (L (ξ k) α) := by
  unfold stratToItoLieCorrection
  rfl

theorem stratToItoLieCorrection_zero_field (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) :
    stratToItoLieCorrection L ξ 0 = 0 := by
  simp

theorem stratToItoLieCorrection_add (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α β : A) :
    stratToItoLieCorrection L ξ (α + β) =
      stratToItoLieCorrection L ξ α + stratToItoLieCorrection L ξ β := by
  simp only [stratToItoLieCorrection_def, map_add, Finset.sum_add_distrib, smul_add]

theorem stratToItoLieCorrection_smul (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (c : ℝ) (α : A) :
    stratToItoLieCorrection L ξ (c • α) = c • stratToItoLieCorrection L ξ α := by
  simp only [stratToItoLieCorrection_def, map_smul, ← Finset.smul_sum, smul_comm (1 / 2 : ℝ) c]

theorem stratToItoLieCorrection_neg (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α : A) :
    stratToItoLieCorrection L ξ (-α) = -stratToItoLieCorrection L ξ α := by
  simp only [stratToItoLieCorrection_def, map_neg, Finset.sum_neg_distrib, smul_neg]

theorem stratToItoLieCorrection_sub (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α β : A) :
    stratToItoLieCorrection L ξ (α - β) =
      stratToItoLieCorrection L ξ α - stratToItoLieCorrection L ξ β := by
  rw [sub_eq_add_neg, stratToItoLieCorrection_add, stratToItoLieCorrection_neg, ← sub_eq_add_neg]

/-- Packaging `stratToItoLieCorrection L ξ` as an `ℝ`-linear endomorphism of `A`. -/
def stratToItoLieLinearMap (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) : A →ₗ[ℝ] A where
  toFun := stratToItoLieCorrection L ξ
  map_add' := stratToItoLieCorrection_add L ξ
  map_smul' := stratToItoLieCorrection_smul L ξ

/-- Definitional characterization of `stratToItoLieLinearMap`. -/
theorem stratToItoLieLinearMap_def (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) :
    (stratToItoLieLinearMap L ξ : A → A) = stratToItoLieCorrection L ξ := by
  unfold stratToItoLieLinearMap
  rfl

@[simp]
theorem stratToItoLieLinearMap_apply (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V) (α : A) :
    stratToItoLieLinearMap L ξ α = stratToItoLieCorrection L ξ α := by
  unfold stratToItoLieLinearMap
  rfl

theorem stratToItoLieCorrection_zero_modes (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin 0 → V) (α : A) :
    stratToItoLieCorrection L ξ α = 0 := by
  simp

/-- In the deterministic limit where all spatial noise vector fields vanish, the Stratonovich-to-Itô
double Lie derivative correction vanishes identically. -/
theorem stratToItoLieCorrection_of_noise_eq_zero (L : V →ₗ[ℝ] A →ₗ[ℝ] A) {ξ : Fin m → V}
    (hξ : ∀ k, ξ k = 0) (α : A) :
    stratToItoLieCorrection L ξ α = 0 := by
  simp [hξ]

/-- Quadratic scaling of the Stratonovich-to-Itô correction with respect to noise amplitude:
rescaling every noise vector field by `c : ℝ` multiplies the correction by `c ^ 2`. -/
theorem stratToItoLieCorrection_smul_noise (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (c : ℝ) (ξ : Fin m → V)
    (α : A) :
    stratToItoLieCorrection L (fun k ↦ c • ξ k) α =
      (c ^ 2) • stratToItoLieCorrection L ξ α := by
  simp only [stratToItoLieCorrection_def, map_smul, LinearMap.smul_apply]
  have hsum :
      (∑ k : Fin m, c • (c • L (ξ k) (L (ξ k) α))) =
        (c ^ 2) • ∑ k : Fin m, L (ξ k) (L (ξ k) α) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_smul, sq]
  rw [hsum, smul_comm]

theorem stratToItoLieCorrection_neg_noise {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → W) (α : A) :
    stratToItoLieCorrection L (fun k ↦ -ξ k) α = stratToItoLieCorrection L ξ α := by
  have hneg : (fun k ↦ -ξ k) = (fun k ↦ (-1 : ℝ) • ξ k) := by
    ext k
    simp
  rw [hneg, stratToItoLieCorrection_smul_noise]
  norm_num

/-- Polarization expansion of `stratToItoLieCorrection` under superposition of two noise families
`ξ` and `η`. -/
theorem stratToItoLieCorrection_add_noise (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ η : Fin m → V) (α : A) :
    stratToItoLieCorrection L (fun k ↦ ξ k + η k) α =
      stratToItoLieCorrection L ξ α + stratToItoLieCorrection L η α +
        ((1 / 2 : ℝ)) • ∑ k : Fin m, (L (ξ k) (L (η k) α) + L (η k) (L (ξ k) α)) := by
  simp only [stratToItoLieCorrection_def, map_add, LinearMap.add_apply]
  have hsum :
      (∑ k : Fin m,
          (L (ξ k) (L (ξ k) α) + L (η k) (L (ξ k) α) +
            (L (ξ k) (L (η k) α) + L (η k) (L (η k) α)))) =
        (∑ k : Fin m, L (ξ k) (L (ξ k) α)) + (∑ k : Fin m, L (η k) (L (η k) α)) +
          ∑ k : Fin m, (L (ξ k) (L (η k) α) + L (η k) (L (ξ k) α)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    abel
  rw [hsum, smul_add, smul_add]

/-- The full Itô-form transport operator `L Φ.drift α + stratToItoLieCorrection L Φ.noise α`
induced by a SALT noise family `Φ`. -/
def SaltNoiseFamily.itoTransport (Φ : SaltNoiseFamily V m) (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (α : A) : A :=
  L Φ.drift α + stratToItoLieCorrection L Φ.noise α

@[simp]
theorem SaltNoiseFamily.itoTransport_def (Φ : SaltNoiseFamily V m) (L : V →ₗ[ℝ] A →ₗ[ℝ] A)
    (α : A) :
    Φ.itoTransport L α = L Φ.drift α + stratToItoLieCorrection L Φ.noise α := by
  unfold SaltNoiseFamily.itoTransport
  rfl

theorem SaltNoiseFamily.itoTransport_deterministic (u : V) (m : ℕ)
    (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (α : A) :
    (SaltNoiseFamily.deterministic u m).itoTransport L α = L u α := by
  simp [SaltNoiseFamily.itoTransport_def]

theorem SaltNoiseFamily.itoTransport_add_field (Φ : SaltNoiseFamily V m)
    (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (α β : A) :
    Φ.itoTransport L (α + β) = Φ.itoTransport L α + Φ.itoTransport L β := by
  simp only [SaltNoiseFamily.itoTransport_def, map_add, stratToItoLieCorrection_add]
  abel

theorem SaltNoiseFamily.itoTransport_smul_field (Φ : SaltNoiseFamily V m)
    (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (c : ℝ) (α : A) :
    Φ.itoTransport L (c • α) = c • Φ.itoTransport L α := by
  simp only [SaltNoiseFamily.itoTransport_def, map_smul, stratToItoLieCorrection_smul, smul_add]

end StratToIto

section Leibniz

variable {V A : Type*} [AddCommMonoid V] [Module ℝ V] [CommRing A] [Algebra ℝ A] {m : ℕ}

/-- Second-order Leibniz rule for a linear derivation `L v : A →ₗ[ℝ] A` on a commutative
`ℝ`-algebra `A`:
$$\mathcal{L}_v^2(fg) = (\mathcal{L}_v^2 f)\,g + 2(\mathcal{L}_v f)(\mathcal{L}_v g)
  + f\,(\mathcal{L}_v^2 g).$$ -/
theorem lieDeriv_sq_mul_of_leibniz (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (v : V)
    (hL : ∀ f g, L v (f * g) = L v f * g + f * L v g) (f g : A) :
    L v (L v (f * g)) =
      L v (L v f) * g + (2 : ℝ) • (L v f * L v g) + f * L v (L v g) := by
  rw [hL f g, map_add, hL (L v f) g, hL f (L v g), two_smul]
  have hcomm : L v f * L v g = L v g * L v f := mul_comm _ _
  rw [hcomm]
  abel

/-- Second-order Itô–Stratonovich Leibniz formula for `stratToItoLieCorrection` when every spatial
noise Lie derivative `L (ξ k)` satisfies the product rule on a commutative `ℝ`-algebra `A`. -/
theorem stratToItoLieCorrection_mul_of_leibniz (L : V →ₗ[ℝ] A →ₗ[ℝ] A) (ξ : Fin m → V)
    (hL : ∀ k f g, L (ξ k) (f * g) = L (ξ k) f * g + f * L (ξ k) g) (f g : A) :
    stratToItoLieCorrection L ξ (f * g) =
      stratToItoLieCorrection L ξ f * g + (∑ k : Fin m, L (ξ k) f * L (ξ k) g) +
        f * stratToItoLieCorrection L ξ g := by
  simp only [stratToItoLieCorrection_def]
  have hsum :
      (∑ k : Fin m, L (ξ k) (L (ξ k) (f * g))) =
        (∑ k : Fin m, L (ξ k) (L (ξ k) f)) * g +
          (2 : ℝ) • (∑ k : Fin m, L (ξ k) f * L (ξ k) g) +
          f * ∑ k : Fin m, L (ξ k) (L (ξ k) g) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact lieDeriv_sq_mul_of_leibniz L (ξ k) (hL k) f g
  rw [hsum, smul_add, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul]
  norm_num

/-- Product rule for the full Itô transport operator `SaltNoiseFamily.itoTransport` when the drift
and all spatial noise Lie derivatives are derivations on `A`. -/
theorem SaltNoiseFamily.itoTransport_mul_of_leibniz (Φ : SaltNoiseFamily V m)
    (L : V →ₗ[ℝ] A →ₗ[ℝ] A)
    (hDrift : ∀ f g, L Φ.drift (f * g) = L Φ.drift f * g + f * L Φ.drift g)
    (hNoise : ∀ k f g, L (Φ.noise k) (f * g) = L (Φ.noise k) f * g + f * L (Φ.noise k) g)
    (f g : A) :
    Φ.itoTransport L (f * g) =
      Φ.itoTransport L f * g + (∑ k : Fin m, L (Φ.noise k) f * L (Φ.noise k) g) +
        f * Φ.itoTransport L g := by
  simp only [SaltNoiseFamily.itoTransport_def]
  rw [hDrift f g, stratToItoLieCorrection_mul_of_leibniz L Φ.noise hNoise f g, add_mul, mul_add]
  abel

end Leibniz

/-! ### 3. Lagrangian-Averaged SALT (LA-SALT) Mean & Fluctuation Decomposition -/

section MeanFluctuation

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lagrangian-averaged expectation field $\overline{Y} = \mathbb{E}_P[Y] = \int_\Omega Y\,dP$
of a Banach-space-valued random field `Y : Ω → E` under a measure `P`. -/
def meanField (P : Measure Ω) (Y : Ω → E) : E :=
  ∫ ω, Y ω ∂P

/-- The centered fluctuation field $Y'(\omega) = Y(\omega) - \overline{Y}$ of a Banach-space-valued
random field `Y : Ω → E` relative to `meanField P Y`. -/
def fluctuationField (P : Measure Ω) (Y : Ω → E) (ω : Ω) : E :=
  Y ω - meanField P Y

@[simp]
theorem meanField_def (P : Measure Ω) (Y : Ω → E) :
    meanField P Y = ∫ ω, Y ω ∂P := by
  unfold meanField
  rfl

/-- Unapplied function equality for `fluctuationField`. -/
theorem fluctuationField_def (P : Measure Ω) (Y : Ω → E) :
    fluctuationField P Y = fun ω ↦ Y ω - meanField P Y := by
  unfold fluctuationField
  rfl

@[simp]
theorem fluctuationField_apply (P : Measure Ω) (Y : Ω → E) (ω : Ω) :
    fluctuationField P Y ω = Y ω - meanField P Y := by
  unfold fluctuationField
  rfl

/-- Pointwise Reynolds decomposition splitting `Y ω` into its deterministic expectation
`meanField P Y` and centered fluctuation `fluctuationField P Y ω`. -/
theorem reynolds_decomp (P : Measure Ω) (Y : Ω → E) (ω : Ω) :
    Y ω = meanField P Y + fluctuationField P Y ω := by
  simp [fluctuationField_apply]

theorem meanField_const (P : Measure Ω) [IsProbabilityMeasure P] [CompleteSpace E] (c : E) :
    meanField P (fun _ ↦ c) = c := by
  rw [meanField_def, integral_const, probReal_univ, one_smul]

theorem fluctuationField_const (P : Measure Ω) [IsProbabilityMeasure P] [CompleteSpace E] (c : E)
    (ω : Ω) :
    fluctuationField P (fun _ ↦ c) ω = 0 := by
  rw [fluctuationField_apply, meanField_const, sub_self]

theorem integrable_fluctuationField {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → E}
    (hY : Integrable Y P) :
    Integrable (fluctuationField P Y) P :=
  hY.sub (integrable_const (meanField P Y))

theorem meanField_fluctuationField (P : Measure Ω) [IsProbabilityMeasure P] [CompleteSpace E]
    {Y : Ω → E} (hY : Integrable Y P) :
    meanField P (fluctuationField P Y) = 0 := by
  rw [meanField_def, fluctuationField_def,
    integral_sub hY (integrable_const (meanField P Y)), integral_const,
    probReal_univ, one_smul, meanField_def, sub_self]

theorem meanField_meanField (P : Measure Ω) [IsProbabilityMeasure P] [CompleteSpace E]
    (Y : Ω → E) :
    meanField P (fun _ ↦ meanField P Y) = meanField P Y :=
  meanField_const P (meanField P Y)

@[simp]
theorem fluctuationField_fluctuationField (P : Measure Ω) [IsProbabilityMeasure P]
    [CompleteSpace E] {Y : Ω → E} (hY : Integrable Y P) :
    fluctuationField P (fluctuationField P Y) = fluctuationField P Y := by
  ext ω
  rw [fluctuationField_apply, meanField_fluctuationField P hY, sub_zero]

theorem fluctuationField_fluctuationField_apply (P : Measure Ω) [IsProbabilityMeasure P]
    [CompleteSpace E] {Y : Ω → E} (hY : Integrable Y P) (ω : Ω) :
    fluctuationField P (fluctuationField P Y) ω = fluctuationField P Y ω := by
  rw [fluctuationField_apply, meanField_fluctuationField P hY, sub_zero]

theorem meanField_zero (P : Measure Ω) :
    meanField P (0 : Ω → E) = 0 := by
  simp [meanField_def]

theorem meanField_add {P : Measure Ω} {Y Z : Ω → E}
    (hY : Integrable Y P) (hZ : Integrable Z P) :
    meanField P (Y + Z) = meanField P Y + meanField P Z :=
  integral_add hY hZ

theorem meanField_sub {P : Measure Ω} {Y Z : Ω → E}
    (hY : Integrable Y P) (hZ : Integrable Z P) :
    meanField P (Y - Z) = meanField P Y - meanField P Z :=
  integral_sub hY hZ

theorem meanField_neg (P : Measure Ω) (Y : Ω → E) :
    meanField P (-Y) = -meanField P Y :=
  integral_neg Y

theorem meanField_smul (P : Measure Ω) (c : ℝ) (Y : Ω → E) :
    meanField P (c • Y) = c • meanField P Y :=
  integral_smul c Y

theorem fluctuationField_add {P : Measure Ω} {Y Z : Ω → E}
    (hY : Integrable Y P) (hZ : Integrable Z P) (ω : Ω) :
    fluctuationField P (Y + Z) ω = fluctuationField P Y ω + fluctuationField P Z ω := by
  simp only [fluctuationField_apply, Pi.add_apply, meanField_add hY hZ]
  abel

theorem fluctuationField_sub {P : Measure Ω} {Y Z : Ω → E}
    (hY : Integrable Y P) (hZ : Integrable Z P) (ω : Ω) :
    fluctuationField P (Y - Z) ω = fluctuationField P Y ω - fluctuationField P Z ω := by
  simp only [fluctuationField_apply, Pi.sub_apply, meanField_sub hY hZ]
  abel

theorem fluctuationField_neg (P : Measure Ω) (Y : Ω → E) (ω : Ω) :
    fluctuationField P (-Y) ω = -fluctuationField P Y ω := by
  simp only [fluctuationField_apply, Pi.neg_apply, meanField_neg]
  abel

theorem fluctuationField_smul (P : Measure Ω) (c : ℝ) (Y : Ω → E) (ω : Ω) :
    fluctuationField P (c • Y) ω = c • fluctuationField P Y ω := by
  simp only [fluctuationField_apply, Pi.smul_apply, meanField_smul, smul_sub]

end MeanFluctuation

section ScalarVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `L²`-orthogonality of the deterministic mean field `meanField P Y` and the centered
fluctuation `fluctuationField P Y` for any integrable scalar random variable `Y : Ω → ℝ`. -/
theorem integral_mean_mul_fluctuation_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∫ ω, meanField P Y * fluctuationField P Y ω ∂P = 0 := by
  rw [integral_const_mul, ← meanField_def, meanField_fluctuationField P hY, mul_zero]

/-- Second-moment / variance decomposition for a square-integrable scalar field `Y : Ω → ℝ`:
$$\mathbb{E}_P[Y^2] = (\mathbb{E}_P[Y])^2 + \mathbb{E}_P[(Y - \mathbb{E}_P[Y])^2].$$ -/
theorem integral_sq_eq_meanField_sq_add_fluctuation_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ ω, Y ω ^ 2 ∂P = meanField P Y ^ 2 + ∫ ω, fluctuationField P Y ω ^ 2 ∂P := by
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hFluct : MemLp (fluctuationField P Y) 2 P :=
    hY.sub (memLp_const (meanField P Y))
  have hFluct_sq : Integrable (fun ω ↦ fluctuationField P Y ω ^ 2) P :=
    hFluct.integrable_sq
  have hCross_int : Integrable (fun ω ↦ 2 * (meanField P Y * fluctuationField P Y ω)) P :=
    ((integrable_fluctuationField hY_int).const_mul (meanField P Y)).const_mul 2
  have hConst_int : Integrable (fun _ : Ω ↦ meanField P Y ^ 2) P :=
    integrable_const _
  have hSum_int :
      Integrable (fun ω ↦ meanField P Y ^ 2 + 2 * (meanField P Y * fluctuationField P Y ω)) P :=
    hConst_int.add hCross_int
  have hPointwise :
      (fun ω ↦ Y ω ^ 2) =
        fun ω ↦ meanField P Y ^ 2 + 2 * (meanField P Y * fluctuationField P Y ω) +
          fluctuationField P Y ω ^ 2 := by
    ext ω
    have hR : Y ω = meanField P Y + fluctuationField P Y ω := reynolds_decomp P Y ω
    calc
      Y ω ^ 2 = (meanField P Y + fluctuationField P Y ω) ^ 2 := by rw [← hR]
      _ = meanField P Y ^ 2 + 2 * (meanField P Y * fluctuationField P Y ω) +
            fluctuationField P Y ω ^ 2 := by ring
  rw [hPointwise, integral_add hSum_int hFluct_sq,
    integral_add hConst_int hCross_int, integral_const, integral_const_mul,
    integral_mean_mul_fluctuation_eq_zero hY_int]
  simp

end ScalarVariance

/-! ### 4. Closed LA-SALT Mean Transport Operator -/

section MeanCommutation

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Expectation commutes with any continuous `ℝ`-linear transport or diffusion operator
`T : E →L[ℝ] F` on integrable fields, closing the linear LA-SALT mean transport dynamics. -/
theorem continuousLinearMap_meanField_comm {P : Measure Ω} [CompleteSpace E] [CompleteSpace F]
    (T : E →L[ℝ] F) {Y : Ω → E} (hY : Integrable Y P) :
    T (meanField P Y) = meanField P (fun ω ↦ T (Y ω)) := by
  simpa only [meanField_def] using (T.integral_comp_comm hY).symm

/-- Fluctuations commute with any continuous `ℝ`-linear operator `T : E →L[ℝ] F` on integrable
fields. -/
theorem continuousLinearMap_fluctuationField_comm {P : Measure Ω} [CompleteSpace E]
    [CompleteSpace F] (T : E →L[ℝ] F) {Y : Ω → E} (hY : Integrable Y P) (ω : Ω) :
    T (fluctuationField P Y ω) = fluctuationField P (fun ω' ↦ T (Y ω')) ω := by
  simp only [fluctuationField_apply, map_sub, continuousLinearMap_meanField_comm T hY]

/-- View a continuous linear Lie-derivative representation `L : V →ₗ[ℝ] E →L[ℝ] E` as an
ordinary `ℝ`-linear representation `V →ₗ[ℝ] E →ₗ[ℝ] E`. -/
def toLinearLieAction {V : Type*} [AddCommMonoid V] [Module ℝ V] (L : V →ₗ[ℝ] E →L[ℝ] E) :
    V →ₗ[ℝ] E →ₗ[ℝ] E where
  toFun v := (L v).toLinearMap
  map_add' u v := by
    ext α
    simp
  map_smul' c v := by
    ext α
    simp

/-- Definitional characterization of `toLinearLieAction`. -/
theorem toLinearLieAction_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (L : V →ₗ[ℝ] E →L[ℝ] E)
    (v : V) :
    toLinearLieAction L v = (L v).toLinearMap := by
  unfold toLinearLieAction
  rfl

@[simp]
theorem toLinearLieAction_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (L : V →ₗ[ℝ] E →L[ℝ] E) (v : V) (α : E) :
    toLinearLieAction L v α = L v α := by
  unfold toLinearLieAction
  rfl

/-- When a Lie-derivative representation acts continuously on a Banach space `E`, the
Stratonovich-to-Itô double Lie derivative correction commutes with `meanField`. -/
theorem stratToItoLieCorrection_meanField_comm {V : Type*} [AddCommMonoid V] [Module ℝ V] {m : ℕ}
    (P : Measure Ω) [CompleteSpace E] (L : V →ₗ[ℝ] E →L[ℝ] E) (ξ : Fin m → V) {Y : Ω → E}
    (hY : Integrable Y P) :
    stratToItoLieCorrection (toLinearLieAction L) ξ (meanField P Y) =
      meanField P (fun ω ↦ stratToItoLieCorrection (toLinearLieAction L) ξ (Y ω)) := by
  let T : E →L[ℝ] E :=
    ((1 / 2 : ℝ)) • ∑ k : Fin m, (L (ξ k)).comp (L (ξ k))
  have hT : ∀ α : E, T α = stratToItoLieCorrection (toLinearLieAction L) ξ α := by
    intro α
    simp [T, stratToItoLieCorrection_def]
  rw [← hT (meanField P Y), continuousLinearMap_meanField_comm T hY]
  simp only [hT]

end MeanCommutation

/-! ### 5. Non-Degenerate Witnesses -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    simp [uniformBoolMeasure, ENNReal.inv_two_add_inv_two]

private def witnessBoolField : Bool → ℝ :=
  fun b ↦ _root_.cond b 3 1

private lemma integrable_witnessBoolField :
    Integrable witnessBoolField uniformBoolMeasure := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  exact Integrable.of_finite

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by simp⟩
  have h2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp⟩
  rw [uniformBoolMeasure,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Non-degenerate witness for the LA-SALT Reynolds decomposition on `Ω = Bool` with uniform
probability measure `P = (1/2) • δ_true + (1/2) • δ_false` and `Y true = 3`, `Y false = 1`:
the mean is `2`, the fluctuation at `true` is `1 ≠ 0`, the mean fluctuation is `0`, and the
fluctuation variance is `1 ≠ 0`. -/
theorem witness_reynolds_uniformBool :
    let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let Y : Bool → ℝ := fun b ↦ _root_.cond b 3 1
    meanField P Y = 2 ∧
      fluctuationField P Y true = 1 ∧
      fluctuationField P Y true ≠ 0 ∧
      meanField P (fluctuationField P Y) = 0 ∧
      (∫ ω, fluctuationField P Y ω ^ 2 ∂P) = 1 ∧
      (∫ ω, fluctuationField P Y ω ^ 2 ∂P) ≠ 0 := by
  have : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBoolMeasure
  have hmean : meanField uniformBoolMeasure witnessBoolField = 2 := by
    rw [meanField_def, integral_uniformBoolMeasure]
    simp [witnessBoolField]
    norm_num
  have hfluct_true : fluctuationField uniformBoolMeasure witnessBoolField true = 1 := by
    rw [fluctuationField_apply, hmean]
    simp [witnessBoolField]
    norm_num
  have hfluct_false : fluctuationField uniformBoolMeasure witnessBoolField false = -1 := by
    rw [fluctuationField_apply, hmean]
    simp [witnessBoolField]
    norm_num
  have hmean_fluct :
      meanField uniformBoolMeasure (fluctuationField uniformBoolMeasure witnessBoolField) = 0 :=
    meanField_fluctuationField uniformBoolMeasure integrable_witnessBoolField
  have hvar :
      (∫ ω, fluctuationField uniformBoolMeasure witnessBoolField ω ^ 2 ∂uniformBoolMeasure) =
        1 := by
    rw [integral_uniformBoolMeasure, hfluct_true, hfluct_false]
    norm_num
  refine ⟨hmean, hfluct_true, ?_, hmean_fluct, hvar, ?_⟩
  · change fluctuationField uniformBoolMeasure witnessBoolField true ≠ 0
    rw [hfluct_true]
    norm_num
  · change
      (∫ ω, fluctuationField uniformBoolMeasure witnessBoolField ω ^ 2 ∂uniformBoolMeasure) ≠ 0
    rw [hvar]
    norm_num

private def quadSubmodule : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), (fun x : ℝ ↦ x), (fun x : ℝ ↦ x ^ 2)}

private lemma differentiable_of_mem_quadSubmodule {g : ℝ → ℝ} (hg : g ∈ quadSubmodule) :
    Differentiable ℝ g := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact differentiable_const 1
    · exact differentiable_id
    · exact differentiable_id.pow 2
  · exact differentiable_zero
  · intro u v _ _ hu hv
    exact hu.add hv
  · intro r u _ hu
    exact hu.const_smul r

private noncomputable def quadDerivLinear : quadSubmodule →ₗ[ℝ] (ℝ → ℝ) where
  toFun g := deriv g.1
  map_add' g₁ g₂ := by
    ext x
    exact deriv_add ((differentiable_of_mem_quadSubmodule g₁.2) x)
      ((differentiable_of_mem_quadSubmodule g₂.2) x)
  map_smul' r g := by
    ext x
    have hd : HasDerivAt (r • g.1) (r • deriv g.1 x) x :=
      HasDerivAt.const_smul r (differentiable_of_mem_quadSubmodule g.2 x).hasDerivAt
    simpa [smul_eq_mul] using hd.deriv

private noncomputable def realFunDerivLieAction : ℝ →ₗ[ℝ] (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  let h : ∃ W' : Submodule ℝ (ℝ → ℝ), IsCompl quadSubmodule W' :=
    Submodule.exists_isCompl quadSubmodule
  let proj : (ℝ → ℝ) →ₗ[ℝ] quadSubmodule := quadSubmodule.projectionOnto _ h.choose_spec
  let D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := quadDerivLinear.comp proj
  { toFun := fun c ↦ c • D
    map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ D
    map_smul' := fun r c ↦ mul_smul r c D }

private lemma realFunDerivLieAction_apply_of_mem (c : ℝ) {g : ℝ → ℝ} (hg : g ∈ quadSubmodule)
    (x : ℝ) :
    realFunDerivLieAction c g x = c * deriv g x := by
  let h : ∃ W' : Submodule ℝ (ℝ → ℝ), IsCompl quadSubmodule W' :=
    Submodule.exists_isCompl quadSubmodule
  have hproj : quadSubmodule.projectionOnto _ h.choose_spec g = ⟨g, hg⟩ :=
    Submodule.projectionOnto_apply_left h.choose_spec ⟨g, hg⟩
  change (c • (quadDerivLinear (quadSubmodule.projectionOnto _ h.choose_spec g))) x =
    c * deriv g x
  rw [hproj]
  rfl

/-- Non-degenerate witness for `stratToItoLieCorrection` on `ℝ → ℝ`: there exists an `ℝ`-linear
Lie-derivative action `L : ℝ →ₗ[ℝ] (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)` agreeing with `c * deriv g x` on
quadratic polynomials such that for `m = 1`, `ξ 0 = 1`, and `f x = x ^ 2`,
`stratToItoLieCorrection L ξ f 0 = 1 ≠ 0`. -/
theorem witness_stratToItoLieCorrection_realFun :
    ∃ L : ℝ →ₗ[ℝ] (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      (∀ c x, L c (fun t : ℝ ↦ t ^ 2) x = c * deriv (fun t : ℝ ↦ t ^ 2) x) ∧
      (∀ c x, L c (fun t : ℝ ↦ 2 * t) x = c * deriv (fun t : ℝ ↦ 2 * t) x) ∧
      stratToItoLieCorrection L (fun _ : Fin 1 ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2) 0 = 1 ∧
      stratToItoLieCorrection L (fun _ : Fin 1 ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2) 0 ≠ 0 := by
  have hf_mem : (fun t : ℝ ↦ t ^ 2) ∈ quadSubmodule :=
    Submodule.subset_span (by simp)
  have hx_mem : (fun t : ℝ ↦ t) ∈ quadSubmodule :=
    Submodule.subset_span (by simp)
  have h2x_mem : (fun t : ℝ ↦ 2 * t) ∈ quadSubmodule := by
    have heq : (fun t : ℝ ↦ 2 * t) = (2 : ℝ) • (fun t : ℝ ↦ t) := by
      ext t
      simp
    rw [heq]
    exact quadSubmodule.smul_mem 2 hx_mem
  have hderiv_sq : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t
    simp
  have hderiv_2x : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ 2 := by
    ext t
    have hderiv : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact hderiv.deriv
  have hstep : realFunDerivLieAction 1 (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t
    rw [realFunDerivLieAction_apply_of_mem 1 hf_mem t, hderiv_sq]
    simp
  refine ⟨realFunDerivLieAction, ?_, ?_, ?_, ?_⟩
  · intro c x
    exact realFunDerivLieAction_apply_of_mem c hf_mem x
  · intro c x
    exact realFunDerivLieAction_apply_of_mem c h2x_mem x
  · simp only [stratToItoLieCorrection_def, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
    rw [hstep, realFunDerivLieAction_apply_of_mem 1 h2x_mem 0, hderiv_2x]
    norm_num
  · simp only [stratToItoLieCorrection_def, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]
    rw [hstep, realFunDerivLieAction_apply_of_mem 1 h2x_mem 0, hderiv_2x]
    norm_num

/-- Non-degenerate witness on the commutative polynomial algebra `Polynomial ℝ` demonstrating both
`stratToItoLieCorrection` and the second-order Leibniz product rule
`stratToItoLieCorrection_mul_of_leibniz` on `Polynomial.X * Polynomial.X`. -/
theorem witness_stratToItoLieCorrection_polynomial :
    let L : ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
      { toFun := fun c ↦ c • Polynomial.derivative
        map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ _
        map_smul' := fun r c ↦ mul_smul r c _ }
    let ξ : Fin 1 → ℝ := fun _ ↦ 1
    stratToItoLieCorrection L ξ (Polynomial.X * Polynomial.X) = Polynomial.C 1 ∧
      stratToItoLieCorrection L ξ (Polynomial.X * Polynomial.X) ≠ 0 := by
  intro L ξ
  have hleib : ∀ (k : Fin 1) (p q : Polynomial ℝ),
      L (ξ k) (p * q) = L (ξ k) p * q + p * L (ξ k) q := by
    intro k p q
    simp only [L, ξ, LinearMap.coe_mk, AddHom.coe_mk, one_smul, Polynomial.derivative_mul]
  have h1 : stratToItoLieCorrection L ξ (Polynomial.X * Polynomial.X) = Polynomial.C 1 := by
    rw [stratToItoLieCorrection_mul_of_leibniz L ξ hleib]
    simp [L, ξ, Polynomial.derivative_X]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp

end Witnesses

end ProbabilityTheory.StochasticLieTransport
