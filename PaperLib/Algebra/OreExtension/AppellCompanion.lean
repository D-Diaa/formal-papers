module

public import PaperLib.Algebra.OreExtension.DifferentialTwist
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Riccati Polynomials, Kummer–Schwarz Identities, Appell Cubes, and Derivative Companions

Building on `PaperLib.Algebra.OreExtension.DifferentialTwist`, this module develops the
second- and third-order operator calculus over differential rings and fields:

1. **Integration and linear-operator closure predicates**: `IsClosedUnderIntegration`,
   `IsLinearlyClosedUpTo`, `IsLinearlyClosed`, `IsLinearlySurjectiveUpTo`, and
   `IsLinearlySurjective`.
2. **Recursive Riccati differential polynomials (`riccatiJetPoly`, `riccatiOpPoly`)**:
   $R_0 = 1$, $R_{n+1} = Z R_n + R_n'$, and $\mathrm{Ri}(A) = \sum_n C(a_n) R_n \in R\{Z\}$,
   satisfying $y \cdot \mathrm{Ri}(A)(y^\dagger) = A(y)$ for every unit $y \in R^\times$.
3. **Normal-form reduction and Kummer–Schwarz identities (`monicSecondOrderOp`,
   `normalFormPotential`, `kummerDiffPoly`)**: unit-twist gauge reduction of
   $\partial_d^2 + a_1 \partial_d + a_0$ to $\frac{1}{4}(4 \partial_d^2 + f)$ with
   $f = \omega_d(a_1) + 4 a_0$, explicit rational and complex-factorized formulas for Kummer's
   map $\sigma_d(y)$, and algebraic closedness of `d.constantSubring` in a characteristic-zero
   differential field.
4. **Appell's third-order symmetric-square operator (`appellCubeOp`)**: for
   $A = 4 \partial_d^2 + C(f)$ and $B = \partial_d^3 + C(f) \partial_d + C(f'/2)$, any
   $y, z \in \ker A$ satisfy $y z \in \ker B$, and $C_d$-linearly independent $y, z \in K$ yield
   $C_d$-linearly independent $y^2, y z, z^2$.
5. **Derivative companion operators (`derivCompanionOp`)**: for any operator $A \in K[\partial_d]$
   with $a_0 := A(1) \ne 0$, the unique operator $A^\partial \in K[\partial_d]$ satisfying
   $A^\partial \partial_d = \partial_d A - C(a_0^\dagger) A$, preserving monicity and natural
   degree, intertwining $A(y) = 0 \implies A^\partial(y') = 0$, and mapping $\ker_R A$ injectively
   into $\ker_R A^\partial$ via $y \mapsto y'$.

## Main declarations

- `DifferentialOperator.IsClosedUnderIntegration`, `DifferentialOperator.IsLinearlyClosedUpTo`,
  `DifferentialOperator.IsLinearlyClosed`, `DifferentialOperator.IsLinearlySurjectiveUpTo`,
  `DifferentialOperator.IsLinearlySurjective`,
  `DifferentialOperator.IsLinearlySurjectiveUpTo.isClosedUnderIntegration`.
- `DifferentialOperator.riccatiJetPoly`, `DifferentialOperator.riccatiOpPoly`,
  `DifferentialOperator.mul_evalDiffPoly_riccatiJetPoly`,
  `DifferentialOperator.mul_evalDiffPoly_riccatiOpPoly`.
- `DifferentialOperator.monicSecondOrderOp`, `DifferentialOperator.normalFormPotential`,
  `DifferentialOperator.four_mul_twistOp_monicSecondOrderOp`,
  `DifferentialOperator.sigmaMap_neg`, `DifferentialOperator.sigmaMap_eq_div`,
  `DifferentialOperator.sigmaMap_eq_omegaMap_quadImag`, `DifferentialOperator.kummerDiffPoly`,
  `DifferentialOperator.evalDiffPoly_kummerDiffPoly_eq_zero_iff`,
  `DifferentialOperator.kerSubmodule_four_derivOp_sq_ne_bot_iff`.
- `DifferentialOperator.isAlgebraic_constantSubring_eq`, `DifferentialOperator.appellCubeOp`,
  `DifferentialOperator.applyOp_appellCubeOp_mul`,
  `DifferentialOperator.linearIndependent_sq_mul_sq`.
- `DifferentialOperator.derivCompanionOp`, `DifferentialOperator.derivCompanionOp_mul_derivOp`,
  `DifferentialOperator.derivCompanionOp_unique`, `DifferentialOperator.monic_derivCompanionOp`,
  `DifferentialOperator.natDegree_derivCompanionOp`,
  `DifferentialOperator.derivCompanionOp_constOp`,
  `DifferentialOperator.derivCompanionOp_order_one`,
  `DifferentialOperator.derivCompanionOp_order_two`,
  `DifferentialOperator.evalOpHom_derivCompanionOp_deriv`,
  `DifferentialOperator.deriv_injective_on_ker_of_coeff_zero_ne_zero`.
-/

@[expose] public section

namespace DifferentialOperator

/-! ### 1. Integration closure, linear closure, linear surjectivity, and Riccati polynomials -/

section RiccatiAndClosure

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- A differential ring $(R, d)$ is *closed under integration* if $d : R \to R$ is surjective. -/
def IsClosedUnderIntegration (d : Derivation k R R) : Prop :=
  Function.Surjective d

@[simp] theorem isClosedUnderIntegration_iff {d : Derivation k R R} :
    IsClosedUnderIntegration d ↔ ∀ a : R, ∃ y : R, d y = a :=
  Iff.rfl

/-- $(R, d)$ is *$r$-linearly closed* if every monic $A \in R[\partial_d]$ of positive natural
degree $\le r$ admits an operator splitting over $R$. -/
def IsLinearlyClosedUpTo (d : Derivation k R R) (r : ℕ) : Prop :=
  ∀ A : LinearDiffOp d, A.Monic → 0 < A.natDegree → A.natDegree ≤ r →
    ∃ gs : List R, IsOperatorSplitting d A gs

@[simp] theorem isLinearlyClosedUpTo_iff {d : Derivation k R R} {r : ℕ} :
    IsLinearlyClosedUpTo d r ↔
      ∀ A : LinearDiffOp d, A.Monic → 0 < A.natDegree → A.natDegree ≤ r →
        ∃ gs : List R, IsOperatorSplitting d A gs :=
  Iff.rfl

/-- $(R, d)$ is *linearly closed* if it is $r$-linearly closed for every $r \in \mathbb{N}$. -/
def IsLinearlyClosed (d : Derivation k R R) : Prop :=
  ∀ r : ℕ, IsLinearlyClosedUpTo d r

@[simp] theorem isLinearlyClosed_iff {d : Derivation k R R} :
    IsLinearlyClosed d ↔ ∀ r : ℕ, IsLinearlyClosedUpTo d r :=
  Iff.rfl

/-- $(R, d)$ is *$r$-linearly surjective* if every nonzero $A \in R[\partial_d]$ of natural degree
$\le r$ induces a surjective map $y \mapsto A(y)$ on $R$. -/
def IsLinearlySurjectiveUpTo (d : Derivation k R R) (r : ℕ) : Prop :=
  ∀ A : LinearDiffOp d, A ≠ 0 → A.natDegree ≤ r → Function.Surjective (applyOp d A)

@[simp] theorem isLinearlySurjectiveUpTo_iff {d : Derivation k R R} {r : ℕ} :
    IsLinearlySurjectiveUpTo d r ↔
      ∀ A : LinearDiffOp d, A ≠ 0 → A.natDegree ≤ r → Function.Surjective (applyOp d A) :=
  Iff.rfl

/-- $(R, d)$ is *linearly surjective* if it is $r$-linearly surjective for all $r \in \mathbb{N}$.
-/
def IsLinearlySurjective (d : Derivation k R R) : Prop :=
  ∀ r : ℕ, IsLinearlySurjectiveUpTo d r

@[simp] theorem isLinearlySurjective_iff {d : Derivation k R R} :
    IsLinearlySurjective d ↔ ∀ r : ℕ, IsLinearlySurjectiveUpTo d r :=
  Iff.rfl

/-- Every $1$-linearly surjective nontrivial differential ring is closed under integration. -/
theorem IsLinearlySurjectiveUpTo.isClosedUnderIntegration [Nontrivial R]
    {d : Derivation k R R} (h : IsLinearlySurjectiveUpTo d 1) :
    IsClosedUnderIntegration d := by
  have hne : (derivOp d : LinearDiffOp d) ≠ 0 := by
    rw [derivOp_def]
    exact TauCeti.OreExtension.monic_X.ne_zero
  have hdeg : (derivOp d).natDegree ≤ 1 := by
    rw [derivOp_def, TauCeti.OreExtension.natDegree_X]
  intro a
  obtain ⟨y, hy⟩ := h (derivOp d) hne hdeg a
  exact ⟨y, by simpa using hy⟩

/-- Recursive Riccati differential polynomials $R_n = \mathrm{Ri}(Y^{(n)}) \in R\{Z\}$ defined by
$R_0 = 1$ and $R_{n+1} = Z \cdot R_n + R_n'$. -/
noncomputable def riccatiJetPoly (d : Derivation k R R) :
    ℕ → DifferentialJet.UnivariateDiffPoly R
  | 0 => 1
  | n + 1 =>
      DifferentialJet.diffIndet R * riccatiJetPoly d n +
        DifferentialJet.diffPolyDeriv d (riccatiJetPoly d n)

@[simp] theorem riccatiJetPoly_zero (d : Derivation k R R) :
    riccatiJetPoly d 0 = 1 :=
  rfl

@[simp] theorem riccatiJetPoly_succ (d : Derivation k R R) (n : ℕ) :
    riccatiJetPoly d (n + 1) =
      DifferentialJet.diffIndet R * riccatiJetPoly d n +
        DifferentialJet.diffPolyDeriv d (riccatiJetPoly d n) :=
  rfl

theorem riccatiJetPoly_one (d : Derivation k R R) :
    riccatiJetPoly d 1 = DifferentialJet.diffIndet R := by
  simp [riccatiJetPoly]

theorem riccatiJetPoly_two (d : Derivation k R R) :
    riccatiJetPoly d 2 =
      DifferentialJet.diffIndet R ^ 2 + DifferentialJet.jetVar R 1 := by
  rw [riccatiJetPoly_succ, riccatiJetPoly_one, DifferentialJet.diffIndet_eq_jetVar_zero,
    DifferentialJet.diffPolyDeriv_jetVar, sq]

/-- Riccati differential polynomial $\mathrm{Ri}(A) = \sum_n C(a_n) R_n \in R\{Z\}$ of a linear
differential operator $A \in R[\partial_d]$. -/
noncomputable def riccatiOpPoly (d : Derivation k R R) (A : LinearDiffOp d) :
    DifferentialJet.UnivariateDiffPoly R :=
  A.toFinsupp.sum fun n a ↦ MvPolynomial.C a * riccatiJetPoly d n

theorem riccatiOpPoly_def (d : Derivation k R R) (A : LinearDiffOp d) :
    riccatiOpPoly d A = A.toFinsupp.sum fun n a ↦ MvPolynomial.C a * riccatiJetPoly d n :=
  rfl

@[simp] theorem riccatiOpPoly_zero (d : Derivation k R R) :
    riccatiOpPoly d 0 = 0 := by
  simp [riccatiOpPoly]

/-- Fundamental jet Riccati identity: for any unit $y \in R^\times$ with logarithmic derivative
$z = y^\dagger$, $y \cdot R_n(z) = d^{[n]}(y)$. -/
theorem mul_evalDiffPoly_riccatiJetPoly (d : Derivation k R R) (y : Rˣ) (n : ℕ) :
    (y : R) * DifferentialJet.evalDiffPoly (RingHom.id R) d (unitLogDeriv d y)
        (riccatiJetPoly d n) = (⇑d)^[n] (y : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy_deriv : d (y : R) = (y : R) * unitLogDeriv d y := by
      rw [unitLogDeriv_def, ← mul_assoc, Units.mul_inv, one_mul]
    rw [riccatiJetPoly_succ, map_add, map_mul, DifferentialJet.diffIndet_eq_jetVar_zero,
      DifferentialJet.evalDiffPoly_jetVar, Function.iterate_zero_apply,
      DifferentialJet.evalDiffPoly_diffPolyDeriv (f := RingHom.id R) (fun _ ↦ rfl),
      Function.iterate_succ_apply', ← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy_deriv]
    ring

/-- Operator Riccati evaluation identity via differential polynomials:
$y \cdot \mathrm{Ri}(A)(y^\dagger) = A(y)$ for every $A \in R[\partial_d]$ and $y \in R^\times$. -/
theorem mul_evalDiffPoly_riccatiOpPoly (d : Derivation k R R) (A : LinearDiffOp d) (y : Rˣ) :
    (y : R) * DifferentialJet.evalDiffPoly (RingHom.id R) d (unitLogDeriv d y)
        (riccatiOpPoly d A) = applyOp d A (y : R) := by
  have hpow : ∀ (m : ℕ) (z : R), applyOp d (derivOp d ^ m) z = (⇑d)^[m] z := by
    intro m z
    induction m generalizing z with
    | zero => simp
    | succ m ihm => rw [pow_succ, applyOp_mul, applyOp_derivOp, ihm, Function.iterate_succ_apply]
  induction A using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    have hadd_f :
        (TauCeti.OreExtension.monomial (σ := AlgHom.id k R) (δ := d.toSigmaDerivation) n r +
            p).toFinsupp =
          Finsupp.single n r + p.toFinsupp := by
      ext m
      rw [← TauCeti.OreExtension.coeff_def, TauCeti.OreExtension.coeff_add,
        TauCeti.OreExtension.coeff_monomial, TauCeti.OreExtension.coeff_def, Finsupp.add_apply,
        Finsupp.single_apply]
    rw [riccatiOpPoly_def, hadd_f,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]),
      Finsupp.sum_single_index (by simp), map_add, mul_add, ← riccatiOpPoly_def, ih,
      applyOp_add, map_mul, DifferentialJet.evalDiffPoly_C, RingHom.id_apply,
      ← mul_assoc, mul_comm (y : R) r, mul_assoc, mul_evalDiffPoly_riccatiJetPoly]
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← constOp_apply, ← derivOp_def,
      applyOp_mul, applyOp_constOp, hpow]

end RiccatiAndClosure

/-! ### 2. Normal-form reduction and Kummer–Schwarz identities -/

section KummerSchwarz

open scoped QuadraticAlgebra

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The monic second-order linear differential operator $\partial_d^2 + C(a_1)\partial_d + C(a_0)$.
-/
noncomputable def monicSecondOrderOp (d : Derivation k R R) (a₁ a₀ : R) : LinearDiffOp d :=
  derivOp d ^ 2 + constOp d a₁ * derivOp d + constOp d a₀

theorem monicSecondOrderOp_def (d : Derivation k R R) (a₁ a₀ : R) :
    monicSecondOrderOp d a₁ a₀ = derivOp d ^ 2 + constOp d a₁ * derivOp d + constOp d a₀ :=
  rfl

@[simp] theorem applyOp_monicSecondOrderOp (d : Derivation k R R) (a₁ a₀ y : R) :
    applyOp d (monicSecondOrderOp d a₁ a₀) y = d (d y) + a₁ * d y + a₀ * y := by
  simp [monicSecondOrderOp, sq]

/-- The normal-form invariant potential $f = \omega_d(a_1) + 4 a_0 = 4 a_0 - 2 d(a_1) - a_1^2$
associated with $\partial_d^2 + C(a_1)\partial_d + C(a_0)$. -/
def normalFormPotential (d : Derivation k R R) (a₁ a₀ : R) : R :=
  omegaMap d a₁ + 4 * a₀

theorem normalFormPotential_def (d : Derivation k R R) (a₁ a₀ : R) :
    normalFormPotential d a₁ a₀ = omegaMap d a₁ + 4 * a₀ :=
  rfl

theorem normalFormPotential_eq (d : Derivation k R R) (a₁ a₀ : R) :
    normalFormPotential d a₁ a₀ = 4 * a₀ - 2 * d a₁ - a₁ ^ 2 := by
  rw [normalFormPotential, omegaMap_def]
  ring

/-- Gauge-twist normal form: if $u \in R^\times$ satisfies $2 u^\dagger = -a_1$, then
$4 (\partial_d^2 + C(a_1)\partial_d + C(a_0))_{\ltimes u} =
4 \partial_d^2 + C(\omega_d(a_1) + 4 a_0)$. -/
theorem four_mul_twistOp_monicSecondOrderOp (d : Derivation k R R) (a₁ a₀ : R) (u : Rˣ)
    (hu : 2 * unitLogDeriv d u = -a₁) :
    4 * twistOp d u (monicSecondOrderOp d a₁ a₀) =
      4 * derivOp d ^ 2 + constOp d (normalFormPotential d a₁ a₀) := by
  set g := unitLogDeriv d u with hg_def
  have ha₁ : a₁ = -(2 * g) := by rw [← neg_neg a₁, ← hu]
  have hd_a₁ : d a₁ = -(2 * d g) := by
    rw [ha₁, map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_ofNat 2, mul_zero,
      add_zero]
  have h4 : (4 : LinearDiffOp d) = constOp d 4 := (map_ofNat (constOp d) 4).symm
  simp only [monicSecondOrderOp_def, sq, twistOp_add, twistOp_mul, twistOp_derivOp,
    twistOp_constOp, ← hg_def]
  have hexp :
      (derivOp d + constOp d g) * (derivOp d + constOp d g) +
          constOp d a₁ * (derivOp d + constOp d g) + constOp d a₀ =
        derivOp d * derivOp d + constOp d (2 * g + a₁) * derivOp d +
          constOp d (d g + g ^ 2 + a₁ * g + a₀) := by
    have hcomm : derivOp d * constOp d g = constOp d g * derivOp d + constOp d (d g) :=
      derivOp_mul_constOp d g
    have h2g : constOp d (2 * g + a₁) = constOp d g + constOp d g + constOp d a₁ := by
      rw [two_mul, map_add, map_add]
    have hc : constOp d (d g + g ^ 2 + a₁ * g + a₀) =
        constOp d (d g) + constOp d g * constOp d g + constOp d a₁ * constOp d g +
          constOp d a₀ := by
      simp only [sq, map_add, map_mul]
    rw [h2g, hc]
    calc
      (derivOp d + constOp d g) * (derivOp d + constOp d g) +
            constOp d a₁ * (derivOp d + constOp d g) + constOp d a₀ =
          derivOp d * derivOp d + derivOp d * constOp d g + constOp d g * derivOp d +
            constOp d g * constOp d g + constOp d a₁ * derivOp d +
            constOp d a₁ * constOp d g + constOp d a₀ := by noncomm_ring
      _ = derivOp d * derivOp d + (constOp d g + constOp d g + constOp d a₁) * derivOp d +
            (constOp d (d g) + constOp d g * constOp d g + constOp d a₁ * constOp d g +
              constOp d a₀) := by
        rw [hcomm]
        noncomm_ring
  have h2ga : 2 * g + a₁ = 0 := by rw [ha₁]; ring
  rw [hexp, h2ga, map_zero, zero_mul, add_zero, mul_add, h4, ← map_mul]
  congr 2
  rw [normalFormPotential_eq, hd_a₁, ha₁]
  ring

/-- Evenness of Kummer's map: $\sigma_d(-y) = \sigma_d(y)$ for every $y \in R^\times$. -/
@[simp] theorem sigmaMap_neg (d : Derivation k R R) (y : Rˣ) :
    sigmaMap d (-y) = sigmaMap d y := by
  have h2log : unitLogDeriv d (-y) = unitLogDeriv d (-1) + unitLogDeriv d y := by
    simpa using unitLogDeriv_mul d (-1) y
  have hlog_neg1 : unitLogDeriv d (-1 : Rˣ) = 0 := by
    rw [unitLogDeriv_def]
    simp
  rw [sigmaMap_def, sigmaMap_def, h2log, hlog_neg1, zero_add, Units.val_neg, neg_sq]

/-- Explicit rational formula for Kummer's map over a differential field:
$\sigma_d(y) = (2 y\, d(d y) - 3 (d y)^2 + y^4) / y^2$. -/
theorem sigmaMap_eq_div {K : Type*} [Field K] [Algebra k K] (d : Derivation k K K) (y : Kˣ) :
    sigmaMap d y =
      (2 * (y : K) * d (d (y : K)) - 3 * d (y : K) ^ 2 + (y : K) ^ 4) / (y : K) ^ 2 := by
  have hy : (y : K) ≠ 0 := y.ne_zero
  have hinv_eq : (↑y⁻¹ : K) = (y : K)⁻¹ := Units.val_inv_eq_inv_val y
  have hlog : unitLogDeriv d y = d (y : K) / (y : K) := by
    rw [unitLogDeriv_def, hinv_eq, div_eq_inv_mul]
  have hd_log : d (unitLogDeriv d y) =
      ((y : K) * d (d (y : K)) - d (y : K) ^ 2) / (y : K) ^ 2 := by
    rw [hlog, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [hy]
  rw [sigmaMap_def, omegaMap_def, map_neg, hd_log, hlog]
  field_simp [hy]
  ring

/-- Complexified Schwarzian factorization
$\sigma_d(y) = \omega_{R[\mathrm{i}]}(-y^\dagger + y\mathrm{i})$
in $R[\mathrm{i}] = \mathrm{QuadraticAlgebra}\,R\,(-1)\,0$. -/
theorem sigmaMap_eq_omegaMap_quadImag (d : Derivation ℤ R R) (y : Rˣ) :
    (⟨sigmaMap d y, 0⟩ : QuadraticAlgebra R (-1) 0) =
      omegaMap (quadImagDeriv d) ⟨-unitLogDeriv d y, (y : R)⟩ := by
  have hy_deriv : d (y : R) = (y : R) * unitLogDeriv d y := by
    rw [unitLogDeriv_def, ← mul_assoc, Units.mul_inv, one_mul]
  rw [omegaMap_def, quadImagDeriv_mk, sigmaMap_def, omegaMap_def]
  ext
  · simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_ofNat, sq]
    ring
  · simp only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, sq]
    rw [hy_deriv]
    ring

/-- Kummer's differential polynomial $P_f(Y) = 2 Y Y'' - 3 (Y')^2 + Y^4 - C(f) Y^2 \in R\{Y\}$. -/
noncomputable def kummerDiffPoly (f : R) :
    DifferentialJet.UnivariateDiffPoly R :=
  2 * DifferentialJet.jetVar R 0 * DifferentialJet.jetVar R 2 -
    3 * DifferentialJet.jetVar R 1 ^ 2 +
    DifferentialJet.jetVar R 0 ^ 4 -
    MvPolynomial.C f * DifferentialJet.jetVar R 0 ^ 2

theorem kummerDiffPoly_def (f : R) :
    kummerDiffPoly f =
      2 * DifferentialJet.jetVar R 0 * DifferentialJet.jetVar R 2 -
        3 * DifferentialJet.jetVar R 1 ^ 2 +
        DifferentialJet.jetVar R 0 ^ 4 -
        MvPolynomial.C f * DifferentialJet.jetVar R 0 ^ 2 :=
  rfl

/-- Over a differential field $K$, $\sigma_d(y) = f$ holds for $y \in K^\times$ if and only if
$y$ is a zero of Kummer's differential polynomial $2 Y Y'' - 3 (Y')^2 + Y^4 - f Y^2$. -/
theorem evalDiffPoly_kummerDiffPoly_eq_zero_iff {K : Type*} [Field K] [Algebra k K]
    (d : Derivation k K K) (f : K) (y : Kˣ) :
    DifferentialJet.evalDiffPoly (RingHom.id K) d (y : K) (kummerDiffPoly f) = 0 ↔
      sigmaMap d y = f := by
  have hy2 : (y : K) ^ 2 ≠ 0 := pow_ne_zero 2 y.ne_zero
  rw [kummerDiffPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, DifferentialJet.evalDiffPoly_C,
    RingHom.id_apply, DifferentialJet.evalDiffPoly_jetVar, Function.iterate_zero_apply,
    Function.iterate_succ_apply']
  rw [sigmaMap_eq_div, div_eq_iff hy2, sub_eq_zero]

/-- Over a differential field $K$, $\ker_K(4 \partial_d^2 + C(f)) \ne \bot$ holds if and only if
$f = \omega_d(2 u^\dagger)$ for some $u \in K^\times$. -/
theorem kerSubmodule_four_derivOp_sq_ne_bot_iff {K : Type*} [Field K] [Algebra k K]
    (d : Derivation k K K) (f : K) :
    kerSubmodule d (4 * derivOp d ^ 2 + constOp d f) ≠ ⊥ ↔
      ∃ u : Kˣ, omegaMap d (2 * unitLogDeriv d u) = f := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨y, hy_mem, hy0⟩
    let u : Kˣ := Units.mk0 y hy0
    refine ⟨u, ?_⟩
    rw [mem_kerSubmodule_iff] at hy_mem
    have hlog : unitLogDeriv d u = d y / y := by
      simp [u, unitLogDeriv_def, div_eq_inv_mul]
    have hd_log : d (unitLogDeriv d u) = (y * d (d y) - d y ^ 2) / y ^ 2 := by
      rw [hlog, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hy0]
    have h4 : (4 : LinearDiffOp d) = constOp d 4 := (map_ofNat (constOp d) 4).symm
    have happ : applyOp d (4 * derivOp d ^ 2 + constOp d f) y =
        y * (f - omegaMap d (2 * unitLogDeriv d u)) := by
      rw [applyOp_add, h4, sq, ← mul_assoc, applyOp_mul, applyOp_mul, applyOp_derivOp,
        applyOp_derivOp, applyOp_constOp, applyOp_constOp, omegaMap_def, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, d.map_ofNat 2, mul_zero, add_zero, hd_log, hlog]
      field_simp [hy0]
      ring
    have h0 : y * (f - omegaMap d (2 * unitLogDeriv d u)) = 0 := happ ▸ hy_mem
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hy0)).symm
  · rintro ⟨u, rfl⟩
    refine ⟨(u : K), ?_, u.ne_zero⟩
    rw [mem_kerSubmodule_iff]
    have hy0 : (u : K) ≠ 0 := u.ne_zero
    have hinv : (↑u⁻¹ : K) = (u : K)⁻¹ := Units.val_inv_eq_inv_val u
    have hlog : unitLogDeriv d u = d (u : K) / (u : K) := by
      rw [unitLogDeriv_def, hinv, div_eq_inv_mul]
    have hd_log : d (unitLogDeriv d u) =
        ((u : K) * d (d (u : K)) - d (u : K) ^ 2) / (u : K) ^ 2 := by
      rw [hlog, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp [hy0]
    have h4 : (4 : LinearDiffOp d) = constOp d 4 := (map_ofNat (constOp d) 4).symm
    rw [applyOp_add, h4, sq, ← mul_assoc, applyOp_mul, applyOp_mul, applyOp_derivOp,
      applyOp_derivOp, applyOp_constOp, applyOp_constOp, omegaMap_def, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, d.map_ofNat 2, mul_zero, add_zero, hd_log, hlog]
    field_simp [hy0]
    ring

end KummerSchwarz

/-! ### 3. Relative algebraic closedness of constants and Appell's symmetric-square operator -/

section AppellOperator

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

private def constantSubfieldOfDeriv (d : Derivation k K K) : Subfield K where
  __ := d.constantSubring
  inv_mem' {c} hc := by
    change d c = 0 at hc
    change d c⁻¹ = 0
    by_cases hc0 : c = 0
    · subst hc0; simp
    · have h1 := congrArg d (mul_inv_cancel₀ hc0)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero,
        d.map_one_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc0

private def derivOverConstantSubfield (d : Derivation k K K) :
    Derivation (constantSubfieldOfDeriv d) K K where
  toFun := d
  map_add' := d.map_add'
  map_smul' c x := by
    change d ((c : K) * x) = (c : K) * d x
    have hc : d (c : K) = 0 := c.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz'

/-- In any characteristic-zero differential field $(K, d)$, the constant subring $\ker(d)$ is
algebraically closed in $K$: every element $y \in K$ algebraic over `d.constantSubring` satisfies
$d(y) = 0$. -/
theorem isAlgebraic_constantSubring_eq [CharZero K] (d : Derivation k K K) {y : K}
    (hy : IsAlgebraic d.constantSubring y) : d y = 0 := by
  let C := constantSubfieldOfDeriv d
  let dC := derivOverConstantSubfield d
  have hyC : IsAlgebraic C y := by
    rcases hy with ⟨P, hP0, hPy⟩
    let ι : d.constantSubring →+* C :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ι := fun a b hab ↦ Subtype.ext (congrArg Subtype.val hab)
    refine ⟨P.map ι,
      fun h0 ↦ hP0 (Polynomial.map_injective ι hι_inj (h0.trans (Polynomial.map_zero ι).symm)),
      ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hPy
  have hint : IsIntegral C y := hyC.isIntegral
  let P := minpoly C y
  have hP_irr : Irreducible P := minpoly.irreducible hint
  have hP_deg : 0 < P.natDegree := hP_irr.natDegree_pos
  have haeval : ∀ Q : Polynomial C,
      dC (Polynomial.aeval y Q) = Polynomial.aeval y (Polynomial.derivative Q) * dC y := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, ihp, ihq, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, show dC (algebraMap C K c) = 0 from c.2,
        mul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul,
        map_natCast]
      ring
  have h0 : Polynomial.aeval y (Polynomial.derivative P) * d y = 0 := by
    have h1 := haeval P
    rw [minpoly.aeval, map_zero] at h1
    exact h1.symm
  have hderiv_ne : Polynomial.aeval y (Polynomial.derivative P) ≠ 0 := by
    intro hvan
    have hdvd : P ∣ Polynomial.derivative P := minpoly.dvd C y hvan
    have hd_ne : Polynomial.derivative P ≠ 0 := by
      intro hd0
      have hc := congrArg (fun q ↦ q.coeff (P.natDegree - 1)) hd0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
        Nat.sub_add_cancel hP_deg] at hc
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_irr.ne_zero
      have hnat : (↑(P.natDegree - 1) + 1 : C) ≠ 0 := by
        have hm : (↑(P.natDegree - 1) + 1 : C) = (P.natDegree : C) := by
          norm_cast
          exact Nat.sub_add_cancel hP_deg
        rw [hm]
        exact Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hP_deg)
      exact mul_ne_zero hlc hnat hc
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hd_ne)
      (Polynomial.natDegree_derivative_lt (Nat.ne_zero_of_lt hP_deg))
  exact (mul_eq_zero.mp h0).resolve_left hderiv_ne

/-- Appell's third-order linear differential operator
$B = \partial_d^3 + C(f)\partial_d + C(d(f)/2) \in K[\partial_d]$ associated with
$A = 4 \partial_d^2 + C(f)$. -/
noncomputable def appellCubeOp (d : Derivation k K K) (f : K) : LinearDiffOp d :=
  derivOp d ^ 3 + constOp d f * derivOp d + constOp d (d f / 2)

theorem appellCubeOp_def (d : Derivation k K K) (f : K) :
    appellCubeOp d f = derivOp d ^ 3 + constOp d f * derivOp d + constOp d (d f / 2) :=
  rfl

@[simp] theorem applyOp_appellCubeOp (d : Derivation k K K) (f w : K) :
    applyOp d (appellCubeOp d f) w = d (d (d w)) + f * d w + d f / 2 * w := by
  have hp3 : derivOp d ^ 3 = derivOp d * (derivOp d * derivOp d) := by
    rw [pow_succ, pow_two]
    noncomm_ring
  simp [appellCubeOp, hp3]

/-- **Appell's Product Lemma**: if $y, z \in \ker_K(4 \partial_d^2 + C(f))$, then
$y z \in \ker_K(\partial_d^3 + C(f)\partial_d + C(d(f)/2))$. -/
theorem applyOp_appellCubeOp_mul [CharZero K] (d : Derivation k K K) (f : K) {y z : K}
    (hy : applyOp d (4 * derivOp d ^ 2 + constOp d f) y = 0)
    (hz : applyOp d (4 * derivOp d ^ 2 + constOp d f) z = 0) :
    applyOp d (appellCubeOp d f) (y * z) = 0 := by
  have h4 : (4 : LinearDiffOp d) = constOp d 4 := (map_ofNat (constOp d) 4).symm
  have hddy : d (d y) = -(f / 4) * y := by
    rw [applyOp_add, h4, sq, ← mul_assoc, applyOp_mul, applyOp_mul, applyOp_derivOp,
      applyOp_derivOp, applyOp_constOp, applyOp_constOp] at hy
    linear_combination (1 / 4 : K) * hy
  have hddz : d (d z) = -(f / 4) * z := by
    rw [applyOp_add, h4, sq, ← mul_assoc, applyOp_mul, applyOp_mul, applyOp_derivOp,
      applyOp_derivOp, applyOp_constOp, applyOp_constOp] at hz
    linear_combination (1 / 4 : K) * hz
  have hd1 : d (y * z) = y * d z + z * d y := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hd2 : d (d (y * z)) = 2 * d y * d z - (f / 2) * (y * z) := by
    rw [hd1, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hddy, hddz]
    ring
  have hd_half : d (f / 2) = d f / 2 := by
    have h2 : f = 2 * (f / 2) := by ring
    have hd2f := congrArg d h2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.map_ofNat 2, mul_zero, add_zero] at hd2f
    linear_combination -(1 / 2 : K) * hd2f
  have hd3 : d (d (d (y * z))) = -f * d (y * z) - (d f / 2) * (y * z) := by
    rw [hd2, map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      d.map_ofNat 2, mul_zero, add_zero, hddy, hddz, hd_half, hd1]
    ring
  rw [applyOp_appellCubeOp, hd3]
  ring

/-- **Appell's Quadratic Independence Lemma**: over a characteristic-zero differential field
$(K, d)$, if $y, z \in K$ are linearly independent over `d.constantSubring`, then the symmetric
products $![y^2, y * z, z^2]$ are linearly independent over `d.constantSubring`. -/
theorem linearIndependent_sq_mul_sq [CharZero K] (d : Derivation k K K) {y z : K}
    (hlin : LinearIndependent d.constantSubring ![y, z]) :
    LinearIndependent d.constantSubring ![y ^ 2, y * z, z ^ 2] := by
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc hne_i
  have hy0 : y ≠ 0 := by
    intro hy
    have h1 := hlin ![1, 0] (by simp [Fin.sum_univ_two, hy]) 0
    exact one_ne_zero h1
  have hz0 : z ≠ 0 := by
    intro hz
    have h1 := hlin ![0, 1] (by simp [Fin.sum_univ_two, hz]) 1
    exact one_ne_zero h1
  have hsum : (c 0 : K) * y ^ 2 + (c 1 : K) * (y * z) + (c 2 : K) * z ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, Subring.smul_def, add_assoc] using hc
  by_contra hci
  by_cases hc0 : c 0 = 0
  · by_cases hc2 : c 2 = 0
    · fin_cases hne_i
      · exact hci hc0
      · simp only [hc0, hc2, Subring.coe_zero, zero_mul, zero_add, add_zero] at hsum
        have hc1_zero : (c 1 : K) = 0 :=
          (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero hy0 hz0)
        exact hci (Subtype.ext hc1_zero)
      · exact hci hc2
    · have hquad : (c 1 : K) * y + (c 2 : K) * z = 0 := by
        apply mul_right_cancel₀ hz0
        calc
          ((c 1 : K) * y + (c 2 : K) * z) * z =
              (c 0 : K) * y ^ 2 + (c 1 : K) * (y * z) + (c 2 : K) * z ^ 2 := by
            simp [hc0]; ring
          _ = 0 * z := by rw [hsum, zero_mul]
      exact hc2 (hlin ![c 1, c 2] (by simpa [Fin.sum_univ_two, Subring.smul_def] using hquad) 1)
  · let u : K := y / z
    let P : Polynomial d.constantSubring :=
      Polynomial.C (c 0) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0_eq := congrArg (fun q ↦ q.coeff 2) hP0
      exact hc0 (by simpa [P] using hc0_eq)
    have hP_eval : Polynomial.aeval u P = 0 := by
      simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change (c 0 : K) * u ^ 2 + (c 1 : K) * u + (c 2 : K) = 0
      dsimp only [u]
      field_simp [hz0]
      linear_combination hsum
    have hdu : d u = 0 := isAlgebraic_constantSubring_eq d ⟨P, hP_ne, hP_eval⟩
    have hu_mem : u ∈ d.constantSubring := hdu
    have hrel : (1 : d.constantSubring) • y + (-⟨u, hu_mem⟩ : d.constantSubring) • z = 0 := by
      change (1 : K) * y + -u * z = 0
      dsimp only [u]
      field_simp [hz0]
      ring
    have h10 := hlin ![1, -⟨u, hu_mem⟩] (by simpa [Fin.sum_univ_two] using hrel) 0
    exact one_ne_zero h10

end AppellOperator

/-! ### 4. Derivative companion operators $A^\partial$ -/

section CompanionOperator

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Given an operator $A \in K[\partial_d]$ (with $a_0 := A_0 = A(1)$), the *derivative companion
operator* $A^\partial \in K[\partial_d]$ is the unique skew quotient of
$\partial_d A - C(d(a_0)/a_0) A$ on the right by $\partial_d$. -/
noncomputable def derivCompanionOp (d : Derivation k K K) (A : LinearDiffOp d) :
    LinearDiffOp d :=
  let a₀ := TauCeti.OreExtension.coeff A 0
  TauCeti.OreExtension.divByXSubC 0 (derivOp d * A - constOp d (d a₀ / a₀) * A)

theorem derivCompanionOp_def (d : Derivation k K K) (A : LinearDiffOp d) :
    derivCompanionOp d A =
      TauCeti.OreExtension.divByXSubC 0
        (derivOp d * A -
          constOp d (d (TauCeti.OreExtension.coeff A 0) / TauCeti.OreExtension.coeff A 0) * A) :=
  rfl

private lemma skewEval_zero_eq_coeff_zero (d : Derivation k K K) (P : LinearDiffOp d) :
    TauCeti.OreExtension.skewEval 0 P = TauCeti.OreExtension.coeff P 0 := by
  have h := coeff_zero_twistOp d P 1
  rw [twistOp_one_unit, unitLogDeriv_one] at h
  exact h.symm

/-- Defining operator identity for $A^\partial$: when $a_0 = A(1) \ne 0$,
$A^\partial \partial_d = \partial_d A - C(d(a_0)/a_0) A$. -/
theorem derivCompanionOp_mul_derivOp (d : Derivation k K K) {A : LinearDiffOp d}
    (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0) :
    derivCompanionOp d A * derivOp d =
      derivOp d * A -
        constOp d (d (TauCeti.OreExtension.coeff A 0) / TauCeti.OreExtension.coeff A 0) * A := by
  let a₀ := TauCeti.OreExtension.coeff A 0
  let P := derivOp d * A - constOp d (d a₀ / a₀) * A
  have hskew : TauCeti.OreExtension.skewEval 0 P = 0 := by
    rw [skewEval_zero_eq_coeff_zero]
    dsimp only [P]
    rw [TauCeti.OreExtension.coeff_sub, derivOp_def, TauCeti.OreExtension.coeff_X_mul_zero,
      constOp_apply, TauCeti.OreExtension.coeff_C_mul]
    change d a₀ - d a₀ / a₀ * a₀ = 0
    rw [div_mul_cancel₀ _ ha₀, sub_self]
  have hdiv := TauCeti.OreExtension.divByXSubC_mul_X_sub_C_add 0 P
  rw [hskew, map_zero, add_zero, sub_zero, ← derivOp_def] at hdiv
  exact hdiv

/-- Uniqueness of $A^\partial$: any $B \in K[\partial_d]$ satisfying
$B \partial_d = \partial_d A - C(d(a_0)/a_0) A$ (where $a_0 = A_0 \ne 0$) equals
`derivCompanionOp d A`. -/
theorem derivCompanionOp_unique (d : Derivation k K K) {A B : LinearDiffOp d}
    (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0)
    (hB : B * derivOp d =
      derivOp d * A -
        constOp d (d (TauCeti.OreExtension.coeff A 0) / TauCeti.OreExtension.coeff A 0) * A) :
    B = derivCompanionOp d A := by
  have hderiv_ne : (derivOp d : LinearDiffOp d) ≠ 0 := by
    rw [derivOp_def]
    exact TauCeti.OreExtension.monic_X.ne_zero
  exact mul_right_cancel₀ hderiv_ne (hB.trans (derivCompanionOp_mul_derivOp d ha₀).symm)

/-- If $A$ is monic with $A_0 \ne 0$, then $A^\partial$ is monic of the same natural degree as $A$.
-/
theorem monic_and_natDegree_derivCompanionOp (d : Derivation k K K) {A : LinearDiffOp d}
    (hmon : A.Monic) (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0) :
    (derivCompanionOp d A).Monic ∧ (derivCompanionOp d A).natDegree = A.natDegree := by
  let a₀ := TauCeti.OreExtension.coeff A 0
  let B := derivCompanionOp d A
  have hX_mon : (derivOp d : LinearDiffOp d).Monic := by
    rw [derivOp_def]
    exact TauCeti.OreExtension.monic_X
  have hX_deg : (derivOp d : LinearDiffOp d).natDegree = 1 := by
    rw [derivOp_def]
    exact TauCeti.OreExtension.natDegree_X
  have heq : B * derivOp d = derivOp d * A - constOp d (d a₀ / a₀) * A :=
    derivCompanionOp_mul_derivOp d ha₀
  have hXA_mon : (derivOp d * A).Monic := hX_mon.mul hmon
  have hXA_deg : (derivOp d * A).natDegree = 1 + A.natDegree := by
    rw [hmon.natDegree_mul hX_mon.ne_zero, hX_deg]
  have hCA_deg : (constOp d (d a₀ / a₀) * A).natDegree ≤ A.natDegree := by
    rw [constOp_apply]
    exact (TauCeti.OreExtension.natDegree_mul_le _ A).trans
      (by rw [TauCeti.OreExtension.natDegree_C, zero_add])
  have hcoeff_top :
      TauCeti.OreExtension.coeff (derivOp d * A - constOp d (d a₀ / a₀) * A) (1 + A.natDegree) =
        1 := by
    have hlow :
        TauCeti.OreExtension.coeff (constOp d (d a₀ / a₀) * A) (1 + A.natDegree) = 0 :=
      TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [TauCeti.OreExtension.coeff_sub, hlow, sub_zero, ← hXA_deg,
      ← TauCeti.OreExtension.leadingCoeff_def]
    exact TauCeti.OreExtension.monic_iff.mp hXA_mon
  have hrhs_deg : (derivOp d * A - constOp d (d a₀ / a₀) * A).natDegree = 1 + A.natDegree := by
    refine le_antisymm ?_ ?_
    · exact (TauCeti.OreExtension.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
    · by_contra hlt
      have hc0 := TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hlt)
      exact one_ne_zero (hcoeff_top.symm.trans hc0)
  have hrhs_mon : (derivOp d * A - constOp d (d a₀ / a₀) * A).Monic := by
    rw [TauCeti.OreExtension.monic_iff, TauCeti.OreExtension.leadingCoeff_def, hrhs_deg]
    exact hcoeff_top
  have hBX_ne : B * derivOp d ≠ 0 := heq ▸ hrhs_mon.ne_zero
  have hB_ne : B ≠ 0 := left_ne_zero_of_mul hBX_ne
  have hB_deg : B.natDegree = A.natDegree := by
    have hd := congrArg TauCeti.OreExtension.natDegree heq
    rw [hX_mon.natDegree_mul hB_ne, hX_deg, hrhs_deg, add_comm B.natDegree 1] at hd
    omega
  have hB_mon : B.Monic := by
    have hlc := congrArg TauCeti.OreExtension.leadingCoeff heq
    rw [hX_mon.leadingCoeff_mul] at hlc
    exact TauCeti.OreExtension.monic_iff.mpr
      (hlc.trans (TauCeti.OreExtension.monic_iff.mp hrhs_mon))
  exact ⟨hB_mon, hB_deg⟩

theorem monic_derivCompanionOp (d : Derivation k K K) {A : LinearDiffOp d}
    (hmon : A.Monic) (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0) :
    (derivCompanionOp d A).Monic :=
  (monic_and_natDegree_derivCompanionOp d hmon ha₀).1

theorem natDegree_derivCompanionOp (d : Derivation k K K) {A : LinearDiffOp d}
    (hmon : A.Monic) (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0) :
    (derivCompanionOp d A).natDegree = A.natDegree :=
  (monic_and_natDegree_derivCompanionOp d hmon ha₀).2

/-- Order-$0$ companion formula: for $a_0 \ne 0$, $(C(a_0))^\partial = C(a_0)$
(so $1^\partial = 1$). -/
theorem derivCompanionOp_constOp (d : Derivation k K K) {a₀ : K} (ha₀ : a₀ ≠ 0) :
    derivCompanionOp d (constOp d a₀) = constOp d a₀ := by
  have hc0 : TauCeti.OreExtension.coeff (constOp d a₀) 0 = a₀ := by
    rw [← applyOp_at_one, applyOp_constOp, mul_one]
  have ha₀' : TauCeti.OreExtension.coeff (constOp d a₀) 0 ≠ 0 := by rwa [hc0]
  symm
  apply derivCompanionOp_unique d ha₀'
  rw [hc0, derivOp_mul_constOp, ← map_mul, div_mul_cancel₀ _ ha₀]
  abel

/-- Order-$1$ companion formula: for $a_0 \ne 0$,
$(\partial_d + C(a_0))^\partial = \partial_d + C(a_0 - d(a_0)/a_0)$. -/
theorem derivCompanionOp_order_one (d : Derivation k K K) {a₀ : K} (ha₀ : a₀ ≠ 0) :
    derivCompanionOp d (derivOp d + constOp d a₀) =
      derivOp d + constOp d (a₀ - d a₀ / a₀) := by
  have hc0 : TauCeti.OreExtension.coeff (derivOp d + constOp d a₀) 0 = a₀ := by
    rw [← applyOp_at_one, applyOp_add, applyOp_derivOp, d.map_one_eq_zero, applyOp_constOp,
      mul_one, zero_add]
  have ha₀' : TauCeti.OreExtension.coeff (derivOp d + constOp d a₀) 0 ≠ 0 := by rwa [hc0]
  symm
  apply derivCompanionOp_unique d ha₀'
  rw [hc0, add_mul, mul_add, mul_add, derivOp_mul_constOp, ← map_mul, div_mul_cancel₀ _ ha₀,
    map_sub]
  noncomm_ring

/-- Order-$2$ companion formula: for $a_0 \ne 0$,
$(\partial_d^2 + C(a_1)\partial_d + C(a_0))^\partial =
\partial_d^2 + C(a_1 - d(a_0)/a_0)\partial_d + C(d(a_1) + a_0 - a_1\, d(a_0)/a_0)$. -/
theorem derivCompanionOp_order_two (d : Derivation k K K) (a₁ : K) {a₀ : K} (ha₀ : a₀ ≠ 0) :
    derivCompanionOp d (monicSecondOrderOp d a₁ a₀) =
      monicSecondOrderOp d (a₁ - d a₀ / a₀) (d a₁ + a₀ - a₁ * (d a₀ / a₀)) := by
  have hc0 : TauCeti.OreExtension.coeff (monicSecondOrderOp d a₁ a₀) 0 = a₀ := by
    rw [← applyOp_at_one, applyOp_monicSecondOrderOp, d.map_one_eq_zero, map_zero, mul_zero,
      mul_one, add_zero, zero_add]
  have ha₀' : TauCeti.OreExtension.coeff (monicSecondOrderOp d a₁ a₀) 0 ≠ 0 := by rwa [hc0]
  symm
  apply derivCompanionOp_unique d ha₀'
  rw [hc0, monicSecondOrderOp_def, monicSecondOrderOp_def]
  calc
    (derivOp d ^ 2 + constOp d (a₁ - d a₀ / a₀) * derivOp d +
          constOp d (d a₁ + a₀ - a₁ * (d a₀ / a₀))) * derivOp d =
        derivOp d ^ 2 * derivOp d + constOp d a₁ * derivOp d * derivOp d -
          constOp d (d a₀ / a₀) * derivOp d * derivOp d +
          constOp d (d a₁) * derivOp d + constOp d a₀ * derivOp d -
          constOp d (a₁ * (d a₀ / a₀)) * derivOp d := by
      rw [map_sub, map_sub, map_add]
      noncomm_ring
    _ = derivOp d * (derivOp d ^ 2 + constOp d a₁ * derivOp d + constOp d a₀) -
          constOp d (d a₀ / a₀) * (derivOp d ^ 2 + constOp d a₁ * derivOp d + constOp d a₀) := by
      have hm1 : derivOp d * (constOp d a₁ * derivOp d) =
          constOp d a₁ * derivOp d * derivOp d + constOp d (d a₁) * derivOp d := by
        rw [← mul_assoc, derivOp_mul_constOp, add_mul]
      have hm2 : derivOp d * constOp d a₀ =
          constOp d a₀ * derivOp d + constOp d (d a₀ / a₀ * a₀) := by
        rw [derivOp_mul_constOp, div_mul_cancel₀ _ ha₀]
      rw [mul_add, mul_add, mul_add, mul_add, hm1, hm2, ← mul_assoc (constOp d (d a₀ / a₀)),
        ← map_mul, ← map_mul, mul_comm (d a₀ / a₀) a₁]
      noncomm_ring

/-- Intertwining property of $A^\partial$: in any differential algebra extension $(S, \delta)$ of
$(K, d)$, if $A_0 \ne 0$ and $A(y) = 0$, then $A^\partial(\delta y) = 0$. -/
theorem evalOpHom_derivCompanionOp_deriv {S : Type*} [CommRing S] [Algebra k S]
    {d : Derivation k K K} {δ : Derivation k S S} {f : K →+* S}
    (hf : ∀ r : K, f (d r) = δ (f r)) {A : LinearDiffOp d}
    (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0) {y : S}
    (hy : evalOpHom hf A y = 0) :
    evalOpHom hf (derivCompanionOp d A) (δ y) = 0 := by
  calc
    evalOpHom hf (derivCompanionOp d A) (δ y) =
        evalOpHom hf (derivCompanionOp d A * derivOp d) y := by
      rw [evalOpHom_mul_apply, evalOpHom_derivOp_apply]
    _ = evalOpHom hf
          (derivOp d * A -
            constOp d (d (TauCeti.OreExtension.coeff A 0) / TauCeti.OreExtension.coeff A 0) * A)
          y := by
      rw [derivCompanionOp_mul_derivOp d ha₀]
    _ = 0 := by
      rw [map_sub, LinearMap.sub_apply, evalOpHom_mul_apply, evalOpHom_mul_apply, hy, map_zero,
        map_zero, sub_self]

/-- Injectivity of $\delta$ on $\ker_S A$: over an integral domain $S$ extending $K$ via an
injective intertwining homomorphism $f : K \to+* S$, if $A_0 \ne 0$ and every $\delta$-constant in
$\ker_S A$ lies in $f(K)$ (in particular when $\ker(\delta) \subseteq f(K)$), then
$y \mapsto \delta y$ has trivial kernel on $\ker_S A$. -/
theorem deriv_injective_on_ker_of_coeff_zero_ne_zero {S : Type*} [CommRing S] [IsDomain S]
    [Algebra k S] {d : Derivation k K K} {δ : Derivation k S S} {f : K →+* S}
    (hf : ∀ r : K, f (d r) = δ (f r))
    (hconst : ∀ y : S, δ y = 0 → y ∈ Set.range f)
    {A : LinearDiffOp d} (ha₀ : TauCeti.OreExtension.coeff A 0 ≠ 0)
    {y : S} (hy : evalOpHom hf A y = 0) (hδy : δ y = 0) : y = 0 := by
  obtain ⟨c, rfl⟩ := hconst y hδy
  have hdc : d c = 0 := f.injective (by rw [hf c, hδy, map_zero])
  have hcomm_all : ∀ P : LinearDiffOp d, P * constOp d c = constOp d c * P := by
    have hpow : ∀ m : ℕ, derivOp d ^ m * constOp d c = constOp d c * derivOp d ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, mul_assoc, derivOp_mul_constOp, hdc, map_zero, add_zero, ← mul_assoc,
          ihm, mul_assoc]
    intro P
    induction P using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add n r p _ _ ih =>
      rw [add_mul, mul_add, ih]
      congr 1
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← constOp_apply, ← derivOp_def,
        mul_assoc, hpow n, ← mul_assoc, ← map_mul, mul_comm r c, map_mul, mul_assoc]
  have hc1 : evalOpHom hf A (f c * 1) = f c * evalOpHom hf A 1 := by
    calc
      evalOpHom hf A (f c * 1) = evalOpHom hf (A * constOp d c) 1 := by
        rw [evalOpHom_mul_apply, evalOpHom_constOp_apply]
      _ = evalOpHom hf (constOp d c * A) 1 := by rw [hcomm_all A]
      _ = f c * evalOpHom hf A 1 := by
        rw [evalOpHom_mul_apply, evalOpHom_constOp_apply]
  have hev1_all : ∀ P : LinearDiffOp d, evalOpHom hf P 1 = f (TauCeti.OreExtension.coeff P 0) := by
    have hit0 : ∀ m : ℕ, (⇑δ)^[m] (0 : S) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
    intro P
    induction P using TauCeti.OreExtension.induction_on with
    | zero => simp
    | add n r p _ _ ih =>
      rw [map_add, LinearMap.add_apply, ih, TauCeti.OreExtension.coeff_add,
        TauCeti.OreExtension.coeff_monomial, map_add, evalOpHom_monomial_apply]
      cases n with
      | zero => simp
      | succ m =>
        rw [Function.iterate_succ_apply, δ.map_one_eq_zero, hit0 m, mul_zero]
        simp
  rw [mul_one] at hc1
  rw [hc1, hev1_all A] at hy
  exact (mul_eq_zero.mp hy).resolve_right (fun h0 ↦ ha₀ (f.injective (h0.trans (map_zero f).symm)))

end CompanionOperator

end DifferentialOperator
