/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Thermodynamics.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Multicomponent Peng--Robinson Equation of State

This module realizes the multicomponent Peng--Robinson cubic equation of state (1976) on top of
the Helmholtz thermodynamic calculus in `PaperLib.Analysis.Calculus.Thermodynamics.Basic`:

1. **Pure-component and mixture parameters**: `PaperLib.Thermodynamics.Component`,
   `PaperLib.Thermodynamics.Mixture`, physical positivity predicates `IsPhysicalComponent` and
   `IsPhysicalMixture`, symmetric binary interaction parameters `bip`, zero-diagonal condition
   `HasZeroDiagBip`, and Kronecker delta BIP `kroneckerBip` (together with
   `totalAttraction_kroneckerBip_pure_eq_zero`).
2. **State functions**: covolumes $b_i$, Soave–Peng–Robinson attraction functions $a_i(T)$,
   $a_{ij}(T)$, $a(T)$, polynomial ideal-gas isobaric heat capacity $c_{p,i}^{\mathrm{ig}}(T)$,
   pressure $P^{\mathrm{EOS}}$, internal energy $U^{\mathrm{EOS}}$, entropy $S^{\mathrm{EOS}}$, and
   Helmholtz free energy $A^{\mathrm{EOS}} = U^{\mathrm{EOS}} - T S^{\mathrm{EOS}}$.
3. **Analytic regularity, extensivity, and thermodynamic consistency**: on the open physical
   domain $\Omega_{\mathrm{PR}}$, all logarithmic arguments and cubic denominators are strictly
   positive, the ideal-gas heat-capacity integral evaluates in elementary closed form,
   $A^{\mathrm{EOS}}$ is $C^\infty$ and extensive of degree $1$, and the derived observables
   recover $S(A^{\mathrm{EOS}}) = S^{\mathrm{EOS}}$, $P(A^{\mathrm{EOS}}) = P^{\mathrm{EOS}}$,
   and $U(A^{\mathrm{EOS}}) = U^{\mathrm{EOS}}$ identically.
4. **Non-vacuity**: general non-vacuity of `physicalDomain`
   (`physicalDomain_nonempty_of_alphaRoot_pos`, `physicalDomain_nonempty_of_one`), together with
   the canonical pure carbon dioxide witness (`pureCO2Mixture`).

## Main declarations

* `PaperLib.Thermodynamics.Component`, `PaperLib.Thermodynamics.IsPhysicalComponent`,
  `PaperLib.Thermodynamics.Mixture`,
  `PaperLib.Thermodynamics.IsPhysicalMixture`, `PaperLib.Thermodynamics.HasZeroDiagBip`,
  `PaperLib.Thermodynamics.kroneckerBip`.
* `PaperLib.Thermodynamics.totalMoles`, `PaperLib.Thermodynamics.moleFraction`,
  `PaperLib.Thermodynamics.covolumeCoeff`,
  `PaperLib.Thermodynamics.totalCovolume`, `PaperLib.Thermodynamics.mixCovolume`,
  `PaperLib.Thermodynamics.acentricSlope`,
  `PaperLib.Thermodynamics.critAttractionCoeff`, `PaperLib.Thermodynamics.alphaRoot`,
  `PaperLib.Thermodynamics.pureAttraction`,
  `PaperLib.Thermodynamics.pairAttraction`, `PaperLib.Thermodynamics.mixAttraction`,
  `PaperLib.Thermodynamics.totalAttraction`.
* `PaperLib.Thermodynamics.idealGasCp`, `PaperLib.Thermodynamics.idealGasEnthalpyDiff`,
  `PaperLib.Thermodynamics.idealGasEntropyIntegral`, `PaperLib.Thermodynamics.prPress`,
  `PaperLib.Thermodynamics.prEnergy`,
  `PaperLib.Thermodynamics.prEntropy`, `PaperLib.Thermodynamics.prHelmholtz`,
  `PaperLib.Thermodynamics.physicalDomain`.
* `PaperLib.Thermodynamics.isOpen_physicalDomain`,
  `PaperLib.Thermodynamics.physicalDomain_nonempty_of_alphaRoot_pos`,
  `PaperLib.Thermodynamics.physicalDomain_nonempty_of_one`,
  `PaperLib.Thermodynamics.idealGasEntropyIntegral_eq`,
  `PaperLib.Thermodynamics.contDiffOn_prHelmholtz`,
  `PaperLib.Thermodynamics.isExtensivePotentialOn_prHelmholtz`,
  `PaperLib.Thermodynamics.entropy_prHelmholtz`, `PaperLib.Thermodynamics.pressure_prHelmholtz`,
  `PaperLib.Thermodynamics.internalEnergy_prHelmholtz`, `PaperLib.Thermodynamics.pureCO2Mixture`,
  `PaperLib.Thermodynamics.physicalDomain_pureCO2Mixture_nonempty`,
  `PaperLib.Thermodynamics.totalAttraction_kroneckerBip_pure_eq_zero`.
-/

public section

open Filter Function Set
open scoped ContDiff Interval Topology

namespace PaperLib.Thermodynamics

section Parameters

/-- Pure-component physical and ideal-gas heat-capacity parameters for the Peng--Robinson EOS. -/
@[ext]
structure Component where
  /-- Critical temperature $T_{\mathrm{crit},i}$ in kelvins. -/
  critTemp : ℝ
  /-- Critical pressure $P_{\mathrm{crit},i}$ in pascals. -/
  critPress : ℝ
  /-- Acentric factor $\omega_i$ (dimensionless). -/
  acentric : ℝ
  /-- Polynomial ideal-gas heat-capacity coefficients $(\alpha_{i,0},\dots,\alpha_{i,3})$. -/
  cpCoeffs : Fin 4 → ℝ

/-- A component has physical critical parameters when $T_{\mathrm{crit}} > 0$ and
$P_{\mathrm{crit}} > 0$. -/
def IsPhysicalComponent (c : Component) : Prop :=
  0 < c.critTemp ∧ 0 < c.critPress

/-- Definitional unfolding for `PaperLib.Thermodynamics.IsPhysicalComponent`. -/
theorem isPhysicalComponent_iff (c : Component) :
    IsPhysicalComponent c ↔ 0 < c.critTemp ∧ 0 < c.critPress := by
  exact Iff.rfl

/-- Parameter bundle for an $n$-component Peng--Robinson fluid mixture. -/
@[ext]
structure Mixture (n : ℕ) where
  /-- Pure-component parameter records for the $n$ species. -/
  comp : Fin n → Component
  /-- Symmetric matrix of binary interaction parameters $k_{ij}$. -/
  bip : Fin n → Fin n → ℝ
  /-- Universal gas constant $R$. -/
  gasConst : ℝ
  /-- Reference temperature $T_0$. -/
  refTemp : ℝ
  /-- Reference pressure $P_0$. -/
  refPress : ℝ
  /-- Reference molar internal energy $u_0$. -/
  refEnergy : ℝ

/-- Physical positivity and BIP symmetry hypotheses for a Peng--Robinson mixture.

The standard zero-diagonal normalization $k_{ii} = 0$ is kept separate in
`PaperLib.Thermodynamics.HasZeroDiagBip` because smoothness, extensivity, and thermodynamic
consistency of the Peng--Robinson Helmholtz potential hold for any symmetric BIP matrix. -/
def IsPhysicalMixture {n : ℕ} (M : Mixture n) : Prop :=
  (∀ i, IsPhysicalComponent (M.comp i)) ∧
    (∀ i j, M.bip i j = M.bip j i) ∧
    0 < M.gasConst ∧ 0 < M.refTemp ∧ 0 < M.refPress

/-- Definitional unfolding for `PaperLib.Thermodynamics.IsPhysicalMixture`. -/
theorem isPhysicalMixture_iff {n : ℕ} (M : Mixture n) :
    IsPhysicalMixture M ↔
      (∀ i, IsPhysicalComponent (M.comp i)) ∧
        (∀ i j, M.bip i j = M.bip j i) ∧
        0 < M.gasConst ∧ 0 < M.refTemp ∧ 0 < M.refPress := by
  exact Iff.rfl

/-- Zero-diagonal binary interaction condition $k_{ii} = 0$ ensuring $a_{ii} = a_i$.
Kept separate from `PaperLib.Thermodynamics.IsPhysicalMixture` so that the calculus and
thermodynamic-consistency theorems apply to arbitrary symmetric BIP matrices. -/
def HasZeroDiagBip {n : ℕ} (M : Mixture n) : Prop :=
  ∀ i : Fin n, M.bip i i = 0

/-- Definitional unfolding for `PaperLib.Thermodynamics.HasZeroDiagBip`. -/
theorem hasZeroDiagBip_iff {n : ℕ} (M : Mixture n) :
    HasZeroDiagBip M ↔ ∀ i : Fin n, M.bip i i = 0 := by
  exact Iff.rfl

/-- Kronecker-delta binary interaction matrix $\delta_{ij}$. -/
def kroneckerBip (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i j ↦ if i = j then 1 else 0

/-- Definitional unfolding for `PaperLib.Thermodynamics.kroneckerBip`. -/
@[simp]
theorem kroneckerBip_apply (n : ℕ) (i j : Fin n) :
    kroneckerBip n i j = if i = j then 1 else 0 := by rfl

end Parameters

section StateFunctions

/-- Total number of moles $N = \sum_{i=1}^n N_i$. -/
def totalMoles {n : ℕ} (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, N i

/-- Definitional unfolding for `PaperLib.Thermodynamics.totalMoles`. -/
theorem totalMoles_def {n : ℕ} (N : Fin n → ℝ) :
    totalMoles N = ∑ i : Fin n, N i := by rfl

/-- Mole fraction $x_i = N_i / \sum_j N_j$. -/
noncomputable def moleFraction {n : ℕ} (N : Fin n → ℝ) (i : Fin n) : ℝ :=
  N i / totalMoles N

/-- Definitional unfolding for `PaperLib.Thermodynamics.moleFraction`. -/
theorem moleFraction_def {n : ℕ} (N : Fin n → ℝ) (i : Fin n) :
    moleFraction N i = N i / totalMoles N := by rfl

/-- Scaling invariance of mole fractions for nonzero scalars $c \neq 0$. -/
@[simp]
theorem moleFraction_smul {n : ℕ} (N : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (i : Fin n) :
    moleFraction (c • N) i = moleFraction N i := by
  simp only [moleFraction_def, totalMoles_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left (N i) (∑ j : Fin n, N j) hc

/-- Pure-component covolume parameter $b_i = 0.0778\, R\, T_{\mathrm{crit},i} /
P_{\mathrm{crit},i}$. -/
noncomputable def covolumeCoeff (c : Component) (R : ℝ) : ℝ :=
  0.0778 * (R * c.critTemp / c.critPress)

/-- Definitional unfolding for `PaperLib.Thermodynamics.covolumeCoeff`. -/
theorem covolumeCoeff_def (c : Component) (R : ℝ) :
    covolumeCoeff c R = 0.0778 * (R * c.critTemp / c.critPress) := by rfl

/-- Total mixture covolume $B(\mathbf{N}) = \sum_{i=1}^n N_i b_i$. -/
noncomputable def totalCovolume {n : ℕ} (M : Mixture n) (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, N i * covolumeCoeff (M.comp i) M.gasConst

/-- Definitional unfolding for `PaperLib.Thermodynamics.totalCovolume`. -/
theorem totalCovolume_def {n : ℕ} (M : Mixture n) (N : Fin n → ℝ) :
    totalCovolume M N = ∑ i : Fin n, N i * covolumeCoeff (M.comp i) M.gasConst := by rfl

/-- Mixture molar covolume $b(\mathbf{x}) = \sum_{i=1}^n x_i b_i$. -/
noncomputable def mixCovolume {n : ℕ} (M : Mixture n) (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, moleFraction N i * covolumeCoeff (M.comp i) M.gasConst

/-- Definitional unfolding for `PaperLib.Thermodynamics.mixCovolume`. -/
theorem mixCovolume_def {n : ℕ} (M : Mixture n) (N : Fin n → ℝ) :
    mixCovolume M N = ∑ i : Fin n, moleFraction N i * covolumeCoeff (M.comp i) M.gasConst := by rfl

/-- Soave--Robinson acentric slope $m(\omega)$. -/
noncomputable def acentricSlope (omega : ℝ) : ℝ :=
  if omega < 0.5 then 0.37464 + 1.54226 * omega - 0.26992 * omega ^ 2
  else 0.3796 + 1.485 * omega - 0.1644 * omega ^ 2 + 0.01667 * omega ^ 3

/-- Definitional unfolding for `PaperLib.Thermodynamics.acentricSlope`. -/
theorem acentricSlope_def (omega : ℝ) :
    acentricSlope omega =
      if omega < 0.5 then 0.37464 + 1.54226 * omega - 0.26992 * omega ^ 2
      else 0.3796 + 1.485 * omega - 0.1644 * omega ^ 2 + 0.01667 * omega ^ 3 := by rfl

/-- Critical attraction coefficient
$a_{\mathrm{c},i} = 0.45724\, R^2 T_{\mathrm{crit},i}^2 / P_{\mathrm{crit},i}$. -/
noncomputable def critAttractionCoeff (c : Component) (R : ℝ) : ℝ :=
  0.45724 * (R ^ 2 * c.critTemp ^ 2 / c.critPress)

/-- Definitional unfolding for `PaperLib.Thermodynamics.critAttractionCoeff`. -/
theorem critAttractionCoeff_def (c : Component) (R : ℝ) :
    critAttractionCoeff c R = 0.45724 * (R ^ 2 * c.critTemp ^ 2 / c.critPress) := by rfl

/-- Square-root temperature dependence $\alpha_i^{1/2}(T) = 1 + m_i (1 - \sqrt{T / T_{c,i}})$. -/
noncomputable def alphaRoot (c : Component) (T : ℝ) : ℝ :=
  1 + acentricSlope c.acentric * (1 - Real.sqrt (T / c.critTemp))

/-- Definitional unfolding for `PaperLib.Thermodynamics.alphaRoot`. -/
theorem alphaRoot_def (c : Component) (T : ℝ) :
    alphaRoot c T = 1 + acentricSlope c.acentric * (1 - Real.sqrt (T / c.critTemp)) := by rfl

/-- Pure-component attraction parameter $a_i(T) = a_{\mathrm{c},i}\, \alpha_i(T)$. -/
noncomputable def pureAttraction (c : Component) (R T : ℝ) : ℝ :=
  critAttractionCoeff c R * alphaRoot c T ^ 2

/-- Definitional unfolding for `PaperLib.Thermodynamics.pureAttraction`. -/
theorem pureAttraction_def (c : Component) (R T : ℝ) :
    pureAttraction c R T = critAttractionCoeff c R * alphaRoot c T ^ 2 := by rfl

/-- Cross-attraction parameter $a_{ij}(T) = (1 - k_{ij})\sqrt{a_i(T)\,a_j(T)}$. -/
noncomputable def pairAttraction {n : ℕ} (M : Mixture n) (T : ℝ) (i j : Fin n) : ℝ :=
  (1 - M.bip i j) *
    Real.sqrt (pureAttraction (M.comp i) M.gasConst T * pureAttraction (M.comp j) M.gasConst T)

/-- Definitional unfolding for `PaperLib.Thermodynamics.pairAttraction`. -/
theorem pairAttraction_def {n : ℕ} (M : Mixture n) (T : ℝ) (i j : Fin n) :
    pairAttraction M T i j =
      (1 - M.bip i j) * Real.sqrt
        (pureAttraction (M.comp i) M.gasConst T * pureAttraction (M.comp j) M.gasConst T) := by rfl

/-- Molar mixing attraction parameter $a(T, \mathbf{N}) = \sum_{i,j} x_i x_j a_{ij}(T)$. -/
noncomputable def mixAttraction {n : ℕ} (M : Mixture n) (T : ℝ) (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, moleFraction N i * moleFraction N j * pairAttraction M T i j

/-- Definitional unfolding for `PaperLib.Thermodynamics.mixAttraction`. -/
theorem mixAttraction_def {n : ℕ} (M : Mixture n) (T : ℝ) (N : Fin n → ℝ) :
    mixAttraction M T N =
      ∑ i : Fin n, ∑ j : Fin n, moleFraction N i * moleFraction N j * pairAttraction M T i j := by
  rfl

/-- Total mixture attraction $A_{\mathrm{mix}}(T, \mathbf{N}) = \sum_{i,j} N_i N_j a_{ij}(T)$. -/
noncomputable def totalAttraction {n : ℕ} (M : Mixture n) (T : ℝ) (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, N i * N j * pairAttraction M T i j

/-- Definitional unfolding for `PaperLib.Thermodynamics.totalAttraction`. -/
theorem totalAttraction_def {n : ℕ} (M : Mixture n) (T : ℝ) (N : Fin n → ℝ) :
    totalAttraction M T N = ∑ i : Fin n, ∑ j : Fin n, N i * N j * pairAttraction M T i j := by rfl

/-- Polynomial ideal-gas heat capacity $c_{p,i}^{\mathrm{ig}}(T) = \sum_{k=0}^3 \alpha_{ik} T^k$. -/
def idealGasCp (c : Component) (T : ℝ) : ℝ :=
  ∑ k : Fin 4, c.cpCoeffs k * T ^ k.val

/-- Definitional unfolding for `PaperLib.Thermodynamics.idealGasCp`. -/
theorem idealGasCp_def (c : Component) (T : ℝ) :
    idealGasCp c T = ∑ k : Fin 4, c.cpCoeffs k * T ^ k.val := by rfl

/-- Ideal-gas enthalpy integral $\sum_{k=0}^3 \alpha_{ik} (T^{k+1} - T_0^{k+1}) / (k + 1)$. -/
noncomputable def idealGasEnthalpyDiff (c : Component) (T₀ T : ℝ) : ℝ :=
  ∑ k : Fin 4, c.cpCoeffs k * (T ^ (k.val + 1) - T₀ ^ (k.val + 1)) / (k.val + 1 : ℝ)

/-- Definitional unfolding for `PaperLib.Thermodynamics.idealGasEnthalpyDiff`. -/
theorem idealGasEnthalpyDiff_def (c : Component) (T₀ T : ℝ) :
    idealGasEnthalpyDiff c T₀ T =
      ∑ k : Fin 4, c.cpCoeffs k * (T ^ (k.val + 1) - T₀ ^ (k.val + 1)) / (k.val + 1 : ℝ) := by rfl

/-- Ideal-gas entropy integral $\int_{T_0}^T \frac{c_{p,i}^{\mathrm{ig}}(\xi)}{\xi}\,d\xi$. -/
noncomputable def idealGasEntropyIntegral (c : Component) (T₀ T : ℝ) : ℝ :=
  ∫ ξ in T₀..T, idealGasCp c ξ / ξ

/-- Definitional unfolding for `PaperLib.Thermodynamics.idealGasEntropyIntegral`. -/
theorem idealGasEntropyIntegral_def (c : Component) (T₀ T : ℝ) :
    idealGasEntropyIntegral c T₀ T = ∫ ξ in T₀..T, idealGasCp c ξ / ξ := by rfl

/-- Peng--Robinson pressure $P^{\mathrm{EOS}}(T, V, \mathbf{N})$. -/
noncomputable def prPress {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  totalMoles N * M.gasConst * T / (V - totalMoles N * mixCovolume M N) -
    mixAttraction M T N * totalMoles N ^ 2 /
      (V ^ 2 + 2 * mixCovolume M N * totalMoles N * V -
        totalMoles N ^ 2 * mixCovolume M N ^ 2)

/-- Definitional unfolding for `PaperLib.Thermodynamics.prPress`. -/
theorem prPress_def {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) :
    prPress M T V N =
      totalMoles N * M.gasConst * T / (V - totalMoles N * mixCovolume M N) -
        mixAttraction M T N * totalMoles N ^ 2 /
          (V ^ 2 + 2 * mixCovolume M N * totalMoles N * V -
            totalMoles N ^ 2 * mixCovolume M N ^ 2) := by rfl

/-- Peng--Robinson internal energy $U^{\mathrm{EOS}}(T, V, \mathbf{N})$. -/
noncomputable def prEnergy {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  totalMoles N * (T * deriv (fun t ↦ mixAttraction M t N) T - mixAttraction M T N) /
        (2 * Real.sqrt 2 * mixCovolume M N) *
      Real.log |(V + (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N) /
        (V + (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N)| -
    totalMoles N * M.gasConst * (T - M.refTemp) +
    ∑ i : Fin n, N i * idealGasEnthalpyDiff (M.comp i) M.refTemp T +
    totalMoles N * M.refEnergy

/-- Definitional unfolding for `PaperLib.Thermodynamics.prEnergy`. -/
theorem prEnergy_def {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) :
    prEnergy M T V N =
      totalMoles N * (T * deriv (fun t ↦ mixAttraction M t N) T - mixAttraction M T N) /
            (2 * Real.sqrt 2 * mixCovolume M N) *
          Real.log |(V + (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N) /
            (V + (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N)| -
        totalMoles N * M.gasConst * (T - M.refTemp) +
        ∑ i : Fin n, N i * idealGasEnthalpyDiff (M.comp i) M.refTemp T +
        totalMoles N * M.refEnergy := by rfl

/-- Peng--Robinson entropy $S^{\mathrm{EOS}}(T, V, \mathbf{N})$. -/
noncomputable def prEntropy {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  totalMoles N * M.gasConst * Real.log |(V - mixCovolume M N * totalMoles N) / V| +
    totalMoles N * deriv (fun t ↦ mixAttraction M t N) T /
        (2 * Real.sqrt 2 * mixCovolume M N) *
      Real.log |(V + (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N) /
        (V + (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N)| +
    M.gasConst * ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * T)) +
    ∑ i : Fin n, N i * idealGasEntropyIntegral (M.comp i) M.refTemp T

/-- Definitional unfolding for `PaperLib.Thermodynamics.prEntropy`. -/
theorem prEntropy_def {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) :
    prEntropy M T V N =
      totalMoles N * M.gasConst * Real.log |(V - mixCovolume M N * totalMoles N) / V| +
        totalMoles N * deriv (fun t ↦ mixAttraction M t N) T /
            (2 * Real.sqrt 2 * mixCovolume M N) *
          Real.log |(V + (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N) /
            (V + (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N)| +
        M.gasConst * ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * T)) +
        ∑ i : Fin n, N i * idealGasEntropyIntegral (M.comp i) M.refTemp T := by rfl

/-- Peng--Robinson Helmholtz free-energy potential
$A^{\mathrm{EOS}}(T, V, \mathbf{N}) = U^{\mathrm{EOS}}(T, V, \mathbf{N}) -
T\,S^{\mathrm{EOS}}(T, V, \mathbf{N})$. -/
noncomputable def prHelmholtz {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  prEnergy M T V N - T * prEntropy M T V N

/-- Definitional unfolding for `PaperLib.Thermodynamics.prHelmholtz`. -/
theorem prHelmholtz_def {n : ℕ} (M : Mixture n) (T V : ℝ) (N : Fin n → ℝ) :
    prHelmholtz M T V N = prEnergy M T V N - T * prEntropy M T V N := by rfl

/-- Physical single-phase domain $\Omega_{\mathrm{PR}} \subseteq \mathbb{R} \times \mathbb{R}
\times (\mathrm{Fin}\, n \to \mathbb{R})$ where $T > 0$, all $\alpha_i^{1/2}(T) > 0$,
$V > \sum_i N_i b_i$, and every mole number $N_i > 0$. -/
def physicalDomain {n : ℕ} (M : Mixture n) : Set (ℝ × ℝ × (Fin n → ℝ)) :=
  {z | 0 < z.1 ∧ (∀ i, 0 < alphaRoot (M.comp i) z.1) ∧
    totalCovolume M z.2.2 < z.2.1 ∧ ∀ i, 0 < z.2.2 i}

/-- Membership characterization for `PaperLib.Thermodynamics.physicalDomain`. -/
@[simp]
theorem mem_physicalDomain {n : ℕ} {M : Mixture n} {T V : ℝ} {N : Fin n → ℝ} :
    (T, V, N) ∈ physicalDomain M ↔
      0 < T ∧ (∀ i, 0 < alphaRoot (M.comp i) T) ∧ totalCovolume M N < V ∧ ∀ i, 0 < N i := by
  exact Iff.rfl

/-- Using the Kronecker delta `kroneckerBip n` as binary interaction parameters collapses the
attraction parameter $a(T) \equiv 0$ identically on every single-component mixture. -/
theorem totalAttraction_kroneckerBip_pure_eq_zero {n : ℕ} (M : Mixture n) (hn : n = 1)
    (hbip : M.bip = kroneckerBip n) (T : ℝ) (N : Fin n → ℝ) :
    totalAttraction M T N = 0 := by
  subst hn
  simp [totalAttraction_def, pairAttraction_def, hbip]

/-- Kronecker-delta binary interaction parameters collapse `mixAttraction` to `0` on pure fluids.
-/
theorem mixAttraction_kroneckerBip_pure_eq_zero {n : ℕ} (M : Mixture n) (hn : n = 1)
    (hbip : M.bip = kroneckerBip n) (T : ℝ) (N : Fin n → ℝ) :
    mixAttraction M T N = 0 := by
  subst hn
  simp [mixAttraction_def, pairAttraction_def, hbip]

end StateFunctions

section ClosedFormAndCalculus

private theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- `PaperLib.Thermodynamics.physicalDomain` is an open subset of state space. -/
theorem isOpen_physicalDomain {n : ℕ} (M : Mixture n) : IsOpen (physicalDomain M) := by
  have hT : IsOpen {z : ℝ × ℝ × (Fin n → ℝ) | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have hα : IsOpen {z : ℝ × ℝ × (Fin n → ℝ) | ∀ i, 0 < alphaRoot (M.comp i) z.1} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    refine continuous_const.add (continuous_const.mul (continuous_const.sub ?_))
    exact (continuous_fst.div_const _).sqrt
  have hB : IsOpen {z : ℝ × ℝ × (Fin n → ℝ) | totalCovolume M z.2.2 < z.2.1} := by
    refine isOpen_lt ?_ continuous_snd.fst
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd.snd).mul continuous_const
  have hN : IsOpen {z : ℝ × ℝ × (Fin n → ℝ) | ∀ i, 0 < z.2.2 i} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact (continuous_apply i).comp continuous_snd.snd
  exact hT.inter (hα.inter (hB.inter hN))

/-- If there exists a temperature $T > 0$ at which all square-root attraction factors
$\alpha_i^{1/2}(T)$ are strictly positive, then `PaperLib.Thermodynamics.physicalDomain` is
nonempty. -/
theorem physicalDomain_nonempty_of_alphaRoot_pos {n : ℕ} (M : Mixture n) {T : ℝ} (hT : 0 < T)
    (hα : ∀ i, 0 < alphaRoot (M.comp i) T) :
    (physicalDomain M).Nonempty := by
  refine ⟨(T, totalCovolume M (fun _ ↦ 1) + 1, fun _ ↦ 1), hT, hα, ?_, fun _ ↦ zero_lt_one⟩
  linarith

/-- Every single-component physical Peng--Robinson mixture has a nonempty
`PaperLib.Thermodynamics.physicalDomain`, realized at the critical temperature
$T = T_{\mathrm{crit},0}$ where $\alpha_0^{1/2}(T) = 1 > 0$. -/
theorem physicalDomain_nonempty_of_one {M : Mixture 1} (hM : IsPhysicalMixture M) :
    (physicalDomain M).Nonempty := by
  have hTc : 0 < (M.comp 0).critTemp := (hM.1 0).1
  refine physicalDomain_nonempty_of_alphaRoot_pos M hTc fun i ↦ ?_
  rw [Subsingleton.elim i 0, alphaRoot_def, div_self hTc.ne', Real.sqrt_one,
    sub_self, mul_zero, add_zero]
  exact zero_lt_one

/-- Elementary closed form of the ideal-gas heat-capacity integral $\int_{T_0}^T
\frac{c_{p,i}^{\mathrm{ig}}(\xi)}{\xi}\,d\xi$. -/
private noncomputable def idealGasEntropyClosed (c : Component) (T₀ T : ℝ) : ℝ :=
  c.cpCoeffs 0 * Real.log (T / T₀) + c.cpCoeffs 1 * (T - T₀) +
    c.cpCoeffs 2 * (T ^ 2 - T₀ ^ 2) / 2 + c.cpCoeffs 3 * (T ^ 3 - T₀ ^ 3) / 3

private theorem hasDerivAt_idealGasEntropyClosed (c : Component) {T₀ T : ℝ}
    (hT₀ : T₀ ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (idealGasEntropyClosed c T₀) (idealGasCp c T / T) T := by
  have h0 : HasDerivAt (fun t ↦ c.cpCoeffs 0 * Real.log (t / T₀)) (c.cpCoeffs 0 / T) T := by
    have hlog := ((hasDerivAt_id' T).div_const T₀).log (div_ne_zero hT hT₀)
    convert hlog.const_mul (c.cpCoeffs 0) using 1
    field_simp [hT₀, hT]
  have h1 : HasDerivAt (fun t ↦ c.cpCoeffs 1 * (t - T₀)) (c.cpCoeffs 1) T := by
    simpa using (((hasDerivAt_id' T).sub_const T₀).const_mul (c.cpCoeffs 1))
  have h2 : HasDerivAt (fun t ↦ c.cpCoeffs 2 * (t ^ 2 - T₀ ^ 2) / 2)
      (c.cpCoeffs 2 * T) T := by
    have hp := (((hasDerivAt_pow 2 T).sub_const (T₀ ^ 2)).const_mul (c.cpCoeffs 2)).div_const 2
    convert hp using 1
    simp; ring
  have h3 : HasDerivAt (fun t ↦ c.cpCoeffs 3 * (t ^ 3 - T₀ ^ 3) / 3)
      (c.cpCoeffs 3 * T ^ 2) T := by
    have hp := (((hasDerivAt_pow 3 T).sub_const (T₀ ^ 3)).const_mul (c.cpCoeffs 3)).div_const 3
    convert hp using 1
    simp; ring
  convert ((h0.fun_add h1).fun_add h2).fun_add h3 using 1
  · rfl
  · rw [idealGasCp_def, Fin.sum_univ_four]
    have h3 : (3 : Fin 4).val = 3 := by rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, pow_zero, pow_one, mul_one]
    field_simp [hT]

/-- For $T_0 > 0$ and $T > 0$, `idealGasEntropyIntegral c T₀ T` equals its elementary
logarithmic-polynomial closed form. -/
theorem idealGasEntropyIntegral_eq (c : Component) {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    idealGasEntropyIntegral c T₀ T =
      c.cpCoeffs 0 * Real.log (T / T₀) + c.cpCoeffs 1 * (T - T₀) +
        c.cpCoeffs 2 * (T ^ 2 - T₀ ^ 2) / 2 + c.cpCoeffs 3 * (T ^ 3 - T₀ ^ 3) / 3 := by
  have hne : ∀ x ∈ [[T₀, T]], x ≠ 0 := fun x hx h0 ↦
    notMem_uIcc_of_lt hT₀ hT (h0 ▸ hx)
  have hderiv : ∀ x ∈ [[T₀, T]],
      HasDerivAt (idealGasEntropyClosed c T₀) (idealGasCp c x / x) x :=
    fun x hx ↦ hasDerivAt_idealGasEntropyClosed c hT₀.ne' (hne x hx)
  have hcpCont : Continuous (idealGasCp c) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow k.val)
  have hint : IntervalIntegrable (fun ξ ↦ idealGasCp c ξ / ξ) MeasureTheory.volume T₀ T :=
    (hcpCont.continuousOn.div continuousOn_id hne).intervalIntegrable
  rw [idealGasEntropyIntegral_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hzero : idealGasEntropyClosed c T₀ T₀ = 0 := by
    simp [idealGasEntropyClosed, div_self hT₀.ne']
  rw [hzero, sub_zero]
  rfl

private theorem hasDerivAt_idealGasEnthalpyDiff (c : Component) (T₀ T : ℝ) :
    HasDerivAt (idealGasEnthalpyDiff c T₀) (idealGasCp c T) T := by
  have hsum : HasDerivAt
      (fun t ↦ ∑ k : Fin 4, c.cpCoeffs k * (t ^ (k.val + 1) - T₀ ^ (k.val + 1)) / (k.val + 1 : ℝ))
      (∑ k : Fin 4, c.cpCoeffs k * (((k.val + 1 : ℕ) : ℝ) * T ^ k.val) / (k.val + 1 : ℝ)) T := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_pow (k.val + 1) T).sub_const _).const_mul _).div_const _
  convert hsum using 1
  · rfl
  · rw [idealGasCp_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k.val + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk]

private theorem totalMoles_pos {n : ℕ} (hn : 0 < n) {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) :
    0 < totalMoles N :=
  Finset.sum_pos (fun i _ ↦ hN i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem covolumeCoeff_pos {c : Component} (hc : IsPhysicalComponent c)
    {R : ℝ} (hR : 0 < R) : 0 < covolumeCoeff c R := by
  rw [covolumeCoeff_def]
  have ⟨hTc, hPc⟩ := hc
  positivity

private theorem totalCovolume_pos {n : ℕ} {M : Mixture n} (hn : 0 < n) (hM : IsPhysicalMixture M)
    {N : Fin n → ℝ} (hN : ∀ i, 0 < N i) : 0 < totalCovolume M N :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hN i) (covolumeCoeff_pos (hM.1 i) hM.2.2.1))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem totalMoles_mul_mixCovolume {n : ℕ} (M : Mixture n) {N : Fin n → ℝ}
    (hN : totalMoles N ≠ 0) :
    totalMoles N * mixCovolume M N = totalCovolume M N := by
  rw [mixCovolume_def, totalCovolume_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [moleFraction_def]
  field_simp [hN]

private theorem totalMoles_sq_mul_mixAttraction {n : ℕ} (M : Mixture n) (T : ℝ) {N : Fin n → ℝ}
    (hN : totalMoles N ≠ 0) :
    totalMoles N ^ 2 * mixAttraction M T N = totalAttraction M T N := by
  rw [mixAttraction_def, totalAttraction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [moleFraction_def, moleFraction_def]
  field_simp [hN]

private theorem prVolTerms_pos {B V : ℝ} (hB : 0 < B) (hBV : B < V) :
    0 < V ∧ 0 < V - B ∧ 0 < V + (1 + Real.sqrt 2) * B ∧
      0 < V + (1 - Real.sqrt 2) * B ∧ 0 < V ^ 2 + 2 * B * V - B ^ 2 := by
  have hV : 0 < V := lt_trans hB hBV
  have hVmB : 0 < V - B := sub_pos.mpr hBV
  have hs2 : Real.sqrt 2 < 2 := sqrt_two_lt_two
  have hplus : 0 < V + (1 + Real.sqrt 2) * B := by positivity
  have hminus : 0 < V + (1 - Real.sqrt 2) * B := by
    have : 0 < (2 - Real.sqrt 2) * B := mul_pos (sub_pos.mpr hs2) hB
    linarith
  have hquad : 0 < V ^ 2 + 2 * B * V - B ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfact : (V + (1 + Real.sqrt 2) * B) * (V + (1 - Real.sqrt 2) * B) =
        V ^ 2 + 2 * B * V - B ^ 2 := by
      linear_combination -B ^ 2 * hsq
    rw [← hfact]
    exact mul_pos hplus hminus
  exact ⟨hV, hVmB, hplus, hminus, hquad⟩

/-- Mole-total rewrite of `PaperLib.Thermodynamics.prPress` on `physicalDomain`. -/
theorem prPress_eq_total {n : ℕ} {M : Mixture n} (hn : 0 < n) {T V : ℝ} {N : Fin n → ℝ}
    (hz : (T, V, N) ∈ physicalDomain M) :
    prPress M T V N =
      totalMoles N * M.gasConst * T / (V - totalCovolume M N) -
        totalAttraction M T N / (V ^ 2 + 2 * totalCovolume M N * V - totalCovolume M N ^ 2) := by
  have hNm : totalMoles N ≠ 0 := (totalMoles_pos hn hz.2.2.2).ne'
  have hB : totalMoles N * mixCovolume M N = totalCovolume M N :=
    totalMoles_mul_mixCovolume M hNm
  have hA : mixAttraction M T N * totalMoles N ^ 2 = totalAttraction M T N := by
    rw [mul_comm]; exact totalMoles_sq_mul_mixAttraction M T hNm
  rw [prPress_def, hB, hA]
  have hsq : totalMoles N ^ 2 * mixCovolume M N ^ 2 = totalCovolume M N ^ 2 := by
    rw [← hB]; ring
  have hmid : 2 * mixCovolume M N * totalMoles N * V = 2 * totalCovolume M N * V := by
    rw [← hB]; ring
  rw [hsq, hmid]

private noncomputable def smoothPairAttraction {n : ℕ} (M : Mixture n) (T : ℝ)
    (i j : Fin n) : ℝ :=
  (1 - M.bip i j) *
    Real.sqrt (critAttractionCoeff (M.comp i) M.gasConst *
      critAttractionCoeff (M.comp j) M.gasConst) *
    alphaRoot (M.comp i) T * alphaRoot (M.comp j) T

private noncomputable def smoothTotalAttraction {n : ℕ} (M : Mixture n) (T : ℝ)
    (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, N i * N j * smoothPairAttraction M T i j

private theorem pairAttraction_eq_smooth {n : ℕ} {M : Mixture n} (hM : IsPhysicalMixture M)
    {T : ℝ} (hα : ∀ i, 0 < alphaRoot (M.comp i) T) (i j : Fin n) :
    pairAttraction M T i j = smoothPairAttraction M T i j := by
  rw [pairAttraction_def, pureAttraction_def, pureAttraction_def, smoothPairAttraction]
  have hR : 0 < M.gasConst := hM.2.2.1
  have hci : 0 ≤ critAttractionCoeff (M.comp i) M.gasConst := by
    have ⟨hTci, hPci⟩ := hM.1 i
    rw [critAttractionCoeff_def]; positivity
  have hcj : 0 ≤ critAttractionCoeff (M.comp j) M.gasConst := by
    have ⟨hTcj, hPcj⟩ := hM.1 j
    rw [critAttractionCoeff_def]; positivity
  have harg : critAttractionCoeff (M.comp i) M.gasConst * alphaRoot (M.comp i) T ^ 2 *
      (critAttractionCoeff (M.comp j) M.gasConst * alphaRoot (M.comp j) T ^ 2) =
      (critAttractionCoeff (M.comp i) M.gasConst * critAttractionCoeff (M.comp j) M.gasConst) *
        (alphaRoot (M.comp i) T * alphaRoot (M.comp j) T) ^ 2 := by ring
  rw [harg, Real.sqrt_mul (mul_nonneg hci hcj), Real.sqrt_sq (mul_pos (hα i) (hα j)).le]
  ring

private theorem totalAttraction_eq_smooth {n : ℕ} {M : Mixture n} (hM : IsPhysicalMixture M)
    {T : ℝ} (hα : ∀ i, 0 < alphaRoot (M.comp i) T) (N : Fin n → ℝ) :
    totalAttraction M T N = smoothTotalAttraction M T N := by
  rw [totalAttraction_def, smoothTotalAttraction]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairAttraction_eq_smooth hM hα i j]

private noncomputable def prHelmholtzClosed {n : ℕ} (M : Mixture n) (T V : ℝ)
    (N : Fin n → ℝ) : ℝ :=
  -(smoothTotalAttraction M T N / (2 * Real.sqrt 2 * totalCovolume M N)) *
      Real.log ((V + (1 + Real.sqrt 2) * totalCovolume M N) /
        (V + (1 - Real.sqrt 2) * totalCovolume M N)) -
    totalMoles N * M.gasConst * (T - M.refTemp) +
    ∑ i : Fin n, N i * idealGasEnthalpyDiff (M.comp i) M.refTemp T +
    totalMoles N * M.refEnergy -
    T * (totalMoles N * M.gasConst * Real.log ((V - totalCovolume M N) / V) +
      M.gasConst * ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * T)) +
      ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp T)

private theorem pr_log_abs_rewrites {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) {T V : ℝ} {N : Fin n → ℝ}
    (hz : (T, V, N) ∈ physicalDomain M) :
    |(V + (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N) /
        (V + (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N)| =
      (V + (1 + Real.sqrt 2) * totalCovolume M N) /
        (V + (1 - Real.sqrt 2) * totalCovolume M N) ∧
    |(V - mixCovolume M N * totalMoles N) / V| = (V - totalCovolume M N) / V := by
  have hNm := (totalMoles_pos hn hz.2.2.2).ne'
  have hB := totalCovolume_pos hn hM hz.2.2.2
  have ⟨hV, hVmB, hplus, hminus, _⟩ := prVolTerms_pos hB hz.2.2.1
  have hmb := totalMoles_mul_mixCovolume M hNm
  refine ⟨?_, ?_⟩
  · have hm1 : (1 + Real.sqrt 2) * mixCovolume M N * totalMoles N =
        (1 + Real.sqrt 2) * totalCovolume M N := by rw [← hmb]; ring
    have hm2 : (1 - Real.sqrt 2) * mixCovolume M N * totalMoles N =
        (1 - Real.sqrt 2) * totalCovolume M N := by rw [← hmb]; ring
    rw [hm1, hm2, abs_of_pos (div_pos hplus hminus)]
  · rw [mul_comm (mixCovolume M N), hmb, abs_of_pos (div_pos hVmB hV)]

private theorem prHelmholtz_eq_closed {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) {T V : ℝ} {N : Fin n → ℝ}
    (hz : (T, V, N) ∈ physicalDomain M) :
    prHelmholtz M T V N = prHelmholtzClosed M T V N := by
  have ⟨hT, hα, _, hN⟩ := hz
  have hNm := totalMoles_pos hn hN
  have hB := totalCovolume_pos hn hM hN
  have hmb := totalMoles_mul_mixCovolume M hNm.ne'
  have hbmix : mixCovolume M N = totalCovolume M N / totalMoles N := by
    rw [← hmb]; field_simp [hNm.ne']
  have hamix : mixAttraction M T N = totalAttraction M T N / totalMoles N ^ 2 := by
    rw [← totalMoles_sq_mul_mixAttraction M T hNm.ne']; field_simp [hNm.ne']
  have ⟨habs1, habs2⟩ := pr_log_abs_rewrites hn hM hz
  have hint_eq : ∑ i : Fin n, N i * idealGasEntropyIntegral (M.comp i) M.refTemp T =
      ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp T :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [idealGasEntropyIntegral_eq (M.comp i) hM.2.2.2.1 hT, idealGasEntropyClosed]
  rw [prHelmholtz_def, prEnergy_def, prEntropy_def, habs1, habs2, hint_eq,
    prHelmholtzClosed, hbmix, hamix, totalAttraction_eq_smooth hM hα N]
  have hb0 : totalCovolume M N ≠ 0 := hB.ne'
  have hs0 : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans sqrt_two_gt_one).ne'
  field_simp [hNm.ne', hb0, hs0]
  ring

private theorem contDiffOn_smoothTotalAttraction {n : ℕ} {M : Mixture n}
    (hM : IsPhysicalMixture M) :
    ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ smoothTotalAttraction M z.1 z.2.2)
      (physicalDomain M) := by
  have hcdN : ∀ i, ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.2.2 i) (physicalDomain M) :=
    fun i ↦ contDiffOn_pi.mp contDiffOn_id.snd.snd i
  have hcdα : ∀ i, ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ alphaRoot (M.comp i) z.1)
      (physicalDomain M) := fun i ↦ by
    have hTc := (hM.1 i).1
    have hsqrt : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
        Real.sqrt (z.1 / (M.comp i).critTemp)) (physicalDomain M) :=
      (contDiffOn_id.fst.div_const _).sqrt fun _ hz ↦ (div_pos hz.1 hTc).ne'
    exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.sub hsqrt))
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact ((hcdN i).mul (hcdN j)).mul (((contDiffOn_const.mul (hcdα i)).mul (hcdα j)))

/-- Smoothness of the Peng--Robinson Helmholtz potential on $\Omega_{\mathrm{PR}}$. -/
theorem contDiffOn_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) :
    ContDiffOn ℝ ⊤ (uncurryPotential (prHelmholtz M)) (physicalDomain M) := by
  have ⟨_, _, hR, hT₀, hP₀⟩ := hM
  refine ContDiffOn.congr ?_ (fun z hz ↦ prHelmholtz_eq_closed hn hM hz)
  let Ω := physicalDomain M
  have hT : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.1) Ω := contDiffOn_id.fst
  have hV : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.2.1) Ω := contDiffOn_id.snd.fst
  have hN : ∀ i, ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.2.2 i) Ω :=
    fun i ↦ contDiffOn_pi.mp contDiffOn_id.snd.snd i
  have hNt : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ totalMoles z.2.2) Ω :=
    ContDiffOn.sum fun i _ ↦ hN i
  have hB : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ totalCovolume M z.2.2) Ω :=
    ContDiffOn.sum fun i _ ↦ (hN i).mul contDiffOn_const
  have hBne : ∀ z ∈ Ω, 2 * Real.sqrt 2 * totalCovolume M z.2.2 ≠ 0 := fun z hz ↦ by
    have := totalCovolume_pos hn hM hz.2.2.2; have := sqrt_two_gt_one; positivity
  have hVpos : ∀ z ∈ Ω, 0 < z.2.1 ∧ 0 < z.2.1 - totalCovolume M z.2.2 ∧
      0 < z.2.1 + (1 + Real.sqrt 2) * totalCovolume M z.2.2 ∧
      0 < z.2.1 + (1 - Real.sqrt 2) * totalCovolume M z.2.2 := fun z hz ↦ by
    have ⟨a, b, c, d, _⟩ := prVolTerms_pos (totalCovolume_pos hn hM hz.2.2.2) hz.2.2.1
    exact ⟨a, b, c, d⟩
  have hlogL : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      Real.log ((z.2.1 + (1 + Real.sqrt 2) * totalCovolume M z.2.2) /
        (z.2.1 + (1 - Real.sqrt 2) * totalCovolume M z.2.2))) Ω :=
    ((hV.add (contDiffOn_const.mul hB)).div (hV.add (contDiffOn_const.mul hB))
      fun z hz ↦ (hVpos z hz).2.2.2.ne').log
      fun z hz ↦ (div_pos (hVpos z hz).2.2.1 (hVpos z hz).2.2.2).ne'
  have hterm1 : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      -(smoothTotalAttraction M z.1 z.2.2 / (2 * Real.sqrt 2 * totalCovolume M z.2.2)) *
        Real.log ((z.2.1 + (1 + Real.sqrt 2) * totalCovolume M z.2.2) /
          (z.2.1 + (1 - Real.sqrt 2) * totalCovolume M z.2.2))) Ω :=
    ((contDiffOn_smoothTotalAttraction hM).div (contDiffOn_const.mul hB) hBne).neg.mul hlogL
  have hterm2 : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      totalMoles z.2.2 * M.gasConst * (z.1 - M.refTemp)) Ω :=
    (hNt.mul contDiffOn_const).mul (hT.sub contDiffOn_const)
  have hterm3 : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      ∑ i : Fin n, z.2.2 i * idealGasEnthalpyDiff (M.comp i) M.refTemp z.1) Ω :=
    ContDiffOn.sum fun i _ ↦ (hN i).mul
      (ContDiffOn.sum fun k _ ↦
        (contDiffOn_const.mul ((hT.pow _).sub contDiffOn_const)).div_const _)
  have hterm4 : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ totalMoles z.2.2 * M.refEnergy) Ω :=
    hNt.mul contDiffOn_const
  have hlogVol : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      Real.log ((z.2.1 - totalCovolume M z.2.2) / z.2.1)) Ω :=
    ((hV.sub hB).div hV fun z hz ↦ (hVpos z hz).1.ne').log
      fun z hz ↦ (div_pos (hVpos z hz).2.1 (hVpos z hz).1).ne'
  have hlogMol : ∀ i, ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      Real.log (z.2.1 * M.refPress / (z.2.2 i * M.gasConst * z.1))) Ω := fun i ↦ by
    refine ((hV.mul contDiffOn_const).div (((hN i).mul contDiffOn_const).mul hT)
      fun z hz ↦ ?_).log fun z hz ↦ ?_
    · exact (mul_pos (mul_pos (hz.2.2.2 i) hR) hz.1).ne'
    · exact (div_pos (mul_pos (hVpos z hz).1 hP₀)
        (mul_pos (mul_pos (hz.2.2.2 i) hR) hz.1)).ne'
  have hlogCp : ∀ i, ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      idealGasEntropyClosed (M.comp i) M.refTemp z.1) Ω := fun i ↦ by
    have hlogT : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ Real.log (z.1 / M.refTemp)) Ω :=
      (hT.div_const _).log fun z hz ↦ (div_pos hz.1 hT₀).ne'
    exact ((contDiffOn_const.mul hlogT).add
      (contDiffOn_const.mul (hT.sub contDiffOn_const))).add
      ((contDiffOn_const.mul ((hT.pow 2).sub contDiffOn_const)).div_const 2) |>.add
      ((contDiffOn_const.mul ((hT.pow 3).sub contDiffOn_const)).div_const 3)
  have hterm5 : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      z.1 * (totalMoles z.2.2 * M.gasConst * Real.log ((z.2.1 - totalCovolume M z.2.2) / z.2.1) +
        M.gasConst * ∑ i : Fin n, z.2.2 i *
          Real.log (z.2.1 * M.refPress / (z.2.2 i * M.gasConst * z.1)) +
        ∑ i : Fin n, z.2.2 i * idealGasEntropyClosed (M.comp i) M.refTemp z.1)) Ω :=
    hT.mul ((((hNt.mul contDiffOn_const).mul hlogVol).add
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ (hN i).mul (hlogMol i)))).add
      (ContDiffOn.sum fun i _ ↦ (hN i).mul (hlogCp i)))
  exact (((hterm1.sub hterm2).add hterm3).add hterm4).sub hterm5

/-- Positive homogeneity (`IsExtensivePotentialOn`) of the Peng--Robinson Helmholtz potential on
$\Omega_{\mathrm{PR}}$. -/
theorem isExtensivePotentialOn_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) :
    IsExtensivePotentialOn (prHelmholtz M) (physicalDomain M) := by
  rintro T V N hz c hc
  have ⟨hT, hα, hBV, hN⟩ := hz
  have hcB : totalCovolume M (c • N) = c * totalCovolume M N := by
    simp only [totalCovolume_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcNt : totalMoles (c • N) = c * totalMoles N := by
    simp only [totalMoles_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hmem : (T, c * V, c • N) ∈ physicalDomain M := by
    refine ⟨hT, hα, ?_, fun i ↦ mul_pos hc (hN i)⟩
    rw [hcB]; exact mul_lt_mul_of_pos_left hBV hc
  refine ⟨hmem, ?_⟩
  rw [prHelmholtz_eq_closed hn hM hz, prHelmholtz_eq_closed hn hM hmem,
    prHelmholtzClosed, prHelmholtzClosed]
  have hcA : smoothTotalAttraction M T (c • N) = c ^ 2 * smoothTotalAttraction M T N := by
    simp only [smoothTotalAttraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcL1 : (c * V + (1 + Real.sqrt 2) * totalCovolume M (c • N)) /
      (c * V + (1 - Real.sqrt 2) * totalCovolume M (c • N)) =
      (V + (1 + Real.sqrt 2) * totalCovolume M N) /
        (V + (1 - Real.sqrt 2) * totalCovolume M N) := by
    rw [hcB]
    have hnum : c * V + (1 + Real.sqrt 2) * (c * totalCovolume M N) =
        c * (V + (1 + Real.sqrt 2) * totalCovolume M N) := by ring
    have hden : c * V + (1 - Real.sqrt 2) * (c * totalCovolume M N) =
        c * (V + (1 - Real.sqrt 2) * totalCovolume M N) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hc.ne']
  have hcL2 : (c * V - totalCovolume M (c • N)) / (c * V) = (V - totalCovolume M N) / V := by
    rw [hcB, ← mul_sub]; exact mul_div_mul_left _ _ hc.ne'
  have hcL3 : ∀ i, c * V * M.refPress / ((c • N) i * M.gasConst * T) =
      V * M.refPress / (N i * M.gasConst * T) := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
  rw [hcA, hcL1, hcL2, hcB, hcNt]
  simp_rw [hcL3]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hBne : totalCovolume M N ≠ 0 := (totalCovolume_pos hn hM hN).ne'
  have hsne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans sqrt_two_gt_one).ne'
  have hquot : (c ^ 2 * smoothTotalAttraction M T N / (2 * Real.sqrt 2 * (c * totalCovolume M N))) =
      c * (smoothTotalAttraction M T N / (2 * Real.sqrt 2 * totalCovolume M N)) := by
    field_simp [hc.ne', hBne, hsne]
  rw [hquot]
  simp_rw [mul_assoc c (N _), ← Finset.mul_sum]
  ring

private theorem hasDerivAt_prLogRatio {B V : ℝ} (hB : 0 < B) (hBV : B < V) :
    HasDerivAt
      (fun v ↦ Real.log ((v + (1 + Real.sqrt 2) * B) / (v + (1 - Real.sqrt 2) * B)))
      (-(2 * Real.sqrt 2 * B) / (V ^ 2 + 2 * B * V - B ^ 2)) V := by
  have ⟨_, _, hplus, hminus, hquad⟩ := prVolTerms_pos hB hBV
  have hnum : HasDerivAt (fun v ↦ v + (1 + Real.sqrt 2) * B) 1 V := by
    simpa using (hasDerivAt_id' V).add_const ((1 + Real.sqrt 2) * B)
  have hden : HasDerivAt (fun v ↦ v + (1 - Real.sqrt 2) * B) 1 V := by
    simpa using (hasDerivAt_id' V).add_const ((1 - Real.sqrt 2) * B)
  have hlog := (hnum.fun_div hden hminus.ne').log (div_pos hplus hminus).ne'
  convert hlog using 1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : V ^ 2 + 2 * B * V - B ^ 2 =
      (V + (1 + Real.sqrt 2) * B) * (V + (1 - Real.sqrt 2) * B) := by
    rw [show (V + (1 + Real.sqrt 2) * B) * (V + (1 - Real.sqrt 2) * B) =
        V ^ 2 + 2 * B * V + (1 - Real.sqrt 2 ^ 2) * B ^ 2 by ring, hsq]
    ring
  have hdiv0 : (V + (1 + Real.sqrt 2) * B) / (V + (1 - Real.sqrt 2) * B) ≠ 0 :=
    (div_pos hplus hminus).ne'
  rw [div_div, div_eq_div_iff hquad.ne' (mul_ne_zero (pow_ne_zero 2 hminus.ne') hdiv0)]
  calc
    -(2 * Real.sqrt 2 * B) * ((V + (1 - Real.sqrt 2) * B) ^ 2 *
        ((V + (1 + Real.sqrt 2) * B) / (V + (1 - Real.sqrt 2) * B)))
      = -(2 * Real.sqrt 2 * B) * (V + (1 - Real.sqrt 2) * B) * (V + (1 + Real.sqrt 2) * B) := by
          field_simp [hminus.ne']
    _ = (1 * (V + (1 - Real.sqrt 2) * B) - (V + (1 + Real.sqrt 2) * B) * 1) *
          (V ^ 2 + 2 * B * V - B ^ 2) := by
          rw [hmul]; ring

/-- Exact pressure consistency $P(A^{\mathrm{EOS}}) = P^{\mathrm{EOS}}$ on
$\Omega_{\mathrm{PR}}$. -/
theorem pressure_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n) (hM : IsPhysicalMixture M)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ physicalDomain M) :
    pressure (prHelmholtz M) T V N = prPress M T V N := by
  have hev : (fun v ↦ prHelmholtz M T v N) =ᶠ[𝓝 V] fun v ↦ prHelmholtzClosed M T v N := by
    have hcont : ContinuousAt (fun v ↦ (T, v, N)) V :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_physicalDomain M).mem_nhds hz)] with v hv
    exact prHelmholtz_eq_closed hn hM hv
  have ⟨_, _, hR, _, hP₀⟩ := hM
  have ⟨hT, hα, hBV, hN⟩ := hz
  have hB := totalCovolume_pos hn hM hN
  have ⟨hV, hVmB, _, _, hquad⟩ := prVolTerms_pos hB hBV
  have hL : HasDerivAt
      (fun v ↦ -(smoothTotalAttraction M T N / (2 * Real.sqrt 2 * totalCovolume M N)) *
        Real.log ((v + (1 + Real.sqrt 2) * totalCovolume M N) /
          (v + (1 - Real.sqrt 2) * totalCovolume M N)))
      (smoothTotalAttraction M T N /
        (V ^ 2 + 2 * totalCovolume M N * V - totalCovolume M N ^ 2)) V := by
    have hraw := (hasDerivAt_prLogRatio hB hBV).const_mul
      (-(smoothTotalAttraction M T N / (2 * Real.sqrt 2 * totalCovolume M N)))
    convert hraw using 1
    have hB0 := hB.ne'
    have hs0 : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans sqrt_two_gt_one).ne'
    field_simp [hB0, hs0, hquad.ne']
  have hVmBLog : HasDerivAt (fun v ↦ Real.log ((v - totalCovolume M N) / v))
      (totalCovolume M N / (V * (V - totalCovolume M N))) V := by
    have hd : HasDerivAt (fun v ↦ (v - totalCovolume M N) / v) (totalCovolume M N / V ^ 2) V := by
      have := ((hasDerivAt_id' V).sub_const (totalCovolume M N)).fun_div (hasDerivAt_id' V) hV.ne'
      convert this using 1; field_simp [hV.ne']; ring
    convert hd.log (div_pos hVmB hV).ne' using 1
    field_simp [hV.ne', hVmB.ne']
  have hMolLog : HasDerivAt (fun v ↦ M.gasConst * ∑ i : Fin n,
      N i * Real.log (v * M.refPress / (N i * M.gasConst * T)))
      (totalMoles N * M.gasConst / V) V := by
    have hsum : HasDerivAt
        (fun v ↦ ∑ i : Fin n, N i * Real.log (v * M.refPress / (N i * M.gasConst * T)))
        (∑ i : Fin n, N i / V) V := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hNi := hN i
      have hi0 : 0 < V * M.refPress / (N i * M.gasConst * T) := by positivity
      have hd : HasDerivAt (fun v ↦ v * M.refPress / (N i * M.gasConst * T))
          (M.refPress / (N i * M.gasConst * T)) V := by
        simpa using ((hasDerivAt_id' V).mul_const M.refPress).div_const _
      convert (hd.log hi0.ne').const_mul (N i) using 1
      field_simp [hNi.ne', hR.ne', hT.ne', hV.ne', hP₀.ne']
    convert hsum.const_mul M.gasConst using 1
    rw [totalMoles_def, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hSterm : HasDerivAt
      (fun v ↦ T * (totalMoles N * M.gasConst * Real.log ((v - totalCovolume M N) / v) +
        M.gasConst * ∑ i : Fin n, N i * Real.log (v * M.refPress / (N i * M.gasConst * T)) +
        ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp T))
      (totalMoles N * M.gasConst * T / (V - totalCovolume M N)) V := by
    have hadd := ((hVmBLog.const_mul (totalMoles N * M.gasConst)).fun_add hMolLog).add_const
      (∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp T)
    convert hadd.const_mul T using 1
    field_simp [hV.ne', hVmB.ne']
    ring
  have hfull : HasDerivAt (fun v ↦ prHelmholtzClosed M T v N) (-prPress M T V N) V := by
    let c2 : ℝ := totalMoles N * M.gasConst * (T - M.refTemp)
    let c3 : ℝ := ∑ i : Fin n, N i * idealGasEnthalpyDiff (M.comp i) M.refTemp T
    let c4 : ℝ := totalMoles N * M.refEnergy
    have hc := (((hL.sub_const c2).add_const c3).add_const c4).fun_sub hSterm
    convert hc using 1
    · funext v; rfl
    · rw [prPress_eq_total hn hz, totalAttraction_eq_smooth hM hα N]; ring
  rw [pressure_def, (hfull.congr_of_eventuallyEq hev).deriv, neg_neg]

/-- Exact entropy consistency $S(A^{\mathrm{EOS}}) = S^{\mathrm{EOS}}$ on
$\Omega_{\mathrm{PR}}$. -/
theorem entropy_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n) (hM : IsPhysicalMixture M)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ physicalDomain M) :
    entropy (prHelmholtz M) T V N = prEntropy M T V N := by
  have hev : (fun t ↦ prHelmholtz M t V N) =ᶠ[𝓝 T] fun t ↦ prHelmholtzClosed M t V N := by
    have hcont : ContinuousAt (fun t ↦ (t, V, N)) T :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_physicalDomain M).mem_nhds hz)] with t ht
    exact prHelmholtz_eq_closed hn hM ht
  have hevA : (fun t ↦ mixAttraction M t N) =ᶠ[𝓝 T]
      fun t ↦ smoothTotalAttraction M t N / totalMoles N ^ 2 := by
    have hcont : ContinuousAt (fun t ↦ (t, V, N)) T :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_physicalDomain M).mem_nhds hz)] with t ht
    have hNm : totalMoles N ≠ 0 := (totalMoles_pos hn hz.2.2.2).ne'
    have hsq := totalMoles_sq_mul_mixAttraction M t hNm
    rw [totalAttraction_eq_smooth hM ht.2.1 N, mul_comm] at hsq
    exact eq_div_of_mul_eq (pow_ne_zero 2 hNm) hsq
  have ⟨_, _, hR, hT₀, hP₀⟩ := hM
  have ⟨hT, _, hBV, hN⟩ := hz
  have hNm := totalMoles_pos hn hN
  have hB := totalCovolume_pos hn hM hN
  have ⟨_, _, _, _, _⟩ := prVolTerms_pos hB hBV
  have hS_smooth : DifferentiableAt ℝ (fun t ↦ smoothTotalAttraction M t N) T := by
    change DifferentiableAt ℝ
      (fun t ↦ ∑ i : Fin n, ∑ j : Fin n, N i * N j * smoothPairAttraction M t i j) T
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    have hαd : ∀ k : Fin n, DifferentiableAt ℝ (fun t ↦ alphaRoot (M.comp k) t) T := fun k ↦ by
      have hs : DifferentiableAt ℝ (fun t ↦ Real.sqrt (t / (M.comp k).critTemp)) T :=
        (differentiableAt_id.div_const _).sqrt (div_pos hT (hM.1 k).1).ne'
      exact (differentiableAt_const _).add ((differentiableAt_const _).mul
        ((differentiableAt_const _).sub hs))
    exact (differentiableAt_const _).mul (((differentiableAt_const _).mul (hαd i)).mul (hαd j))
  set dA := deriv (fun t ↦ smoothTotalAttraction M t N) T
  have hdA : HasDerivAt (fun t ↦ smoothTotalAttraction M t N) dA T := hS_smooth.hasDerivAt
  have hdamix : deriv (fun t ↦ mixAttraction M t N) T = dA / totalMoles N ^ 2 := by
    rw [hevA.deriv_eq, (hdA.div_const (totalMoles N ^ 2)).deriv]
  let hlogL : ℝ := Real.log ((V + (1 + Real.sqrt 2) * totalCovolume M N) /
    (V + (1 - Real.sqrt 2) * totalCovolume M N))
  have ht1 : HasDerivAt
      (fun t ↦ -(smoothTotalAttraction M t N / (2 * Real.sqrt 2 * totalCovolume M N)) * hlogL)
      (-(dA / (2 * Real.sqrt 2 * totalCovolume M N)) * hlogL) T :=
    ((hdA.div_const _).neg).mul_const _
  have ht2 : HasDerivAt (fun t ↦ totalMoles N * M.gasConst * (t - M.refTemp))
      (totalMoles N * M.gasConst) T := by
    simpa using ((hasDerivAt_id' T).sub_const M.refTemp).const_mul (totalMoles N * M.gasConst)
  have ht3 : HasDerivAt
      (fun t ↦ ∑ i : Fin n, N i * idealGasEnthalpyDiff (M.comp i) M.refTemp t)
      (∑ i : Fin n, N i * idealGasCp (M.comp i) T) T :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_idealGasEnthalpyDiff (M.comp i) M.refTemp T).const_mul _
  have htMol : HasDerivAt
      (fun t ↦ M.gasConst * ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * t)))
      (-(totalMoles N * M.gasConst / T)) T := by
    have hsum : HasDerivAt
        (fun t ↦ ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * t)))
        (∑ i : Fin n, -(N i / T)) T := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hNi := hN i
      have hV : 0 < V := lt_trans hB hBV
      have hi0 : 0 < V * M.refPress / (N i * M.gasConst * T) := by positivity
      have hd : HasDerivAt (fun t ↦ (V * M.refPress / (N i * M.gasConst)) / t)
          (-(V * M.refPress / (N i * M.gasConst)) / T ^ 2) T := by
        have hraw := (hasDerivAt_const T (V * M.refPress / (N i * M.gasConst))).fun_div
          (hasDerivAt_id' T) hT.ne'
        convert hraw using 1
        ring
      have hd' : HasDerivAt (fun t ↦ V * M.refPress / (N i * M.gasConst * t))
          (-(V * M.refPress / (N i * M.gasConst)) / T ^ 2) T := by
        convert hd using 1; ext t; ring
      convert (hd'.log hi0.ne').const_mul (N i) using 1
      field_simp [hT.ne', hNi.ne', hR.ne', hV.ne', hP₀.ne']
    convert hsum.const_mul M.gasConst using 1
    rw [totalMoles_def, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htCp : HasDerivAt
      (fun t ↦ ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp t)
      (∑ i : Fin n, N i * (idealGasCp (M.comp i) T / T)) T :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_idealGasEntropyClosed (M.comp i) hT₀.ne' hT.ne').const_mul _
  set gS := fun t ↦ totalMoles N * M.gasConst * Real.log ((V - totalCovolume M N) / V) +
    M.gasConst * ∑ i : Fin n, N i * Real.log (V * M.refPress / (N i * M.gasConst * t)) +
    ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp t
  have hgS : HasDerivAt gS
      (-(totalMoles N * M.gasConst / T) + ∑ i : Fin n, N i * (idealGasCp (M.comp i) T / T)) T :=
    (htMol.const_add _).fun_add htCp
  have htProd := (hasDerivAt_id' T).fun_mul hgS
  have hfull : HasDerivAt (fun t ↦ prHelmholtzClosed M t V N) (-prEntropy M T V N) T := by
    have hc := (((ht1.fun_sub ht2).fun_add ht3).add_const
      (totalMoles N * M.refEnergy)).fun_sub htProd
    convert hc using 1
    · funext t; rfl
    · have hmb := totalMoles_mul_mixCovolume M hNm.ne'
      have hbmix : mixCovolume M N = totalCovolume M N / totalMoles N := by
        rw [← hmb]; field_simp [hNm.ne']
      have ⟨habs1, habs2⟩ := pr_log_abs_rewrites hn hM hz
      have hint_eq : ∑ i : Fin n, N i * idealGasEntropyIntegral (M.comp i) M.refTemp T =
          ∑ i : Fin n, N i * idealGasEntropyClosed (M.comp i) M.refTemp T :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [idealGasEntropyIntegral_eq (M.comp i) hT₀ hT, idealGasEntropyClosed]
      rw [prEntropy_def, habs1, habs2, hint_eq, hbmix, hdamix]
      have hsumT : T * ∑ i : Fin n, N i * (idealGasCp (M.comp i) T / T) =
          ∑ i : Fin n, N i * idealGasCp (M.comp i) T := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hT.ne']
      have hsumT' : T * (-(totalMoles N * M.gasConst / T) +
            ∑ i : Fin n, N i * (idealGasCp (M.comp i) T / T)) =
          -(totalMoles N * M.gasConst) + ∑ i : Fin n, N i * idealGasCp (M.comp i) T := by
        rw [mul_add, hsumT]
        field_simp [hT.ne']
      have hBne := hB.ne'
      have hsne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans sqrt_two_gt_one).ne'
      have hq : totalMoles N * (dA / totalMoles N ^ 2) /
          (2 * Real.sqrt 2 * (totalCovolume M N / totalMoles N)) =
          dA / (2 * Real.sqrt 2 * totalCovolume M N) := by
        field_simp [hNm.ne', hBne, hsne]
      rw [hq, hsumT']
      dsimp only [gS, id_eq, hlogL]
      ring
  rw [entropy_def, (hfull.congr_of_eventuallyEq hev).deriv, neg_neg]

/-- Exact internal-energy consistency $U(A^{\mathrm{EOS}}) = U^{\mathrm{EOS}}$ on
$\Omega_{\mathrm{PR}}$. -/
theorem internalEnergy_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) {T V : ℝ} {N : Fin n → ℝ}
    (hz : (T, V, N) ∈ physicalDomain M) :
    internalEnergy (prHelmholtz M) T V N = prEnergy M T V N := by
  rw [internalEnergy_def, prHelmholtz_def, entropy_prHelmholtz hn hM hz]
  ring

/-- Isochoric heat-capacity identity $C_v(A^{\mathrm{EOS}}) = T\,(\partial_T S^{\mathrm{EOS}})$
on $\Omega_{\mathrm{PR}}$. -/
theorem isochoricHeatCapacity_prHelmholtz {n : ℕ} {M : Mixture n} (hn : 0 < n)
    (hM : IsPhysicalMixture M) {T V : ℝ} {N : Fin n → ℝ}
    (hz : (T, V, N) ∈ physicalDomain M) :
    isochoricHeatCapacity (prHelmholtz M) T V N =
      T * deriv (fun t ↦ entropy (prHelmholtz M) t V N) T :=
  isochoricHeatCapacity_eq ((contDiffOn_prHelmholtz hn hM).contDiffAt
    ((isOpen_physicalDomain M).mem_nhds hz) |>.of_le le_top)

end ClosedFormAndCalculus

section Witness

/-- Concrete physical Peng--Robinson mixture specification for pure carbon dioxide
($\mathrm{CO}_2$). -/
noncomputable def pureCO2Mixture : Mixture 1 where
  comp := fun _ ↦
    { critTemp := 304.1282
      critPress := 7.3773e6
      acentric := 0.22394
      cpCoeffs := ![19.8, 7.344e-2, -5.602e-5, 1.715e-8] }
  bip := fun _ _ ↦ 0
  gasConst := 8.3144626
  refTemp := 298.15
  refPress := 1e5
  refEnergy := 0

@[simp]
theorem pureCO2Mixture_critTemp (i : Fin 1) :
    (pureCO2Mixture.comp i).critTemp = 304.1282 := by rfl

@[simp]
theorem pureCO2Mixture_critPress (i : Fin 1) :
    (pureCO2Mixture.comp i).critPress = 7.3773e6 := by rfl

@[simp]
theorem pureCO2Mixture_acentric (i : Fin 1) :
    (pureCO2Mixture.comp i).acentric = 0.22394 := by rfl

@[simp]
theorem pureCO2Mixture_cpCoeffs (i : Fin 1) :
    (pureCO2Mixture.comp i).cpCoeffs = ![19.8, 7.344e-2, -5.602e-5, 1.715e-8] := by rfl

@[simp]
theorem pureCO2Mixture_bip (i j : Fin 1) : pureCO2Mixture.bip i j = 0 := by rfl

@[simp]
theorem pureCO2Mixture_gasConst : pureCO2Mixture.gasConst = 8.3144626 := by rfl

@[simp]
theorem pureCO2Mixture_refTemp : pureCO2Mixture.refTemp = 298.15 := by rfl

@[simp]
theorem pureCO2Mixture_refPress : pureCO2Mixture.refPress = 1e5 := by rfl

@[simp]
theorem pureCO2Mixture_refEnergy : pureCO2Mixture.refEnergy = 0 := by rfl

/-- `pureCO2Mixture` satisfies `IsPhysicalMixture` and `HasZeroDiagBip`. -/
theorem isPhysicalMixture_pureCO2Mixture :
    IsPhysicalMixture pureCO2Mixture ∧ HasZeroDiagBip pureCO2Mixture := by
  refine ⟨⟨fun _ ↦ ⟨?_, ?_⟩, fun _ _ ↦ rfl, ?_, ?_, ?_⟩, fun _ ↦ rfl⟩ <;>
    simp [pureCO2Mixture] <;> norm_num

/-- Non-vacuity witness: `physicalDomain pureCO2Mixture` is inhabited at $(304.1282\,\mathrm{K},
1\,\mathrm{m}^3, 1\,\mathrm{mol})$. -/
theorem physicalDomain_pureCO2Mixture_nonempty :
    ((304.1282 : ℝ), (1 : ℝ), fun _ : Fin 1 ↦ (1 : ℝ)) ∈ physicalDomain pureCO2Mixture := by
  refine ⟨by norm_num, fun _ ↦ ?_, ?_, fun _ ↦ by norm_num⟩
  · simp [alphaRoot_def, pureCO2Mixture]
    norm_num
  · simp [totalCovolume_def, covolumeCoeff_def, pureCO2Mixture]
    norm_num

end Witness

end PaperLib.Thermodynamics
