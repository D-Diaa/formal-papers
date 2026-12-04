/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Helmholtz Free-Energy Thermodynamics, Maxwell Relations, and Euler Extensivity

This module develops classical multicomponent equilibrium thermodynamics derived from a single
Helmholtz free-energy potential $A(T, V, \mathbf{N})$ on state space
$\mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to \mathbb{R})$:

1. **Derived thermodynamic potentials and observables**: entropy
   $S = -(\partial A / \partial T)_{V,\mathbf{N}}$, pressure
   $P = -(\partial A / \partial V)_{T,\mathbf{N}}$, chemical potentials
   $\mu_i = (\partial A / \partial N_i)_{T,V,N_{j\neq i}}$, internal energy $U = A + T S$,
   isochoric heat capacity $C_v = (\partial U / \partial T)_{V,\mathbf{N}}$, Gibbs free energy
   $G = A + P V$, and enthalpy $H = U + P V$.
2. **Fréchet calculus, Schwarz symmetry, Maxwell relations, and Gibbs–Helmholtz identities**:
   coordinate slice bridges from `HasFDerivAt`, `ContDiffOn` inheritance of derived observables,
   Maxwell identities $\partial_V S = \partial_T P$, $\partial_{N_i} S = -\partial_T \mu_i$, and
   $\partial_{N_i} P = -\partial_V \mu_i$, together with $C_v = T\,\partial_T S$,
   $\partial_V U = T\,\partial_T P - P$, and $\partial_{N_i} U = \mu_i - T\,\partial_T \mu_i$.
3. **Positive homogeneity and Euler extensivity**: extensive cone condition
   `PaperLib.Thermodynamics.IsExtensivePotentialOn`, the Euler identity
   $A = -P V + \sum_i \mu_i N_i$, fundamental entropy Euler identity
   $S = (U + P V - \sum_i \mu_i N_i) / T$, degree-$1$ homogeneity of $S, U$, and degree-$0$
   intensivity of $P, \mu_i$.
4. **Isoenergetic temperature inversion (UVN to TVN)**: exact chain-rule gradient
   $\nabla_{(U,V,\mathbf{N})} S_{\mathrm{UVN}} = (1/T, P/T, -\mu / T)$, local $C^1$ existence of
   the inverse temperature map via `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`, and
   global monotone temperature uniqueness when $C_v > 0$.
5. **Multicomponent ideal-gas witness and sharpness**: explicit smooth extensive ideal-gas
   Helmholtz potential on the positive physical octant and a non-extensive sharpness witness.

## Main declarations

* `PaperLib.Thermodynamics.uncurryPotential`, `PaperLib.Thermodynamics.entropy`,
  `PaperLib.Thermodynamics.pressure`,
  `PaperLib.Thermodynamics.chemicalPotential`, `PaperLib.Thermodynamics.internalEnergy`,
  `PaperLib.Thermodynamics.isochoricHeatCapacity`, `PaperLib.Thermodynamics.gibbsEnergy`,
  `PaperLib.Thermodynamics.enthalpy`.
* `PaperLib.Thermodynamics.contDiffAt_entropy`, `PaperLib.Thermodynamics.contDiffAt_pressure`,
  `PaperLib.Thermodynamics.contDiffAt_chemicalPotential`,
  `PaperLib.Thermodynamics.contDiffAt_internalEnergy`.
* `PaperLib.Thermodynamics.hasDerivAt_entropy_vol`,
  `PaperLib.Thermodynamics.hasDerivAt_entropy_mole`,
  `PaperLib.Thermodynamics.hasDerivAt_pressure_mole`,
  `PaperLib.Thermodynamics.hasDerivAt_internalEnergy_temp`,
  `PaperLib.Thermodynamics.isochoricHeatCapacity_eq`,
  `PaperLib.Thermodynamics.hasDerivAt_internalEnergy_vol`,
  `PaperLib.Thermodynamics.hasDerivAt_internalEnergy_mole`,
  `PaperLib.Thermodynamics.hasFDerivAt_entropy`,
  `PaperLib.Thermodynamics.hasFDerivAt_internalEnergy`.
* `PaperLib.Thermodynamics.IsExtensivePotentialOn`, `PaperLib.Thermodynamics.helmholtz_eq_euler`,
  `PaperLib.Thermodynamics.internalEnergy_eq_euler`, `PaperLib.Thermodynamics.entropy_eq_euler`,
  `PaperLib.Thermodynamics.entropy_smul_of_isExtensive`,
  `PaperLib.Thermodynamics.pressure_smul_of_isExtensive`,
  `PaperLib.Thermodynamics.chemicalPotential_smul_of_isExtensive`,
  `PaperLib.Thermodynamics.internalEnergy_smul_of_isExtensive`.
* `PaperLib.Thermodynamics.hasFDerivAt_uvnEntropy`, `PaperLib.Thermodynamics.exists_isOpen_uvnTemp`,
  `PaperLib.Thermodynamics.strictMonoOn_internalEnergy`,
  `PaperLib.Thermodynamics.existsUnique_temp_of_internalEnergy`.
* `PaperLib.Thermodynamics.idealGasHelmholtz`,
  `PaperLib.Thermodynamics.isExtensivePotentialOn_idealGasHelmholtz`,
  `PaperLib.Thermodynamics.exists_not_helmholtz_eq_euler`.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.Thermodynamics

section Potentials

variable {n : ℕ}

/-- Uncurries a Helmholtz potential `A : ℝ → ℝ → (Fin n → ℝ) → ℝ` onto the product state space
`ℝ × ℝ × (Fin n → ℝ)` representing `(T, V, N)`. -/
@[expose]
def uncurryPotential (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (z : ℝ × ℝ × (Fin n → ℝ)) : ℝ :=
  A z.1 z.2.1 z.2.2

/-- Definitional unfolding for `PaperLib.Thermodynamics.uncurryPotential`. -/
theorem uncurryPotential_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (z : ℝ × ℝ × (Fin n → ℝ)) :
    uncurryPotential A z = A z.1 z.2.1 z.2.2 := by rfl

@[simp]
theorem uncurryPotential_apply (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    uncurryPotential A (T, V, N) = A T V N := by rfl

/-- Thermodynamic entropy $S(T, V, \mathbf{N}) = -(\partial A / \partial T)_{V,\mathbf{N}}$ derived
from a Helmholtz free-energy potential $A$. Totalized to `0` where the temperature slice fails to be
differentiable. -/
noncomputable def entropy (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  -deriv (fun t ↦ A t V N) T

/-- Definitional unfolding for `PaperLib.Thermodynamics.entropy`. -/
theorem entropy_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    entropy A T V N = -deriv (fun t ↦ A t V N) T := by rfl

/-- Thermodynamic pressure $P(T, V, \mathbf{N}) = -(\partial A / \partial V)_{T,\mathbf{N}}$ derived
from a Helmholtz free-energy potential $A$. Totalized to `0` where the volume slice fails to be
differentiable. -/
noncomputable def pressure (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  -deriv (fun v ↦ A T v N) V

/-- Definitional unfolding for `PaperLib.Thermodynamics.pressure`. -/
theorem pressure_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    pressure A T V N = -deriv (fun v ↦ A T v N) V := by rfl

/-- Chemical potential $\mu_i(T, V, \mathbf{N}) = (\partial A / \partial N_i)_{T,V,N_{j \neq i}}$
of component $i$ derived from a Helmholtz free-energy potential $A$. Totalized to `0` where the
$i$-th mole-number slice fails to be differentiable. -/
noncomputable def chemicalPotential (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (i : Fin n)
    (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  deriv (fun x ↦ A T V (update N i x)) (N i)

/-- Definitional unfolding for `PaperLib.Thermodynamics.chemicalPotential`. -/
theorem chemicalPotential_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (i : Fin n)
    (T V : ℝ) (N : Fin n → ℝ) :
    chemicalPotential A i T V N = deriv (fun x ↦ A T V (update N i x)) (N i) := by rfl

/-- Thermodynamic internal energy
$U(T, V, \mathbf{N}) = A(T, V, \mathbf{N}) + T\,S(T, V, \mathbf{N})$ associated with a
Helmholtz free-energy potential $A$. -/
noncomputable def internalEnergy (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  A T V N + T * entropy A T V N

/-- Definitional unfolding for `PaperLib.Thermodynamics.internalEnergy`. -/
theorem internalEnergy_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    internalEnergy A T V N = A T V N + T * entropy A T V N := by rfl

/-- Isochoric heat capacity $C_v(T, V, \mathbf{N}) = (\partial U / \partial T)_{V,\mathbf{N}}$
associated with a Helmholtz free-energy potential $A$. Totalized to `0` where the temperature slice
of $U$ fails to be differentiable. -/
noncomputable def isochoricHeatCapacity (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  deriv (fun t ↦ internalEnergy A t V N) T

/-- Definitional unfolding for `PaperLib.Thermodynamics.isochoricHeatCapacity`. -/
theorem isochoricHeatCapacity_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    isochoricHeatCapacity A T V N = deriv (fun t ↦ internalEnergy A t V N) T := by rfl

/-- Gibbs free energy $G(T, V, \mathbf{N}) = A(T, V, \mathbf{N}) + P(T, V, \mathbf{N})\,V$
associated with a Helmholtz free-energy potential $A$. -/
noncomputable def gibbsEnergy (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  A T V N + V * pressure A T V N

/-- Definitional unfolding for `PaperLib.Thermodynamics.gibbsEnergy`. -/
theorem gibbsEnergy_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    gibbsEnergy A T V N = A T V N + V * pressure A T V N := by rfl

/-- Thermodynamic enthalpy $H(T, V, \mathbf{N}) = U(T, V, \mathbf{N}) + P(T, V, \mathbf{N})\,V$
associated with a Helmholtz free-energy potential $A$. -/
noncomputable def enthalpy (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  internalEnergy A T V N + V * pressure A T V N

/-- Definitional unfolding for `PaperLib.Thermodynamics.enthalpy`. -/
theorem enthalpy_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    enthalpy A T V N = internalEnergy A T V N + V * pressure A T V N := by rfl

/-- Fundamental thermodynamic Legendre identity $A = U - T S$. -/
theorem helmholtz_eq_internalEnergy_sub (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    A T V N = internalEnergy A T V N - T * entropy A T V N := by
  rw [internalEnergy_def]
  ring

/-- Fundamental enthalpy identity $H = G + T S$. -/
theorem enthalpy_eq_gibbsEnergy_add (A : ℝ → ℝ → (Fin n → ℝ) → ℝ) (T V : ℝ) (N : Fin n → ℝ) :
    enthalpy A T V N = gibbsEnergy A T V N + T * entropy A T V N := by
  rw [enthalpy_def, gibbsEnergy_def, internalEnergy_def]
  ring

/-- Local congruence for `PaperLib.Thermodynamics.entropy` along a temperature slice. -/
theorem entropy_congr_of_eventuallyEq {A B : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (h : (fun t ↦ A t V N) =ᶠ[𝓝 T] fun t ↦ B t V N) :
    entropy A T V N = entropy B T V N := by
  rw [entropy_def, entropy_def, h.deriv_eq]

/-- Local congruence for `PaperLib.Thermodynamics.pressure` along a volume slice. -/
theorem pressure_congr_of_eventuallyEq {A B : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (h : (fun v ↦ A T v N) =ᶠ[𝓝 V] fun v ↦ B T v N) :
    pressure A T V N = pressure B T V N := by
  rw [pressure_def, pressure_def, h.deriv_eq]

/-- Local congruence for `PaperLib.Thermodynamics.chemicalPotential` along a mole-number slice. -/
theorem chemicalPotential_congr_of_eventuallyEq {A B : ℝ → ℝ → (Fin n → ℝ) → ℝ} {i : Fin n}
    {T V : ℝ} {N : Fin n → ℝ}
    (h : (fun x ↦ A T V (update N i x)) =ᶠ[𝓝 (N i)] fun x ↦ B T V (update N i x)) :
    chemicalPotential A i T V N = chemicalPotential B i T V N := by
  rw [chemicalPotential_def, chemicalPotential_def, h.deriv_eq]

/-- Local congruence for `PaperLib.Thermodynamics.internalEnergy` along a temperature slice. -/
theorem internalEnergy_congr_of_eventuallyEq {A B : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (h : (fun t ↦ A t V N) =ᶠ[𝓝 T] fun t ↦ B t V N) :
    internalEnergy A T V N = internalEnergy B T V N := by
  rw [internalEnergy_def, internalEnergy_def, h.eq_of_nhds, entropy_congr_of_eventuallyEq h]

end Potentials

/-! ### 1. Coordinate Slice Derivatives and Fréchet Decomposition -/

section FrechetSlice

variable {n : ℕ}

private theorem hasDerivAt_tempMap (T V : ℝ) (N : Fin n → ℝ) :
    HasDerivAt (fun t ↦ (t, V, N)) ((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ)) T :=
  (hasDerivAt_id T).prodMk ((hasDerivAt_const T V).prodMk (hasDerivAt_const T N))

private theorem hasDerivAt_volMap (T V : ℝ) (N : Fin n → ℝ) :
    HasDerivAt (fun v ↦ (T, v, N)) ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ)) V :=
  (hasDerivAt_const V T).prodMk ((hasDerivAt_id V).prodMk (hasDerivAt_const V N))

private theorem hasDerivAt_moleMap (T V : ℝ) (N : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun x ↦ (T, V, update N i x)) ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) (N i) := by
  classical
  have hf : HasDerivAt (update N i) (Pi.single i (1 : ℝ)) (N i) := by
    have hpi : HasFDerivAt (update N i)
        (ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.id ℝ ℝ else 0)
        (N i) := by
      refine hasFDerivAt_pi'' fun j ↦ ?_
      rw [ContinuousLinearMap.proj_pi]
      rcases eq_or_ne j i with rfl | hji
      · simp only [update_self, ↓reduceIte]
        exact hasFDerivAt_id (N j)
      · simpa [hji] using hasFDerivAt_const (N j) (N i)
    convert hpi.hasDerivAt using 1
    ext j
    rcases eq_or_ne j i with rfl | hji <;> simp [*]
  exact (hasDerivAt_const (N i) T).prodMk ((hasDerivAt_const (N i) V).prodMk hf)

/-- A Fréchet-differentiable uncurried potential has a temperature slice derivative given by
evaluating `L` at `(1, 0, 0)`. -/
theorem hasDerivAt_temp_of_hasFDerivAt {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    HasDerivAt (fun t ↦ A t V N) (L (1, 0, 0)) T := by
  convert hL.comp_hasDerivAt T (hasDerivAt_tempMap T V N)
  rfl

/-- A Fréchet-differentiable uncurried potential has a volume slice derivative given by
evaluating `L` at `(0, 1, 0)`. -/
theorem hasDerivAt_vol_of_hasFDerivAt {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    HasDerivAt (fun v ↦ A T v N) (L (0, 1, 0)) V := by
  convert hL.comp_hasDerivAt V (hasDerivAt_volMap T V N)
  rfl

/-- A Fréchet-differentiable uncurried potential has a mole-number slice derivative in component `i`
given by evaluating `L` at `(0, 0, Pi.single i 1)`. -/
theorem hasDerivAt_mole_of_hasFDerivAt {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) (i : Fin n) :
    HasDerivAt (fun x ↦ A T V (update N i x)) (L (0, 0, Pi.single i 1)) (N i) := by
  have hL' : HasFDerivAt (uncurryPotential A) L (T, V, update N i (N i)) := by
    rwa [update_eq_self]
  convert hL'.comp_hasDerivAt (N i) (hasDerivAt_moleMap T V N i)
  rfl

/-- Formula relating `entropy` to the Fréchet derivative of `uncurryPotential A`. -/
theorem entropy_eq_neg_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    entropy A T V N = -L (1, 0, 0) := by
  rw [entropy_def, (hasDerivAt_temp_of_hasFDerivAt hL).deriv]

/-- Formula relating `pressure` to the Fréchet derivative of `uncurryPotential A`. -/
theorem pressure_eq_neg_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    pressure A T V N = -L (0, 1, 0) := by
  rw [pressure_def, (hasDerivAt_vol_of_hasFDerivAt hL).deriv]

/-- Formula relating `chemicalPotential` to the Fréchet derivative of `uncurryPotential A`. -/
theorem chemicalPotential_eq_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) (i : Fin n) :
    chemicalPotential A i T V N = L (0, 0, Pi.single i 1) := by
  rw [chemicalPotential_def, (hasDerivAt_mole_of_hasFDerivAt hL i).deriv]

private theorem hasDerivAt_temp_neg_entropy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    HasDerivAt (fun t ↦ A t V N) (-entropy A T V N) T := by
  rw [entropy_eq_neg_fderiv hL, neg_neg]
  exact hasDerivAt_temp_of_hasFDerivAt hL

private theorem hasDerivAt_vol_neg_pressure {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) :
    HasDerivAt (fun v ↦ A T v N) (-pressure A T V N) V := by
  rw [pressure_eq_neg_fderiv hL, neg_neg]
  exact hasDerivAt_vol_of_hasFDerivAt hL

private theorem hasDerivAt_mole_chemicalPotential {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) (i : Fin n) :
    HasDerivAt (fun x ↦ A T V (update N i x)) (chemicalPotential A i T V N) (N i) := by
  rw [chemicalPotential_eq_fderiv hL i]
  exact hasDerivAt_mole_of_hasFDerivAt hL i

private theorem decomp_triple (dT dV : ℝ) (dN : Fin n → ℝ) :
    (dT, dV, dN) =
      dT • ((1 : ℝ), (0 : ℝ), (0 : Fin n → ℝ)) +
        dV • ((0 : ℝ), (1 : ℝ), (0 : Fin n → ℝ)) +
        ∑ i : Fin n, dN i • ((0 : ℝ), (0 : ℝ), Pi.single i (1 : ℝ)) := by
  classical
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum]
  · ext j
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private theorem hasFDerivAt_of_basis {f : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential f) L (T, V, N))
    {a b : ℝ} {c : Fin n → ℝ}
    (ha : L (1, 0, 0) = a) (hb : L (0, 1, 0) = b)
    (hc : ∀ i : Fin n, L (0, 0, Pi.single i 1) = c i) :
    HasFDerivAt (uncurryPotential f)
      (a • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        b • ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, c i • ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (T, V, N) := by
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun ⟨dT, dV, dN⟩ ↦ ?_)
  conv_lhs => rw [decomp_triple dT dV dN]
  rw [map_add, map_add, map_smul, map_smul, map_sum]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    map_smul, smul_eq_mul, ha, hb, hc]
  simp_rw [mul_comm (dN _)]
  ring

/-- Full directional evaluation formula for the Fréchet derivative of `uncurryPotential A` in terms
of `-S`, `-P`, and `μ_i`. -/
theorem hasFDerivAt_apply_eq_thermo {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {L : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hL : HasFDerivAt (uncurryPotential A) L (T, V, N)) (dT dV : ℝ) (dN : Fin n → ℝ) :
    L (dT, dV, dN) =
      -entropy A T V N * dT - pressure A T V N * dV +
        ∑ i : Fin n, chemicalPotential A i T V N * dN i := by
  have hT : L (1, 0, 0) = -entropy A T V N := by rw [entropy_eq_neg_fderiv hL, neg_neg]
  have hV : L (0, 1, 0) = -pressure A T V N := by rw [pressure_eq_neg_fderiv hL, neg_neg]
  rw [decomp_triple dT dV dN, map_add, map_add, map_smul, map_smul, map_sum]
  simp only [smul_eq_mul, map_smul, hT, hV, ← chemicalPotential_eq_fderiv hL]
  simp_rw [mul_comm (dN _)]
  ring

/-- Coordinate `HasFDerivAt` statement for `uncurryPotential A` at a differentiable point,
expressed in canonical `(S, P, μ)` thermodynamic coordinates. -/
theorem hasFDerivAt_uncurryPotential {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {T V : ℝ} {N : Fin n → ℝ} (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N)) :
    HasFDerivAt (uncurryPotential A)
      ((-entropy A T V N) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((-pressure A T V N) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, (chemicalPotential A i T V N) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (T, V, N) :=
  hasFDerivAt_of_basis hA.hasFDerivAt
    (by rw [entropy_eq_neg_fderiv hA.hasFDerivAt, neg_neg])
    (by rw [pressure_eq_neg_fderiv hA.hasFDerivAt, neg_neg])
    (fun i ↦ (chemicalPotential_eq_fderiv hA.hasFDerivAt i).symm)

end FrechetSlice

/-! ### 2. Smoothness Inheritance, Maxwell Relations, and Gibbs–Helmholtz Identities -/

section SmoothnessAndMaxwell

variable {n : ℕ}

private theorem contDiffAt_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m : ℕ∞} {z : E} (hf : ContDiffAt ℝ (m + 1) f z) (v : E) :
    ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w v) z :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem eventuallyEq_entropy_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N)) :
    ∀ᶠ w in 𝓝 (T, V, N),
      uncurryPotential (entropy A) w = -fderiv ℝ (uncurryPotential A) w (1, 0, 0) := by
  filter_upwards [(hA.eventually (by simp)).mono fun w hw ↦
    (hw.differentiableAt (by simp)).hasFDerivAt] with w hw
  exact entropy_eq_neg_fderiv hw

private theorem eventuallyEq_pressure_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N)) :
    ∀ᶠ w in 𝓝 (T, V, N),
      uncurryPotential (pressure A) w = -fderiv ℝ (uncurryPotential A) w (0, 1, 0) := by
  filter_upwards [(hA.eventually (by simp)).mono fun w hw ↦
    (hw.differentiableAt (by simp)).hasFDerivAt] with w hw
  exact pressure_eq_neg_fderiv hw

private theorem eventuallyEq_chemicalPotential_fderiv {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N)) (i : Fin n) :
    ∀ᶠ w in 𝓝 (T, V, N),
      uncurryPotential (chemicalPotential A i) w =
        fderiv ℝ (uncurryPotential A) w (0, 0, Pi.single i 1) := by
  filter_upwards [(hA.eventually (by simp)).mono fun w hw ↦
    (hw.differentiableAt (by simp)).hasFDerivAt] with w hw
  exact chemicalPotential_eq_fderiv hw i

/-- If `uncurryPotential A` is `C^(m + 1)` at `(T, V, N)`, then `entropy A` is `C^m` there. -/
theorem contDiffAt_entropy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ (m + 1) (uncurryPotential A) (T, V, N)) :
    ContDiffAt ℝ m (uncurryPotential (entropy A)) (T, V, N) :=
  (contDiffAt_fderiv_apply_const hA (1, 0, 0)).neg.congr_of_eventuallyEq
    (eventuallyEq_entropy_fderiv (hA.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))))

/-- If `uncurryPotential A` is `C^(m + 1)` at `(T, V, N)`, then `pressure A` is `C^m` there. -/
theorem contDiffAt_pressure {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ (m + 1) (uncurryPotential A) (T, V, N)) :
    ContDiffAt ℝ m (uncurryPotential (pressure A)) (T, V, N) :=
  (contDiffAt_fderiv_apply_const hA (0, 1, 0)).neg.congr_of_eventuallyEq
    (eventuallyEq_pressure_fderiv (hA.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))))

/-- If `uncurryPotential A` is `C^(m + 1)` at `(T, V, N)`, then `chemicalPotential A i` is `C^m`
there. -/
theorem contDiffAt_chemicalPotential {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ (m + 1) (uncurryPotential A) (T, V, N)) (i : Fin n) :
    ContDiffAt ℝ m (uncurryPotential (chemicalPotential A i)) (T, V, N) :=
  (contDiffAt_fderiv_apply_const hA (0, 0, Pi.single i 1)).congr_of_eventuallyEq
    (eventuallyEq_chemicalPotential_fderiv
      (hA.of_le (by exact_mod_cast (le_add_self : (1 : ℕ∞) ≤ m + 1))) i)

/-- If `uncurryPotential A` is `C^(m + 1)` at `(T, V, N)`, then `internalEnergy A` is `C^m`
there. -/
theorem contDiffAt_internalEnergy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ (m + 1) (uncurryPotential A) (T, V, N)) :
    ContDiffAt ℝ m (uncurryPotential (internalEnergy A)) (T, V, N) :=
  (hA.of_le (le_add_of_nonneg_right zero_le)).add (contDiffAt_fst.mul (contDiffAt_entropy hA))

/-- Open-set `ContDiffOn` inheritance for `entropy`. -/
theorem contDiffOn_entropy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ (m + 1) (uncurryPotential A) Ω) :
    ContDiffOn ℝ m (uncurryPotential (entropy A)) Ω := fun _ hz ↦
  (contDiffAt_entropy (hA.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

/-- Open-set `ContDiffOn` inheritance for `pressure`. -/
theorem contDiffOn_pressure {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ (m + 1) (uncurryPotential A) Ω) :
    ContDiffOn ℝ m (uncurryPotential (pressure A)) Ω := fun _ hz ↦
  (contDiffAt_pressure (hA.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

/-- Open-set `ContDiffOn` inheritance for `chemicalPotential`. -/
theorem contDiffOn_chemicalPotential {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ (m + 1) (uncurryPotential A) Ω) (i : Fin n) :
    ContDiffOn ℝ m (uncurryPotential (chemicalPotential A i)) Ω := fun _ hz ↦
  (contDiffAt_chemicalPotential (hA.contDiffAt (hΩ.mem_nhds hz)) i).contDiffWithinAt

/-- Open-set `ContDiffOn` inheritance for `internalEnergy`. -/
theorem contDiffOn_internalEnergy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {m : ℕ∞}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ (m + 1) (uncurryPotential A) Ω) :
    ContDiffOn ℝ m (uncurryPotential (internalEnergy A)) Ω := fun _ hz ↦
  (contDiffAt_internalEnergy (hA.contDiffAt (hΩ.mem_nhds hz))).contDiffWithinAt

private theorem fderiv_apply_symm {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N))
    (u v : ℝ × ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w u) (T, V, N) v =
      fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w v) (T, V, N) u := by
  have hsymm : IsSymmSndFDerivAt ℝ (uncurryPotential A) (T, V, N) :=
    hA.isSymmSndFDerivAt (by simp)
  have hdf : HasFDerivAt (fderiv ℝ (uncurryPotential A))
      (fderiv ℝ (fderiv ℝ (uncurryPotential A)) (T, V, N)) (T, V, N) :=
    ((hA.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hu : fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w u) (T, V, N) v =
      fderiv ℝ (fderiv ℝ (uncurryPotential A)) (T, V, N) v u := by
    rw [(hdf.clm_apply (hasFDerivAt_const u (T, V, N))).fderiv]
    simp
  have hv : fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w v) (T, V, N) u =
      fderiv ℝ (fderiv ℝ (uncurryPotential A)) (T, V, N) u v := by
    rw [(hdf.clm_apply (hasFDerivAt_const v (T, V, N))).fderiv]
    simp
  rw [hu, hv, hsymm.eq v u]

private theorem hasFDerivAt_neg_fderiv_dir {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N))
    (g : ℝ × ℝ × (Fin n → ℝ) → ℝ) (v : ℝ × ℝ × (Fin n → ℝ))
    (hg : ∀ᶠ w in 𝓝 (T, V, N), g w = -fderiv ℝ (uncurryPotential A) w v) :
    HasFDerivAt g (-fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w v) (T, V, N)) (T, V, N) := by
  have hcd : ContDiffAt ℝ 1 (fun w ↦ -fderiv ℝ (uncurryPotential A) w v) (T, V, N) :=
    (contDiffAt_fderiv_apply_const (m := 1) hA v).neg
  simpa [fderiv_neg] using (hcd.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq hg

private theorem hasFDerivAt_pos_fderiv_dir {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N))
    (g : ℝ × ℝ × (Fin n → ℝ) → ℝ) (v : ℝ × ℝ × (Fin n → ℝ))
    (hg : ∀ᶠ w in 𝓝 (T, V, N), g w = fderiv ℝ (uncurryPotential A) w v) :
    HasFDerivAt g (fderiv ℝ (fun w ↦ fderiv ℝ (uncurryPotential A) w v) (T, V, N)) (T, V, N) :=
  ((contDiffAt_fderiv_apply_const (m := 1) hA v).differentiableAt
    one_ne_zero).hasFDerivAt.congr_of_eventuallyEq hg

/-- Exact **Maxwell relation** $\partial_V S = \partial_T P$ in `HasDerivAt` form for any $C^2$
Helmholtz potential. -/
theorem hasDerivAt_entropy_vol {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    HasDerivAt (fun v ↦ entropy A T v N) (deriv (fun t ↦ pressure A t V N) T) V := by
  have hA1 : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N) :=
    hA.of_le (by exact_mod_cast (by omega : 1 ≤ 2))
  have hS := hasFDerivAt_neg_fderiv_dir hA _ (1, 0, 0) (eventuallyEq_entropy_fderiv hA1)
  have hP := hasFDerivAt_neg_fderiv_dir hA _ (0, 1, 0) (eventuallyEq_pressure_fderiv hA1)
  have hSv := hasDerivAt_vol_of_hasFDerivAt (A := entropy A) hS
  have hPt := hasDerivAt_temp_of_hasFDerivAt (A := pressure A) hP
  rw [hPt.deriv]
  convert hSv using 1
  simp [fderiv_apply_symm hA (1, 0, 0) (0, 1, 0)]

/-- Derivative equation form of Maxwell's relation $\partial_V S = \partial_T P$. -/
theorem deriv_entropy_vol_eq_deriv_pressure_temp {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {T V : ℝ} {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    deriv (fun v ↦ entropy A T v N) V = deriv (fun t ↦ pressure A t V N) T :=
  (hasDerivAt_entropy_vol hA).deriv

/-- Exact **Maxwell relation** $\partial_{N_i} S = -\partial_T \mu_i$ in `HasDerivAt` form for any
$C^2$ Helmholtz potential. -/
theorem hasDerivAt_entropy_mole {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) (i : Fin n) :
    HasDerivAt (fun x ↦ entropy A T V (update N i x))
      (-deriv (fun t ↦ chemicalPotential A i t V N) T) (N i) := by
  have hA1 : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N) :=
    hA.of_le (by exact_mod_cast (by omega : 1 ≤ 2))
  have hS := hasFDerivAt_neg_fderiv_dir hA _ (1, 0, 0) (eventuallyEq_entropy_fderiv hA1)
  have hMu := hasFDerivAt_pos_fderiv_dir hA _ (0, 0, Pi.single i 1)
    (eventuallyEq_chemicalPotential_fderiv hA1 i)
  have hSn := hasDerivAt_mole_of_hasFDerivAt (A := entropy A) hS i
  have hMut := hasDerivAt_temp_of_hasFDerivAt (A := chemicalPotential A i) hMu
  rw [hMut.deriv]
  convert hSn using 1
  simp [fderiv_apply_symm hA (1, 0, 0) (0, 0, Pi.single i 1)]

/-- Derivative equation form of Maxwell's relation $\partial_{N_i} S = -\partial_T \mu_i$. -/
theorem deriv_entropy_mole_eq_neg_deriv_chemicalPotential_temp
    {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ} {N : Fin n → ℝ}
    (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) (i : Fin n) :
    deriv (fun x ↦ entropy A T V (update N i x)) (N i) =
      -deriv (fun t ↦ chemicalPotential A i t V N) T :=
  (hasDerivAt_entropy_mole hA i).deriv

/-- Exact **Maxwell relation** $\partial_{N_i} P = -\partial_V \mu_i$ in `HasDerivAt` form for any
$C^2$ Helmholtz potential. -/
theorem hasDerivAt_pressure_mole {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) (i : Fin n) :
    HasDerivAt (fun x ↦ pressure A T V (update N i x))
      (-deriv (fun v ↦ chemicalPotential A i T v N) V) (N i) := by
  have hA1 : ContDiffAt ℝ 1 (uncurryPotential A) (T, V, N) :=
    hA.of_le (by exact_mod_cast (by omega : 1 ≤ 2))
  have hP := hasFDerivAt_neg_fderiv_dir hA _ (0, 1, 0) (eventuallyEq_pressure_fderiv hA1)
  have hMu := hasFDerivAt_pos_fderiv_dir hA _ (0, 0, Pi.single i 1)
    (eventuallyEq_chemicalPotential_fderiv hA1 i)
  have hPn := hasDerivAt_mole_of_hasFDerivAt (A := pressure A) hP i
  have hMuv := hasDerivAt_vol_of_hasFDerivAt (A := chemicalPotential A i) hMu
  rw [hMuv.deriv]
  convert hPn using 1
  simp [fderiv_apply_symm hA (0, 1, 0) (0, 0, Pi.single i 1)]

/-- Full Fréchet differentiability of `uncurryPotential (entropy A)` at any $C^2$ point, expressed
in terms of $\partial_T S$, $\partial_T P$, and $-\partial_T \mu_i$. -/
theorem hasFDerivAt_entropy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    HasFDerivAt (uncurryPotential (entropy A))
      ((deriv (fun t ↦ entropy A t V N) T) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((deriv (fun t ↦ pressure A t V N) T) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, (-deriv (fun t ↦ chemicalPotential A i t V N) T) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (T, V, N) := by
  have hL := ((contDiffAt_entropy (m := 1) hA).differentiableAt one_ne_zero).hasFDerivAt
  refine hasFDerivAt_of_basis hL ?_ ?_ ?_
  · rw [← (hasDerivAt_temp_of_hasFDerivAt hL).deriv]
  · rw [← (hasDerivAt_vol_of_hasFDerivAt hL).deriv, (hasDerivAt_entropy_vol hA).deriv]
  · intro i
    rw [← (hasDerivAt_mole_of_hasFDerivAt hL i).deriv, (hasDerivAt_entropy_mole hA i).deriv]

/-- Temperature slice derivative of internal energy: $\partial_T U = T\,\partial_T S$. -/
theorem hasDerivAt_internalEnergy_temp {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    HasDerivAt (fun t ↦ internalEnergy A t V N) (T * deriv (fun t ↦ entropy A t V N) T) T := by
  have hAt := hasDerivAt_temp_neg_entropy ((hA.differentiableAt (by simp)).hasFDerivAt)
  have hSL := ((contDiffAt_entropy (m := 1) hA).differentiableAt one_ne_zero).hasFDerivAt
  have hSt : HasDerivAt (fun t ↦ entropy A t V N) (deriv (fun t ↦ entropy A t V N) T) T :=
    (hasDerivAt_temp_of_hasFDerivAt hSL).differentiableAt.hasDerivAt
  convert hAt.add ((hasDerivAt_id' T).mul hSt) using 1
  · ext t; simp [internalEnergy_def]
  · ring

/-- Fundamental identity $C_v = T\,\partial_T S$ relating isochoric heat capacity and entropy. -/
theorem isochoricHeatCapacity_eq {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    isochoricHeatCapacity A T V N = T * deriv (fun t ↦ entropy A t V N) T := by
  rw [isochoricHeatCapacity_def, (hasDerivAt_internalEnergy_temp hA).deriv]

/-- Volume slice derivative of internal energy: $\partial_V U = T\,\partial_T P - P$. -/
theorem hasDerivAt_internalEnergy_vol {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    HasDerivAt (fun v ↦ internalEnergy A T v N)
      (T * deriv (fun t ↦ pressure A t V N) T - pressure A T V N) V := by
  have hAv := hasDerivAt_vol_neg_pressure ((hA.differentiableAt (by simp)).hasFDerivAt)
  have hSv := (hasDerivAt_entropy_vol hA).const_mul T
  convert hAv.add hSv using 1
  · ext v; simp [internalEnergy_def]
  · ring

/-- Mole-number slice derivative of internal energy:
$\partial_{N_i} U = \mu_i - T\,\partial_T \mu_i$. -/
theorem hasDerivAt_internalEnergy_mole {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) (i : Fin n) :
    HasDerivAt (fun x ↦ internalEnergy A T V (update N i x))
      (chemicalPotential A i T V N - T * deriv (fun t ↦ chemicalPotential A i t V N) T) (N i) := by
  have hAn := hasDerivAt_mole_chemicalPotential ((hA.differentiableAt (by simp)).hasFDerivAt) i
  have hSn := (hasDerivAt_entropy_mole hA i).const_mul T
  convert hAn.add hSn using 1
  · ext x; simp [internalEnergy_def]
  · ring

/-- Full Fréchet differentiability of `uncurryPotential (internalEnergy A)` at any $C^2$ point,
expressed in terms of $C_v$, $T\,\partial_T P - P$, and $\mu_i - T\,\partial_T \mu_i$. -/
theorem hasFDerivAt_internalEnergy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {T V : ℝ}
    {N : Fin n → ℝ} (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T, V, N)) :
    HasFDerivAt (uncurryPotential (internalEnergy A))
      ((isochoricHeatCapacity A T V N) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((T * deriv (fun t ↦ pressure A t V N) T - pressure A T V N) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n,
          (chemicalPotential A i T V N - T * deriv (fun t ↦ chemicalPotential A i t V N) T) •
            ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
              ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (T, V, N) := by
  have hL := ((contDiffAt_internalEnergy (m := 1) hA).differentiableAt one_ne_zero).hasFDerivAt
  refine hasFDerivAt_of_basis hL ?_ ?_ ?_
  · rw [← (hasDerivAt_temp_of_hasFDerivAt hL).deriv, ← isochoricHeatCapacity_def]
  · rw [← (hasDerivAt_vol_of_hasFDerivAt hL).deriv, (hasDerivAt_internalEnergy_vol hA).deriv]
  · intro i
    rw [← (hasDerivAt_mole_of_hasFDerivAt hL i).deriv,
      (hasDerivAt_internalEnergy_mole hA i).deriv]

end SmoothnessAndMaxwell

/-! ### 3. Positive Homogeneity and Euler Extensivity -/

section Extensivity

variable {n : ℕ}

/-- Extensivity predicate for a Helmholtz potential $A(T, V, \mathbf{N})$ on a state subset
$\Omega \subseteq \mathbb{R} \times \mathbb{R} \times (\mathrm{Fin}\, n \to \mathbb{R})$:
rescaling the extensive variables $(V, \mathbf{N})$ by $c > 0$ keeps the state inside $\Omega$
and scales $A$ linearly by $c$. -/
@[expose]
def IsExtensivePotentialOn (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ω : Set (ℝ × ℝ × (Fin n → ℝ))) : Prop :=
  ∀ ⦃T V : ℝ⦄ ⦃N : Fin n → ℝ⦄, (T, V, N) ∈ Ω → ∀ ⦃c : ℝ⦄, 0 < c →
    (T, c * V, c • N) ∈ Ω ∧ A T (c * V) (c • N) = c * A T V N

/-- Definitional unfolding for `PaperLib.Thermodynamics.IsExtensivePotentialOn`. -/
theorem isExtensivePotentialOn_def (A : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (Ω : Set (ℝ × ℝ × (Fin n → ℝ))) :
    IsExtensivePotentialOn A Ω ↔
      ∀ ⦃T V : ℝ⦄ ⦃N : Fin n → ℝ⦄, (T, V, N) ∈ Ω → ∀ ⦃c : ℝ⦄, 0 < c →
        (T, c * V, c • N) ∈ Ω ∧ A T (c * V) (c • N) = c * A T V N := by
  exact Iff.rfl

/-- Rescaling invariance of the domain for an extensive potential. -/
theorem IsExtensivePotentialOn.mem_smul {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω) {c : ℝ} (hc : 0 < c) :
    (T, c * V, c • N) ∈ Ω :=
  (hExt hz hc).1

/-- Degree-$1$ homogeneity equation for an extensive potential. -/
theorem IsExtensivePotentialOn.map_smul {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω) {c : ℝ} (hc : 0 < c) :
    A T (c * V) (c • N) = c * A T V N :=
  (hExt hz hc).2

/-- Addition preserves `IsExtensivePotentialOn`. -/
theorem IsExtensivePotentialOn.add {A B : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))}
    (hA : IsExtensivePotentialOn A Ω) (hB : IsExtensivePotentialOn B Ω) :
    IsExtensivePotentialOn (fun T V N ↦ A T V N + B T V N) Ω := fun T V N hmem c hc ↦ by
  refine ⟨hA.mem_smul hmem hc, ?_⟩
  dsimp only
  rw [hA.map_smul hmem hc, hB.map_smul hmem hc]
  ring

/-- Scalar multiplication preserves `IsExtensivePotentialOn`. -/
theorem IsExtensivePotentialOn.const_smul {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hA : IsExtensivePotentialOn A Ω) (a : ℝ) :
    IsExtensivePotentialOn (fun T V N ↦ a * A T V N) Ω := fun T V N hmem c hc ↦ by
  refine ⟨hA.mem_smul hmem hc, ?_⟩
  dsimp only
  rw [hA.map_smul hmem hc]
  ring

/-- **Euler's homogeneous function identity** for an extensive Helmholtz potential:
$A(T, V, \mathbf{N}) = -P\,V + \sum_i \mu_i\,N_i$. -/
theorem helmholtz_eq_euler {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N)) :
    A T V N = -pressure A T V N * V + ∑ i : Fin n, chemicalPotential A i T V N * N i := by
  have hray1 : HasDerivAt (fun c : ℝ ↦ c * A T V N) (A T V N) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (A T V N)
  have hcurve : HasDerivAt (fun c : ℝ ↦ (T, c * V, c • N)) ((0 : ℝ), V, N) 1 := by
    have hV : HasDerivAt (fun c : ℝ ↦ c * V) V 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const V
    have hN : HasDerivAt (fun c : ℝ ↦ c • N) N 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const N
    exact (hasDerivAt_const (1 : ℝ) T).prodMk (hV.prodMk hN)
  have hray2 : HasDerivAt (fun c : ℝ ↦ A T (c * V) (c • N))
      (fderiv ℝ (uncurryPotential A) (T, V, N) (0, V, N)) 1 := by
    have hA' : HasFDerivAt (uncurryPotential A) (fderiv ℝ (uncurryPotential A) (T, V, N))
        (T, (1 : ℝ) * V, (1 : ℝ) • N) := by
      simpa [one_mul, one_smul] using hA.hasFDerivAt
    convert hA'.comp_hasDerivAt 1 hcurve using 1
    rfl
  have heq : (fun c : ℝ ↦ A T (c * V) (c • N)) =ᶠ[𝓝 1] fun c ↦ c * A T V N := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with c hc
    exact hExt.map_smul hz hc
  have hderivEq := (hray2.congr_of_eventuallyEq heq.symm).unique hray1
  have happ := hasFDerivAt_apply_eq_thermo hA.hasFDerivAt 0 V N
  simp only [mul_zero, zero_sub] at happ
  linarith

/-- **Euler internal energy identity**:
$U(T, V, \mathbf{N}) = T\,S - P\,V + \sum_i \mu_i\,N_i$. -/
theorem internalEnergy_eq_euler {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N)) :
    internalEnergy A T V N =
      T * entropy A T V N - pressure A T V N * V +
        ∑ i : Fin n, chemicalPotential A i T V N * N i := by
  rw [internalEnergy_def, helmholtz_eq_euler hExt hz hA]
  ring

/-- **Fundamental entropy Euler identity**: for $T \neq 0$,
$S(T, V, \mathbf{N}) = \frac{U}{T} + \frac{P V}{T} - \sum_i \frac{\mu_i}{T} N_i$. -/
theorem entropy_eq_euler {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N)) (hT : T ≠ 0) :
    entropy A T V N =
      internalEnergy A T V N / T + pressure A T V N * V / T -
        ∑ i : Fin n, (chemicalPotential A i T V N / T) * N i := by
  have hU := internalEnergy_eq_euler hExt hz hA
  have hsum : ∑ i : Fin n, (chemicalPotential A i T V N / T) * N i =
      (∑ i : Fin n, chemicalPotential A i T V N * N i) / T := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring
  rw [hsum, hU]
  field_simp [hT]
  ring

/-- Extensivity of entropy: $S(T, c V, c \mathbf{N}) = c\,S(T, V, \mathbf{N})$ for $c > 0$. -/
theorem entropy_smul_of_isExtensive {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω) (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N))
    {c : ℝ} (hc : 0 < c) :
    entropy A T (c * V) (c • N) = c * entropy A T V N := by
  have hev : (fun t ↦ A t (c * V) (c • N)) =ᶠ[𝓝 T] fun t ↦ c * A t V N := by
    have hcont : ContinuousAt (fun t ↦ (t, V, N)) T :=
      continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
    filter_upwards [hcont.preimage_mem_nhds (hΩ.mem_nhds hz)] with t ht
    exact hExt.map_smul ht hc
  have hAt := hasDerivAt_temp_neg_entropy hA.hasFDerivAt
  rw [entropy_def, ((hAt.const_mul c).congr_of_eventuallyEq hev).deriv]
  ring

/-- Intensivity (degree-$0$ homogeneity) of pressure:
$P(T, c V, c \mathbf{N}) = P(T, V, \mathbf{N})$ for $c > 0$. -/
theorem pressure_smul_of_isExtensive {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω) (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N))
    {c : ℝ} (hc : 0 < c) :
    pressure A T (c * V) (c • N) = pressure A T V N := by
  have hev : ∀ᶠ v in 𝓝 (c * V), A T v (c • N) = c * A T (c⁻¹ * v) N := by
    have hcont : ContinuousAt (fun v ↦ (T, c⁻¹ * v, N)) (c * V) :=
      continuousAt_const.prodMk ((continuous_const.mul continuous_id).continuousAt.prodMk
        continuousAt_const)
    have hmem : (T, c⁻¹ * (c * V), N) ∈ Ω := by simpa [inv_mul_cancel_left₀ hc.ne'] using hz
    filter_upwards [hcont.preimage_mem_nhds (hΩ.mem_nhds hmem)] with v hv
    have hscaled := hExt.map_smul hv hc
    rwa [mul_inv_cancel_left₀ hc.ne'] at hscaled
  have hAv' : HasDerivAt (fun v ↦ A T v N) (-pressure A T V N) (c⁻¹ * (c * V)) := by
    simpa [inv_mul_cancel_left₀ hc.ne'] using hasDerivAt_vol_neg_pressure hA.hasFDerivAt
  have hlin : HasDerivAt (fun v : ℝ ↦ c⁻¹ * v) c⁻¹ (c * V) := by
    simpa only [mul_one] using (hasDerivAt_id' (c * V)).const_mul c⁻¹
  have hcomp : HasDerivAt (fun v ↦ c * A T (c⁻¹ * v) N) (-pressure A T V N) (c * V) := by
    have hbase := (hAv'.comp (c * V) hlin).const_mul c
    rwa [show c * (-pressure A T V N * c⁻¹) = -pressure A T V N by field_simp [hc.ne']] at hbase
  rw [pressure_def, (hcomp.congr_of_eventuallyEq hev).deriv, neg_neg]

/-- Intensivity (degree-$0$ homogeneity) of chemical potentials:
$\mu_i(T, c V, c \mathbf{N}) = \mu_i(T, V, \mathbf{N})$ for $c > 0$. -/
theorem chemicalPotential_smul_of_isExtensive {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω) (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N))
    (i : Fin n) {c : ℝ} (hc : 0 < c) :
    chemicalPotential A i T (c * V) (c • N) = chemicalPotential A i T V N := by
  have hev : ∀ᶠ x in 𝓝 (c * N i),
      A T (c * V) (update (c • N) i x) = c * A T V (update N i (c⁻¹ * x)) := by
    have hupd : ContinuousAt (fun x : ℝ ↦ update N i (c⁻¹ * x)) (c * N i) := by
      refine continuousAt_pi.mpr fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp only [update_self]
        exact (continuous_const.mul continuous_id).continuousAt
      · simpa [update_of_ne hji] using continuousAt_const (x := c * N i) (y := N j)
    have hcont : ContinuousAt (fun x ↦ (T, V, update N i (c⁻¹ * x))) (c * N i) :=
      continuousAt_const.prodMk (continuousAt_const.prodMk hupd)
    have hmem : (T, V, update N i (c⁻¹ * (c * N i))) ∈ Ω := by
      simpa [inv_mul_cancel_left₀ hc.ne', update_eq_self] using hz
    filter_upwards [hcont.preimage_mem_nhds (hΩ.mem_nhds hmem)] with x hx
    have hscaled := hExt.map_smul hx hc
    have hupdate : c • update N i (c⁻¹ * x) = update (c • N) i x := by
      ext j
      rcases eq_or_ne j i with rfl | hji <;> simp [mul_inv_cancel_left₀ hc.ne', update_of_ne, *]
    rwa [hupdate] at hscaled
  have hAn' : HasDerivAt (fun x ↦ A T V (update N i x))
      (chemicalPotential A i T V N) (c⁻¹ * (c * N i)) := by
    simpa [inv_mul_cancel_left₀ hc.ne'] using hasDerivAt_mole_chemicalPotential hA.hasFDerivAt i
  have hlin : HasDerivAt (fun x : ℝ ↦ c⁻¹ * x) c⁻¹ (c * N i) := by
    simpa only [mul_one] using (hasDerivAt_id' (c * N i)).const_mul c⁻¹
  have hcomp : HasDerivAt (fun x ↦ c * A T V (update N i (c⁻¹ * x)))
      (chemicalPotential A i T V N) (c * N i) := by
    have hbase := (hAn'.comp (c * N i) hlin).const_mul c
    rwa [show c * (chemicalPotential A i T V N * c⁻¹) =
      chemicalPotential A i T V N by field_simp [hc.ne']] at hbase
  rw [chemicalPotential_def]
  simpa using (hcomp.congr_of_eventuallyEq hev).deriv

/-- Extensivity of internal energy:
$U(T, c V, c \mathbf{N}) = c\,U(T, V, \mathbf{N})$ for $c > 0$. -/
theorem internalEnergy_smul_of_isExtensive {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω) (hExt : IsExtensivePotentialOn A Ω)
    {T V : ℝ} {N : Fin n → ℝ} (hz : (T, V, N) ∈ Ω)
    (hA : DifferentiableAt ℝ (uncurryPotential A) (T, V, N))
    {c : ℝ} (hc : 0 < c) :
    internalEnergy A T (c * V) (c • N) = c * internalEnergy A T V N := by
  rw [internalEnergy_def, internalEnergy_def, hExt.map_smul hz hc,
    entropy_smul_of_isExtensive hΩ hExt hz hA hc]
  ring

end Extensivity

/-! ### 4. Isoenergetic Temperature Inversion (UVN to TVN) -/

section TemperatureInversion

variable {n : ℕ}

/-- **UVN entropy chain rule**: if `τ : ℝ × ℝ × (Fin n → ℝ) → ℝ` solves the internal energy
equation $U(\tau(U, V, \mathbf{N}), V, \mathbf{N}) = U$ near $(U_0, V_0, \mathbf{N}_0)$
with $\tau(U_0, V_0, \mathbf{N}_0) = T_0 \neq 0$, then $S_{\mathrm{UVN}}(U, V, \mathbf{N}) =
S(\tau(U, V, \mathbf{N}), V, \mathbf{N})$ has Fréchet derivative
$(dU, dV, dN) \mapsto (1/T_0)\,dU + (P_0/T_0)\,dV - \sum_i (\mu_{i,0}/T_0)\,dN_i$. -/
theorem hasFDerivAt_uvnEntropy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {τ : ℝ × ℝ × (Fin n → ℝ) → ℝ} {U₀ V₀ T₀ : ℝ} {N₀ : Fin n → ℝ}
    (hτ0 : τ (U₀, V₀, N₀) = T₀) (hT₀ : T₀ ≠ 0)
    (hτ_diff : DifferentiableAt ℝ τ (U₀, V₀, N₀))
    (hinv : ∀ᶠ w : ℝ × ℝ × (Fin n → ℝ) in 𝓝 (U₀, V₀, N₀),
      internalEnergy A (τ w) w.2.1 w.2.2 = w.1)
    (hA : ContDiffAt ℝ 2 (uncurryPotential A) (T₀, V₀, N₀)) :
    HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ entropy A (τ w) w.2.1 w.2.2)
      ((1 / T₀) • ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ)) +
        ((pressure A T₀ V₀ N₀ / T₀) •
          (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))) +
        ∑ i : Fin n, (-chemicalPotential A i T₀ V₀ N₀ / T₀) •
          ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (U₀, V₀, N₀) := by
  let g : ℝ × ℝ × (Fin n → ℝ) → ℝ × ℝ × (Fin n → ℝ) := fun w ↦ (τ w, w.2.1, w.2.2)
  have hg : HasFDerivAt g
      ((fderiv ℝ τ (U₀, V₀, N₀)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ)))).prod
          ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))))))
      (U₀, V₀, N₀) :=
    hτ_diff.hasFDerivAt.prodMk
      ((ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))) |>.hasFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin n → ℝ))) |>.hasFDerivAt))
  have hg0 : g (U₀, V₀, N₀) = (T₀, V₀, N₀) := by simp [g, hτ0]
  have hS0 := hasFDerivAt_entropy hA
  have hU0 := hasFDerivAt_internalEnergy hA
  have hScomp := (by rwa [hg0] : HasFDerivAt (uncurryPotential (entropy A)) _ (g (U₀, V₀, N₀))).comp
    (U₀, V₀, N₀) hg
  have hUcomp := (by rwa [hg0] : HasFDerivAt (uncurryPotential (internalEnergy A)) _
    (g (U₀, V₀, N₀))).comp (U₀, V₀, N₀) hg
  have hUeq :
      (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ uncurryPotential (internalEnergy A) (g w)) =ᶠ[𝓝 (U₀, V₀, N₀)]
        fun w ↦ w.1 := by
    filter_upwards [hinv] with w hw
    exact hw
  have hUfst : HasFDerivAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ w.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ))) (U₀, V₀, N₀) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin n → ℝ))).hasFDerivAt
  have hUderivEq := (hUcomp.congr_of_eventuallyEq hUeq.symm).unique hUfst
  refine hScomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dU, dV, dN⟩ ↦ ?_)
  have hUd := congr_arg (fun φ : (ℝ × ℝ × (Fin n → ℝ)) →L[ℝ] ℝ ↦ φ (dU, dV, dN)) hUderivEq
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul, isochoricHeatCapacity_eq hA] at hUd ⊢
  set dτ := fderiv ℝ τ (U₀, V₀, N₀) (dU, dV, dN)
  set S_T := deriv (fun t ↦ entropy A t V₀ N₀) T₀
  set P_T := deriv (fun t ↦ pressure A t V₀ N₀) T₀
  set μ_T := fun i ↦ deriv (fun t ↦ chemicalPotential A i t V₀ N₀) T₀
  have hsumMul : (∑ i : Fin n, (chemicalPotential A i T₀ V₀ N₀ - T₀ * μ_T i) * dN i) =
      (∑ i : Fin n, chemicalPotential A i T₀ V₀ N₀ * dN i) -
        T₀ * (∑ i : Fin n, μ_T i * dN i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum1 : (∑ i : Fin n, (-μ_T i) * dN i) = -(∑ i : Fin n, μ_T i * dN i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 : (∑ i : Fin n, (-chemicalPotential A i T₀ V₀ N₀ / T₀) * dN i) =
      -(∑ i : Fin n, chemicalPotential A i T₀ V₀ N₀ * dN i) / T₀ := by
    rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring
  rw [hsumMul] at hUd
  rw [hsum1, hsum2]
  have hcancel : T₀ * (S_T * dτ) = dU - (T₀ * P_T - pressure A T₀ V₀ N₀) * dV -
      ((∑ i : Fin n, chemicalPotential A i T₀ V₀ N₀ * dN i) - T₀ * ∑ i : Fin n, μ_T i * dN i) := by
    linarith [hUd]
  calc
    S_T * dτ + P_T * dV + -(∑ i : Fin n, μ_T i * dN i)
        = (T₀ * (S_T * dτ) + T₀ * P_T * dV - T₀ * ∑ i : Fin n, μ_T i * dN i) / T₀ := by
          field_simp [hT₀]
          ring
    _ = (dU + pressure A T₀ V₀ N₀ * dV -
          ∑ i : Fin n, chemicalPotential A i T₀ V₀ N₀ * dN i) / T₀ := by
          rw [hcancel]
          ring
    _ = 1 / T₀ * dU + pressure A T₀ V₀ N₀ / T₀ * dV +
          -(∑ i : Fin n, chemicalPotential A i T₀ V₀ N₀ * dN i) / T₀ := by
          ring

/-- **Local $C^1$ existence of the isoenergetic inverse temperature map**: if $A$ is $C^2$ on an
open domain $\Omega$, $(T_0, V_0, \mathbf{N}_0) \in \Omega$, and
$C_v(T_0, V_0, \mathbf{N}_0) \neq 0$, then on an open neighborhood $W$ of
$(U_0, V_0, \mathbf{N}_0)$ there exists a $C^1$ map $\tau$ inverting
$T \mapsto U(T, V, \mathbf{N})$. -/
theorem exists_isOpen_uvnTemp {A : ℝ → ℝ → (Fin n → ℝ) → ℝ}
    {Ω : Set (ℝ × ℝ × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 2 (uncurryPotential A) Ω)
    {T₀ V₀ : ℝ} {N₀ : Fin n → ℝ} (hz₀ : (T₀, V₀, N₀) ∈ Ω)
    (hCv : isochoricHeatCapacity A T₀ V₀ N₀ ≠ 0) :
    ∃ W : Set (ℝ × ℝ × (Fin n → ℝ)), ∃ τ : ℝ × ℝ × (Fin n → ℝ) → ℝ,
      IsOpen W ∧ (internalEnergy A T₀ V₀ N₀, V₀, N₀) ∈ W ∧
      ContDiffOn ℝ 1 τ W ∧ τ (internalEnergy A T₀ V₀ N₀, V₀, N₀) = T₀ ∧
      ∀ w ∈ W, (τ w, w.2.1, w.2.2) ∈ Ω ∧ internalEnergy A (τ w) w.2.1 w.2.2 = w.1 := by
  let S_dom : Set ((ℝ × ℝ × (Fin n → ℝ)) × ℝ) := {p | (p.2, p.1.2.1, p.1.2.2) ∈ Ω}
  have hS_open : IsOpen S_dom :=
    hΩ.preimage (continuous_snd.prodMk (continuous_fst.snd.fst.prodMk continuous_fst.snd.snd))
  let F : (ℝ × ℝ × (Fin n → ℝ)) × ℝ → ℝ :=
    fun p ↦ uncurryPotential (internalEnergy A) (p.2, p.1.2.1, p.1.2.2) - p.1.1
  have hF_cd : ContDiffOn ℝ 1 F S_dom := by
    have hUcd : ContDiffOn ℝ 1 (uncurryPotential (internalEnergy A)) Ω :=
      contDiffOn_internalEnergy (m := 1) hΩ hA
    have hproj : ContDiffOn ℝ 1
        (fun p : (ℝ × ℝ × (Fin n → ℝ)) × ℝ ↦ (p.2, p.1.2.1, p.1.2.2)) S_dom :=
      (contDiff_snd.prodMk (contDiff_fst.snd.fst.prodMk contDiff_fst.snd.snd)).contDiffOn
    exact (hUcd.comp hproj (fun _ hp ↦ hp)).sub contDiff_fst.fst.contDiffOn
  let u₀ : (ℝ × ℝ × (Fin n → ℝ)) × ℝ := ((internalEnergy A T₀ V₀ N₀, V₀, N₀), T₀)
  have hu₀ : u₀ ∈ S_dom := hz₀
  have hF_at : ContDiffAt ℝ 2 (uncurryPotential A) (T₀, V₀, N₀) := hA.contDiffAt (hΩ.mem_nhds hz₀)
  have hFinr : HasFDerivAt (fun t ↦ F (u₀.1, t))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (isochoricHeatCapacity A T₀ V₀ N₀)) T₀ := by
    have ht : HasDerivAt (fun t ↦ internalEnergy A t V₀ N₀ - u₀.1.1)
        (isochoricHeatCapacity A T₀ V₀ N₀) T₀ := by
      rw [isochoricHeatCapacity_eq hF_at]
      exact (hasDerivAt_internalEnergy_temp hF_at).sub_const u₀.1.1
    exact ht.hasFDerivAt
  have hFdiff : HasFDerivAt F (fderiv ℝ F u₀) u₀ :=
    ((hF_cd.contDiffAt (hS_open.mem_nhds hu₀)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun t ↦ F (u₀.1, t))
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × (Fin n → ℝ)) ℝ) T₀ :=
    hFdiff.comp T₀ ((hasFDerivAt_const u₀.1 T₀).prodMk (hasFDerivAt_id T₀))
  have hEqInr : fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × (Fin n → ℝ)) ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (isochoricHeatCapacity A T₀ V₀ N₀) :=
    hcomp.unique hFinr
  have hInv :
      (fderiv ℝ F u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × (Fin n → ℝ)) ℝ).IsInvertible := by
    rw [hEqInr]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (isochoricHeatCapacity A T₀ V₀ N₀)⁻¹)
      (ContinuousLinearMap.ext fun x ↦ by
        simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def, hCv])
      (ContinuousLinearMap.ext fun x ↦ by
        simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def, hCv])
  obtain ⟨U, hU_open, hu₀_mem, hτ_cd⟩ :=
    hF_cd.exists_isOpen_contDiffOn_implicitFunction hS_open hu₀ one_ne_zero hInv
  let φ := (hF_cd.contDiffAt (hS_open.mem_nhds hu₀)).implicitFunction one_ne_zero hInv
  have hF_zero : F u₀ = 0 := by simp [F, u₀]
  have hφ_at0 : φ u₀.1 = T₀ :=
    (hF_cd.contDiffAt (hS_open.mem_nhds hu₀)).implicitFunction_apply_self one_ne_zero hInv
  have hcont_lift : ContinuousAt (fun w : ℝ × ℝ × (Fin n → ℝ) ↦ (φ w, w.2.1, w.2.2)) u₀.1 := by
    have hφ_c : ContinuousAt φ u₀.1 := hτ_cd.continuousOn.continuousAt (hU_open.mem_nhds hu₀_mem)
    exact hφ_c.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd)
  have hmem_dom : ∀ᶠ w in 𝓝 u₀.1, (φ w, w.2.1, w.2.2) ∈ Ω :=
    hcont_lift.preimage_mem_nhds (by simpa [hφ_at0, u₀] using hΩ.mem_nhds hz₀)
  have hsolve : ∀ᶠ w in 𝓝 u₀.1, F (w, φ w) = F u₀ :=
    (hF_cd.contDiffAt (hS_open.mem_nhds hu₀)).eventually_apply_implicitFunction one_ne_zero hInv
  obtain ⟨V, hV_sub, hV_open, hVu⟩ := mem_nhds_iff.mp (hmem_dom.and hsolve)
  refine ⟨U ∩ V, φ, hU_open.inter hV_open, ⟨hu₀_mem, hVu⟩, hτ_cd.mono Set.inter_subset_left,
    hφ_at0, fun w hw ↦ ?_⟩
  obtain ⟨hmem, hfeq⟩ := hV_sub hw.2
  refine ⟨hmem, ?_⟩
  have h0 : F (w, φ w) = 0 := hfeq.trans hF_zero
  dsimp [F, uncurryPotential] at h0
  linarith

/-- If $C_v(t, V, \mathbf{N}) > 0$ on $(a, b)$ and $t \mapsto U(t, V, \mathbf{N})$ is continuous on
$[a, b]$, then $t \mapsto U(t, V, \mathbf{N})$ is strictly increasing on $[a, b]$. -/
theorem strictMonoOn_internalEnergy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {a b V : ℝ} {N : Fin n → ℝ}
    (hcont : ContinuousOn (fun t ↦ internalEnergy A t V N) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ internalEnergy A s V N) (isochoricHeatCapacity A t V N) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < isochoricHeatCapacity A t V N) :
    StrictMonoOn (fun t ↦ internalEnergy A t V N) (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
    (fun t ht ↦ (hderiv t (interior_Icc (a := a) (b := b) ▸ ht)).hasDerivWithinAt)
    (fun t ht ↦ hpos t (interior_Icc (a := a) (b := b) ▸ ht))

/-- Global existence and uniqueness of temperature $T \in [a, b]$ solving
$U(T, V, \mathbf{N}) = U^\star$ whenever $C_v > 0$ on $(a, b)$. -/
theorem existsUnique_temp_of_internalEnergy {A : ℝ → ℝ → (Fin n → ℝ) → ℝ} {a b V Ustar : ℝ}
    {N : Fin n → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun t ↦ internalEnergy A t V N) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ internalEnergy A s V N) (isochoricHeatCapacity A t V N) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < isochoricHeatCapacity A t V N)
    (hU : Ustar ∈ Icc (internalEnergy A a V N) (internalEnergy A b V N)) :
    ∃! T : ℝ, T ∈ Icc a b ∧ internalEnergy A T V N = Ustar := by
  have hmono := strictMonoOn_internalEnergy hcont hderiv hpos
  obtain ⟨T, hT, hUT⟩ := intermediate_value_Icc hab hcont hU
  dsimp only at hUT
  refine ⟨T, ⟨hT, hUT⟩, fun T' ⟨hT', hUT'⟩ ↦ ?_⟩
  rcases lt_trichotomy T' T with hlt | rfl | hgt
  · have hltU : internalEnergy A T' V N < internalEnergy A T V N := hmono hT' hT hlt
    rw [hUT, hUT'] at hltU
    exact absurd hltU (lt_irrefl _)
  · rfl
  · have hgtU : internalEnergy A T V N < internalEnergy A T' V N := hmono hT hT' hgt
    rw [hUT, hUT'] at hgtU
    exact absurd hgtU (lt_irrefl _)

end TemperatureInversion

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {n : ℕ}

/-- Explicit multicomponent constant-heat-capacity ideal-gas Helmholtz potential on the positive
octant $(T > 0, V > 0, N_i > 0)$:
$A^{\mathrm{ig}}(T, V, \mathbf{N}) = \sum_i N_i \bigl(u_0 + c_v (T - T_0) -
T (s_0 + c_v \ln(T/T_0) + R \ln(V / N_i))\bigr)$. -/
noncomputable def idealGasHelmholtz (R cᵥ T₀ s₀ u₀ T V : ℝ) (N : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n,
    N i * (u₀ + cᵥ * (T - T₀) -
      T * (s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (V / N i)))

/-- Definitional unfolding for `PaperLib.Thermodynamics.idealGasHelmholtz`. -/
theorem idealGasHelmholtz_def (R cᵥ T₀ s₀ u₀ T V : ℝ) (N : Fin n → ℝ) :
    idealGasHelmholtz R cᵥ T₀ s₀ u₀ T V N =
      ∑ i : Fin n,
        N i * (u₀ + cᵥ * (T - T₀) -
          T * (s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (V / N i))) := by rfl

/-- On the open positive state cone $\{T > 0, V > 0, \forall i, N_i > 0\}$,
`idealGasHelmholtz` is extensive of degree $1$. -/
theorem isExtensivePotentialOn_idealGasHelmholtz (R cᵥ T₀ s₀ u₀ : ℝ) :
    IsExtensivePotentialOn (idealGasHelmholtz (n := n) R cᵥ T₀ s₀ u₀)
      {z | 0 < z.1 ∧ 0 < z.2.1 ∧ ∀ i, 0 < z.2.2 i} := by
  rintro T V N ⟨hT, hV, hN⟩ c hc
  refine ⟨⟨hT, mul_pos hc hV, fun i ↦ mul_pos hc (hN i)⟩, ?_⟩
  simp only [idealGasHelmholtz_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_mul_left V (N i) hc.ne']
  ring

/-- On the open positive state cone $\{T > 0, V > 0, \forall i, N_i > 0\}$ with $T_0 > 0$,
`idealGasHelmholtz` is $C^\infty$ (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_idealGasHelmholtz {R cᵥ T₀ s₀ u₀ : ℝ} (hT₀ : 0 < T₀) :
    ContDiffOn ℝ ⊤ (uncurryPotential (idealGasHelmholtz (n := n) R cᵥ T₀ s₀ u₀))
      {z | 0 < z.1 ∧ 0 < z.2.1 ∧ ∀ i, 0 < z.2.2 i} := by
  let Ω : Set (ℝ × ℝ × (Fin n → ℝ)) := {z | 0 < z.1 ∧ 0 < z.2.1 ∧ ∀ j, 0 < z.2.2 j}
  have hid : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z) Ω := contDiffOn_id
  have hT : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.1) Ω := hid.fst
  have hV : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.2.1) Ω := hid.snd.fst
  change ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ ∑ i : Fin n,
    z.2.2 i * (u₀ + cᵥ * (z.1 - T₀) -
      z.1 * (s₀ + cᵥ * Real.log (z.1 / T₀) + R * Real.log (z.2.1 / z.2.2 i)))) Ω
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hN : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ z.2.2 i) Ω :=
    contDiffOn_pi.mp hid.snd.snd i
  have hlogT : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ Real.log (z.1 / T₀)) Ω :=
    (hT.div contDiffOn_const fun _ _ ↦ hT₀.ne').log fun _ hz ↦ (div_pos hz.1 hT₀).ne'
  have hlogV : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ Real.log (z.2.1 / z.2.2 i)) Ω :=
    (hV.div hN fun _ hz ↦ (hz.2.2 i).ne').log fun _ hz ↦ (div_pos hz.2.1 (hz.2.2 i)).ne'
  have hlin : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦ u₀ + cᵥ * (z.1 - T₀)) Ω :=
    contDiffOn_const.add (contDiffOn_const.mul (hT.sub contDiffOn_const))
  have hent : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ × (Fin n → ℝ) ↦
      z.1 * (s₀ + cᵥ * Real.log (z.1 / T₀) + R * Real.log (z.2.1 / z.2.2 i))) Ω :=
    hT.mul ((contDiffOn_const.add (contDiffOn_const.mul hlogT)).add (contDiffOn_const.mul hlogV))
  exact hN.mul (hlin.sub hent)

/-- Exact pressure formula $P^{\mathrm{ig}} = (\sum_i N_i) R T / V$ for `idealGasHelmholtz`. -/
theorem pressure_idealGasHelmholtz {R cᵥ T₀ s₀ u₀ T V : ℝ} {N : Fin n → ℝ}
    (hV : 0 < V) (hN : ∀ i, 0 < N i) :
    pressure (idealGasHelmholtz R cᵥ T₀ s₀ u₀) T V N = (∑ i, N i) * R * T / V := by
  have hv : HasDerivAt (fun v ↦ idealGasHelmholtz R cᵥ T₀ s₀ u₀ T v N)
      (-((∑ i, N i) * R * T / V)) V := by
    have hsum : HasDerivAt (fun v ↦ ∑ i : Fin n,
        N i * (u₀ + cᵥ * (T - T₀) -
          T * (s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (v / N i))))
        (∑ i : Fin n, N i * (-T * (R / V))) V := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hdiv : HasDerivAt (fun v ↦ v / N i) (1 / N i) V := by
        simpa using (hasDerivAt_id' V).div_const (N i)
      have hlog : HasDerivAt (fun v ↦ Real.log (v / N i)) (1 / V) V := by
        convert hdiv.log (div_pos hV (hN i)).ne' using 1
        have hNi : N i ≠ 0 := (hN i).ne'
        field_simp [hNi, hV.ne']
      have hlin := (hlog.const_mul R).const_add (s₀ + cᵥ * Real.log (T / T₀))
      have hmul := (hlin.const_mul T).const_sub (u₀ + cᵥ * (T - T₀))
      convert hmul.const_mul (N i) using 1
      ring
    convert hsum using 1
    · funext v; rw [idealGasHelmholtz_def]
    · rw [Finset.sum_mul, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring
  rw [pressure_def, hv.deriv, neg_neg]

/-- Exact entropy formula for `idealGasHelmholtz`. -/
theorem entropy_idealGasHelmholtz {R cᵥ T₀ s₀ u₀ T V : ℝ} {N : Fin n → ℝ}
    (hT : 0 < T) (hT₀ : 0 < T₀) :
    entropy (idealGasHelmholtz R cᵥ T₀ s₀ u₀) T V N =
      ∑ i : Fin n, N i * (s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (V / N i)) := by
  have ht : HasDerivAt (fun t ↦ idealGasHelmholtz R cᵥ T₀ s₀ u₀ t V N)
      (-(∑ i : Fin n, N i * (s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (V / N i)))) T := by
    have hsum : HasDerivAt (fun t ↦ ∑ i : Fin n,
        N i * (u₀ + cᵥ * (t - T₀) -
          t * (s₀ + cᵥ * Real.log (t / T₀) + R * Real.log (V / N i))))
        (∑ i : Fin n, N i * (cᵥ - ((s₀ + cᵥ * Real.log (T / T₀) + R * Real.log (V / N i)) +
          T * (cᵥ / T)))) T := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin1 : HasDerivAt (fun t ↦ u₀ + cᵥ * (t - T₀)) cᵥ T := by
        simpa using (((hasDerivAt_id' T).sub_const T₀).const_mul cᵥ).const_add u₀
      have hdiv : HasDerivAt (fun t ↦ t / T₀) (1 / T₀) T := by
        simpa using (hasDerivAt_id' T).div_const T₀
      have hlog : HasDerivAt (fun t ↦ Real.log (t / T₀)) (1 / T) T := by
        convert hdiv.log (div_pos hT hT₀).ne' using 1
        field_simp [hT₀.ne', hT.ne']
      have hfac : HasDerivAt
          (fun t ↦ s₀ + cᵥ * Real.log (t / T₀) + R * Real.log (V / N i)) (cᵥ / T) T := by
        convert ((hlog.const_mul cᵥ).const_add s₀).add_const (R * Real.log (V / N i)) using 1
        ring
      have hsub := hlin1.sub ((hasDerivAt_id' T).mul hfac)
      convert hsub.const_mul (N i) using 1
      ring
    convert hsum using 1
    · funext t; rw [idealGasHelmholtz_def]
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hT.ne']; ring
  rw [entropy_def, ht.deriv, neg_neg]

/-- Exact internal energy formula $U^{\mathrm{ig}}(T, V, \mathbf{N}) =
(\sum_i N_i)\,(u_0 + c_v (T - T_0))$ for `idealGasHelmholtz`. -/
theorem internalEnergy_idealGasHelmholtz {R cᵥ T₀ s₀ u₀ T V : ℝ} {N : Fin n → ℝ}
    (hT : 0 < T) (hT₀ : 0 < T₀) :
    internalEnergy (idealGasHelmholtz R cᵥ T₀ s₀ u₀) T V N =
      (∑ i : Fin n, N i) * (u₀ + cᵥ * (T - T₀)) := by
  rw [internalEnergy_def, idealGasHelmholtz_def, entropy_idealGasHelmholtz hT hT₀,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Sharpness witness: non-extensive quadratic potential fails Euler's identity. -/
theorem exists_not_helmholtz_eq_euler :
    ∃ A : ℝ → ℝ → (Fin 1 → ℝ) → ℝ, ∃ T V : ℝ, ∃ N : Fin 1 → ℝ,
      A T V N ≠ -pressure A T V N * V + ∑ i : Fin 1, chemicalPotential A i T V N * N i := by
  refine ⟨fun _ V _ ↦ V ^ 2, 300, 1, fun _ ↦ 1, ?_⟩
  have hv : deriv (fun v : ℝ ↦ v ^ 2) 1 = 2 := by simp
  simp [pressure_def, chemicalPotential_def, hv]

end Witnesses

end PaperLib.Thermodynamics
