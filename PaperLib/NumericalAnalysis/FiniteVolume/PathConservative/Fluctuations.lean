module

public import PaperLib.NumericalAnalysis.FiniteVolume.PathConservative.Defs
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Finset.Fold
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases

/-!
# Path-Conservative Fluctuations, Toumi–Roe Linearizations, and Rusanov Schemes

Reusable theory of Parés (2006) path-conservative finite-volume schemes, conservative flux
equivalences, Toumi (1992) Roe linearizations, spectral positive/negative splittings, and
path-conservative Rusanov fluctuations on `Fin N → ℝ` and `Matrix (Fin N) (Fin N) ℝ`:

1. **Path-conservative fluctuations and updates** (`IsPathConservativeFluctuation`,
   `pathConservativeUpdate`, `pathConservativeUpdate_const`): consistency `D⁻ u u = D⁺ u u = 0`
   and path compatibility `D⁻ uL uR + D⁺ uL uR = ncPathIntegral A Φ uL uR`.
2. **Conservative equivalence & conserved-functional telescoping**:
   `conservative_of_pathConservative`, `pathConservativeUpdate_eq_conservativeUpdate`, and
   `sum_Icc_linear_functional_pathConservativeUpdate` for conserved scalar combinations
   $\boldsymbol{\alpha} \cdot \mathbf{u}$.
3. **Godunov path-conservative fluctuations** (`godunovFluctuationMinus`,
   `godunovFluctuationPlus`, `isPathConservativeFluctuation_godunov_of_additive`).
4. **Toumi–Roe linearizations and spectral splitting** (`IsRoeLinearization`, `spectralMatrix`,
   `roePosPart`, `roeNegPart`, `roePosPart_add_roeNegPart`, basis-independence theorems
   `roePosPart_eq_of_hasRealEigenDecomp` / `roeNegPart_eq_of_hasRealEigenDecomp`,
   `roeFluctuationMinus`, `roeFluctuationPlus`, `isPathConservativeFluctuation_roe`,
   `roeFluctuation_upwind_of_shock`).
5. **Path-conservative Rusanov fluctuations** (`maxAbsEigenvalue`, `rusanovFluctuationMinus`,
   `rusanovFluctuationPlus`, `isPathConservativeFluctuation_rusanov`,
   `rusanovNumericalFlux_eq_laxFriedrichsFlux`).

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume.IsPathConservativeFluctuation`,
  `PaperLib.NumericalAnalysis.FiniteVolume.pathConservativeUpdate`,
  `PaperLib.NumericalAnalysis.FiniteVolume.pathConservativeUpdate_const`,
  `PaperLib.NumericalAnalysis.FiniteVolume.fluxOfPathConservative`,
  `PaperLib.NumericalAnalysis.FiniteVolume.conservative_of_pathConservative`,
  `PaperLib.NumericalAnalysis.FiniteVolume.pathConservativeUpdate_eq_conservativeUpdate`,
  `PaperLib.NumericalAnalysis.FiniteVolume.sum_Icc_linear_functional_pathConservativeUpdate`,
  `PaperLib.NumericalAnalysis.FiniteVolume.godunovFluctuationMinus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.godunovFluctuationPlus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isPathConservativeFluctuation_godunov_of_additive`,
  `PaperLib.NumericalAnalysis.FiniteVolume.HasRealEigenDecomp`,
  `PaperLib.NumericalAnalysis.FiniteVolume.IsRoeLinearization`,
  `PaperLib.NumericalAnalysis.FiniteVolume.spectralMatrix`,
  `PaperLib.NumericalAnalysis.FiniteVolume.spectralMatrix_add`,
  `PaperLib.NumericalAnalysis.FiniteVolume.spectralMatrix_comp_mulVec_of_eigenvector`,
  `PaperLib.NumericalAnalysis.FiniteVolume.spectralMatrix_comp_eq_of_hasRealEigenDecomp`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roePosPart`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeNegPart`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roePosPart_add_roeNegPart`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roePosPart_eq_of_hasRealEigenDecomp`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeNegPart_eq_of_hasRealEigenDecomp`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roePosPart_mulVec_col`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeNegPart_mulVec_col`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeFluctuationMinus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeFluctuationPlus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isPathConservativeFluctuation_roe`,
  `PaperLib.NumericalAnalysis.FiniteVolume.roeFluctuation_upwind_of_shock`,
  `PaperLib.NumericalAnalysis.FiniteVolume.maxAbsEigenvalue`,
  `PaperLib.NumericalAnalysis.FiniteVolume.rusanovFluctuationMinus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.rusanovFluctuationPlus`,
  `PaperLib.NumericalAnalysis.FiniteVolume.isPathConservativeFluctuation_rusanov`,
  `PaperLib.NumericalAnalysis.FiniteVolume.rusanovNumericalFlux_eq_laxFriedrichsFlux`.

## References

- C. Parés, *Numerical methods for nonconservative hyperbolic systems: a theoretical framework*,
  SIAM J. Numer. Anal. 44 (2006), no. 1, 300–321, doi:10.1137/050628052.
- I. Toumi, *A weak formulation of Roe's approximate Riemann solver*,
  J. Comput. Phys. 102 (1992), no. 2, 360–373, doi:10.1016/0021-9991(92)90378-C.
- M. J. Castro, T. Morales de Luna, and C. Parés, *Well-Balanced Schemes and Path-Conservative
  Numerical Methods*, Handbook of Numerical Analysis, Elsevier, 2016,
  doi:10.1016/bs.hna.2016.10.002.
- M. L. Muñoz-Ruiz and C. Parés, *On the Convergence and Well-Balanced Property of
  Path-Conservative Numerical Schemes for Systems of Balance Laws*,
  J. Sci. Comput. (2010), doi:10.1007/s10915-010-9425-7.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*,
  Cambridge University Press, 2002, doi:10.1017/CBO9780511791253.
-/

public section

open NumericalAnalysis.FiniteVolume

namespace PaperLib.NumericalAnalysis.FiniteVolume

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Path-Conservative Fluctuations and First-Order Update -/

section Fluctuations

/-- Parés (2006) path-conservative fluctuation predicate on a state domain `Ω : Set (Fin N → ℝ)`:
`DMinus u u = 0`, `DPlus u u = 0`, and `DMinus uL uR + DPlus uL uR = ncPathIntegral A Φ uL uR` for
all `uL, uR ∈ Ω`. -/
def IsPathConservativeFluctuation {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  (∀ u ∈ Ω, DMinus u u = 0 ∧ DPlus u u = 0) ∧
    (∀ uL ∈ Ω, ∀ uR ∈ Ω, DMinus uL uR + DPlus uL uR = ncPathIntegral A Φ uL uR)

theorem isPathConservativeFluctuation_def {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPathConservativeFluctuation Ω A Φ DMinus DPlus =
      ((∀ u ∈ Ω, DMinus u u = 0 ∧ DPlus u u = 0) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω,
          DMinus uL uR + DPlus uL uR = ncPathIntegral A Φ uL uR)) := by rfl

@[grind =]
theorem isPathConservativeFluctuation_iff {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPathConservativeFluctuation Ω A Φ DMinus DPlus ↔
      (∀ u ∈ Ω, DMinus u u = 0 ∧ DPlus u u = 0) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω,
          DMinus uL uR + DPlus uL uR = ncPathIntegral A Φ uL uR) := by rfl

namespace IsPathConservativeFluctuation

/-- Left diagonal consistency $\mathcal{D}^-(u, u) = 0$ for $u \in \Omega$. -/
theorem self_minus {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus) {u : Fin N → ℝ} (hu : u ∈ Ω) :
    DMinus u u = 0 :=
  (hD.1 u hu).1

/-- Right diagonal consistency $\mathcal{D}^+(u, u) = 0$ for $u \in \Omega$. -/
theorem self_plus {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus) {u : Fin N → ℝ} (hu : u ∈ Ω) :
    DPlus u u = 0 :=
  (hD.1 u hu).2

/-- Path-compatibility identity $\mathcal{D}^-(u_L, u_R) + \mathcal{D}^+(u_L, u_R) =
\mathcal{I}_{\mathcal{A},\Phi}(u_L, u_R)$ for $u_L, u_R \in \Omega$. -/
theorem add_eq_integral {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus)
    {uL uR : Fin N → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    DMinus uL uR + DPlus uL uR = ncPathIntegral A Φ uL uR :=
  hD.2 uL huL uR huR

end IsPathConservativeFluctuation

/-- First-order path-conservative finite-volume update:
$\mathbf{u}_j^{n+1} = \mathbf{u}_j^n - \frac{\Delta t}{\Delta x}
\bigl(\mathcal{D}^+(\mathbf{u}_{j-1}^n, \mathbf{u}_j^n) +
\mathcal{D}^-(\mathbf{u}_j^n, \mathbf{u}_{j+1}^n)\bigr)$. -/
noncomputable def pathConservativeUpdate {N : ℕ}
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (dt dx : ℝ) (u : ℤ → Fin N → ℝ) (j : ℤ) : Fin N → ℝ :=
  u j - (dt / dx) • (DPlus (u (j - 1)) (u j) + DMinus (u j) (u (j + 1)))

theorem pathConservativeUpdate_def {N : ℕ}
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (dt dx : ℝ) (u : ℤ → Fin N → ℝ) (j : ℤ) :
    pathConservativeUpdate DMinus DPlus dt dx u j =
      u j - (dt / dx) • (DPlus (u (j - 1)) (u j) + DMinus (u j) (u (j + 1))) := by rfl

@[simp, grind =]
theorem pathConservativeUpdate_zero_dt {N : ℕ}
    (DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (dx : ℝ) (u : ℤ → Fin N → ℝ) (j : ℤ) :
    pathConservativeUpdate DMinus DPlus 0 dx u j = u j := by
  simp [pathConservativeUpdate_def]

/-- Constant-state preservation for `pathConservativeUpdate` on any state `c ∈ Ω`. -/
theorem pathConservativeUpdate_const {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus)
    (dt dx : ℝ) {c : Fin N → ℝ} (hc : c ∈ Ω) (j : ℤ) :
    pathConservativeUpdate DMinus DPlus dt dx (fun _ ↦ c) j = c := by
  simp [pathConservativeUpdate_def, hD.self_minus hc, hD.self_plus hc]

/-- Conservative numerical flux induced from `DPlus`:
$\mathcal{F}(\mathbf{u}_L, \mathbf{u}_R) = F(\mathbf{u}_R) - \mathcal{D}^+(\mathbf{u}_L,
\mathbf{u}_R)$. -/
def fluxOfPathConservative {N : ℕ}
    (F : (Fin N → ℝ) → Fin N → ℝ)
    (DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  F uR - DPlus uL uR

theorem fluxOfPathConservative_def {N : ℕ}
    (F : (Fin N → ℝ) → Fin N → ℝ)
    (DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) :
    fluxOfPathConservative F DPlus uL uR = F uR - DPlus uL uR := by rfl

/-- When the path integral equals `F uR - F uL`, the numerical flux `F uR - D⁺ uL uR` equals
`F uL + D⁻ uL uR` and is consistent (`fluxOfPathConservative F DPlus u u = F u`). -/
theorem conservative_of_pathConservative {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus)
    (hCons : ∀ uL ∈ Ω, ∀ uR ∈ Ω, ncPathIntegral A Φ uL uR = F uR - F uL) :
    (∀ u ∈ Ω, fluxOfPathConservative F DPlus u u = F u) ∧
      (∀ uL ∈ Ω, ∀ uR ∈ Ω,
        fluxOfPathConservative F DPlus uL uR = F uL + DMinus uL uR) := by
  refine ⟨fun u hu ↦ ?_, fun uL huL uR huR ↦ ?_⟩
  · rw [fluxOfPathConservative_def, hD.self_plus hu, sub_zero]
  · have hsum := hD.add_eq_integral huL huR
    rw [hCons uL huL uR huR] at hsum
    rw [fluxOfPathConservative_def]
    ext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- Equivalence between `pathConservativeUpdate` and `conservativeUpdate` when `A` has flux `F`. -/
theorem pathConservativeUpdate_eq_conservativeUpdate {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus)
    (hCons : ∀ uL ∈ Ω, ∀ uR ∈ Ω, ncPathIntegral A Φ uL uR = F uR - F uL)
    (dt dx : ℝ) {u : ℤ → Fin N → ℝ} (hu : ∀ k : ℤ, u k ∈ Ω) (j : ℤ) :
    pathConservativeUpdate DMinus DPlus dt dx u j =
      conservativeUpdate dt dx u (fun k ↦ fluxOfPathConservative F DPlus (u k) (u (k + 1))) j := by
  have hL : fluxOfPathConservative F DPlus (u j) (u (j + 1)) =
      F (u j) + DMinus (u j) (u (j + 1)) :=
    (conservative_of_pathConservative hD hCons).2 (u j) (hu j) (u (j + 1)) (hu (j + 1))
  have hR : fluxOfPathConservative F DPlus (u (j - 1)) (u j) =
      F (u j) - DPlus (u (j - 1)) (u j) := by
    rw [fluxOfPathConservative_def]
  rw [pathConservativeUpdate_def, conservativeUpdate_def, sub_add_cancel, hL, hR]
  congr 2
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Discrete telescoping conservation for any conserved linear functional `α : Fin N → ℝ` whose
path integral satisfies `α ⬝ᵥ ncPathIntegral A Φ uL uR = g uR - g uL`. -/
theorem sum_Icc_linear_functional_pathConservativeUpdate {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (α : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ)
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {DMinus DPlus : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hD : IsPathConservativeFluctuation Ω A Φ DMinus DPlus)
    (hg : ∀ uL ∈ Ω, ∀ uR ∈ Ω, α ⬝ᵥ ncPathIntegral A Φ uL uR = g uR - g uL)
    (dt dx : ℝ) {u : ℤ → Fin N → ℝ} (hu : ∀ k : ℤ, u k ∈ Ω)
    {jMin jMax : ℤ} (hj : jMin ≤ jMax) :
    (∑ j ∈ Finset.Icc jMin jMax, α ⬝ᵥ pathConservativeUpdate DMinus DPlus dt dx u j) =
      (∑ j ∈ Finset.Icc jMin jMax, α ⬝ᵥ u j) -
        (dt / dx) *
          ((g (u jMax) + α ⬝ᵥ DMinus (u jMax) (u (jMax + 1))) -
           (g (u jMin) - α ⬝ᵥ DPlus (u (jMin - 1)) (u jMin))) := by
  let Fnum : ℤ → ℝ := fun k ↦ g (u (k + 1)) - α ⬝ᵥ DPlus (u k) (u (k + 1))
  have hF_L : ∀ k : ℤ, Fnum k = g (u k) + α ⬝ᵥ DMinus (u k) (u (k + 1)) := fun k ↦ by
    have hsum := congrArg (fun v ↦ α ⬝ᵥ v) (hD.add_eq_integral (hu k) (hu (k + 1)))
    rw [dotProduct_add, hg (u k) (hu k) (u (k + 1)) (hu (k + 1))] at hsum
    dsimp [Fnum]
    linarith
  have hterm : ∀ j : ℤ,
      α ⬝ᵥ pathConservativeUpdate DMinus DPlus dt dx u j =
        conservativeUpdate dt dx (fun k ↦ α ⬝ᵥ u k) Fnum j := fun j ↦ by
    rw [pathConservativeUpdate_def, conservativeUpdate_def, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_add]
    congr 2
    rw [hF_L j]
    dsimp [Fnum]
    rw [sub_add_cancel]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, sum_Icc_conservativeUpdate dt dx _ Fnum hj]
  congr 2
  rw [hF_L jMax]
  dsimp [Fnum]
  rw [sub_add_cancel]

end Fluctuations

/-! ### 2. Godunov Path-Conservative Fluctuations -/

section Godunov

/-- Left Godunov path-conservative fluctuation using Riemann interface trace `u0 uL uR`. -/
noncomputable def godunovFluctuationMinus {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u0 : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  ncPathIntegral A Φ uL (u0 uL uR)

/-- Right Godunov path-conservative fluctuation using Riemann interface trace `u0 uL uR`. -/
noncomputable def godunovFluctuationPlus {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u0 : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  ncPathIntegral A Φ (u0 uL uR) uR

theorem godunovFluctuationMinus_def {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u0 : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) (uL uR : Fin N → ℝ) :
    godunovFluctuationMinus A Φ u0 uL uR = ncPathIntegral A Φ uL (u0 uL uR) := by rfl

theorem godunovFluctuationPlus_def {N : ℕ}
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (u0 : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)) (uL uR : Fin N → ℝ) :
    godunovFluctuationPlus A Φ u0 uL uR = ncPathIntegral A Φ (u0 uL uR) uR := by rfl

/-- Godunov fluctuations are path-conservative whenever the Riemann selector satisfies `u0 u u = u`
and path additivity through the interface state `u0 uL uR`. -/
theorem isPathConservativeFluctuation_godunov_of_additive {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hΦ : IsDLMPathFamily Ω Φ)
    {u0 : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    (hu0_diag : ∀ u ∈ Ω, u0 u u = u)
    (hu0_add : ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      ncPathIntegral A Φ uL (u0 uL uR) + ncPathIntegral A Φ (u0 uL uR) uR =
        ncPathIntegral A Φ uL uR) :
    IsPathConservativeFluctuation Ω A Φ
      (godunovFluctuationMinus A Φ u0) (godunovFluctuationPlus A Φ u0) := by
  refine ⟨fun u hu ↦ ?_, fun uL huL uR huR ↦ hu0_add uL huL uR huR⟩
  rw [godunovFluctuationMinus_def, godunovFluctuationPlus_def, hu0_diag u hu,
    ncPathIntegral_self A hΦ hu]
  exact ⟨rfl, rfl⟩

end Godunov

/-! ### 3. Toumi–Roe Linearizations, Spectral Splitting, and Rusanov Fluctuations -/

section RoeAndRusanov

/-- A matrix `M` has an explicit real eigen-decomposition `(P, lam)` on `Fin N → ℝ` if `P` is a
matrix with `IsUnit P.det` (so its columns form a basis of eigenvectors) and
`M = P * Matrix.diagonal lam * P⁻¹`. -/
def HasRealEigenDecomp {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) : Prop :=
  IsUnit P.det ∧ M = P * Matrix.diagonal lam * P⁻¹

theorem hasRealEigenDecomp_def {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    HasRealEigenDecomp M P lam = (IsUnit P.det ∧ M = P * Matrix.diagonal lam * P⁻¹) := by rfl

@[simp, grind =]
theorem hasRealEigenDecomp_iff {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    HasRealEigenDecomp M P lam ↔ IsUnit P.det ∧ M = P * Matrix.diagonal lam * P⁻¹ := by rfl

/-- Toumi (1992) generalized Roe linearization of `(A, Φ)` on `Ω : Set (Fin N → ℝ)`:
for every `uL, uR ∈ Ω`, `A_Φ uL uR` is real-diagonalizable with `N` distinct real eigenvalues,
satisfies `A_Φ u u = A u`, and obeys the generalized Roe jump identity
`A_Φ uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR`. -/
def IsRoeLinearization {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ uL ∈ Ω, ∀ uR ∈ Ω,
    ∃ (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      Function.Injective lam ∧ HasRealEigenDecomp (APhi uL uR) P lam) ∧
    (∀ u ∈ Ω, APhi u u = A u) ∧
    (∀ uL ∈ Ω, ∀ uR ∈ Ω, APhi uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR)

theorem isRoeLinearization_def {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :
    IsRoeLinearization Ω A Φ APhi =
      ((∀ uL ∈ Ω, ∀ uR ∈ Ω,
        ∃ (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
          Function.Injective lam ∧ HasRealEigenDecomp (APhi uL uR) P lam) ∧
        (∀ u ∈ Ω, APhi u u = A u) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω, APhi uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR)) := by rfl

@[grind =]
theorem isRoeLinearization_iff {N : ℕ} (Ω : Set (Fin N → ℝ))
    (A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) :
    IsRoeLinearization Ω A Φ APhi ↔
      (∀ uL ∈ Ω, ∀ uR ∈ Ω,
        ∃ (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
          Function.Injective lam ∧ HasRealEigenDecomp (APhi uL uR) P lam) ∧
        (∀ u ∈ Ω, APhi u u = A u) ∧
        (∀ uL ∈ Ω, ∀ uR ∈ Ω, APhi uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR) := by rfl

/-- Matrix constructed from an eigenvector matrix `P` and modified eigenvalues `μ : Fin N → ℝ`:
$P\,\mathrm{diag}(\mu)\,P^{-1}$. -/
noncomputable def spectralMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  P * Matrix.diagonal μ * P⁻¹

theorem spectralMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) :
    spectralMatrix P μ = P * Matrix.diagonal μ * P⁻¹ := by rfl

/-- Additivity of `spectralMatrix` in the eigenvalue vector `μ`. -/
theorem spectralMatrix_add {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (μ ν : Fin N → ℝ) :
    spectralMatrix P μ + spectralMatrix P ν = spectralMatrix P (μ + ν) := by
  have hdiag : Matrix.diagonal (μ + ν) = Matrix.diagonal μ + Matrix.diagonal ν :=
    (Matrix.diagonal_add μ ν).symm
  rw [spectralMatrix_def, spectralMatrix_def, spectralMatrix_def, hdiag,
    Matrix.mul_add, Matrix.add_mul]

/-- Positive spectral part $A^+ = P\,\mathrm{diag}(\max(\lambda, 0))\,P^{-1}$ given an eigenbasis
matrix `P` and eigenvalue vector `lam`. -/
noncomputable def roePosPart {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  spectralMatrix P (fun k ↦ max (lam k) 0)

/-- Negative spectral part $A^- = P\,\mathrm{diag}(\min(\lambda, 0))\,P^{-1}$ given an eigenbasis
matrix `P` and eigenvalue vector `lam`. -/
noncomputable def roeNegPart {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  spectralMatrix P (fun k ↦ min (lam k) 0)

theorem roePosPart_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    roePosPart P lam = spectralMatrix P (fun k ↦ max (lam k) 0) := by rfl

theorem roeNegPart_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    roeNegPart P lam = spectralMatrix P (fun k ↦ min (lam k) 0) := by rfl

/-- Spectral splitting identity $A^+ + A^- = A$ for any eigen-decomposition `M = P diag(lam) P⁻¹`.
-/
theorem roePosPart_add_roeNegPart {N : ℕ} {M P : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hM : HasRealEigenDecomp M P lam) :
    roePosPart P lam + roeNegPart P lam = M := by
  rw [roePosPart_def, roeNegPart_def, spectralMatrix_add]
  have hsum : (fun k ↦ max (lam k) 0) + (fun k ↦ min (lam k) 0) = lam := by
    funext k; simp [max_add_min]
  rw [hsum, spectralMatrix_def, ← hM.2]

/-- Action of `spectralMatrix P μ` on the `k`-th column of `P` is scaling by `μ k`. -/
theorem spectralMatrix_mulVec_col {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (hP : IsUnit P.det)
    (μ : Fin N → ℝ) (k : Fin N) :
    spectralMatrix P μ *ᵥ (fun i ↦ P i k) = μ k • (fun i ↦ P i k) := by
  have hcol : (fun i ↦ P i k) = P *ᵥ Pi.single k (1 : ℝ) := by
    ext i; simp
  rw [hcol, spectralMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (P * Matrix.diagonal μ) P⁻¹ P, Matrix.nonsing_inv_mul P hP,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    ← Matrix.mulVec_smul]
  congr 1
  ext i
  simp [Pi.single_apply]

/-- Action of `roePosPart P lam` on the `k`-th column of `P`. -/
theorem roePosPart_mulVec_col {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    (lam : Fin N → ℝ) (k : Fin N) :
    roePosPart P lam *ᵥ (fun i ↦ P i k) = max (lam k) 0 • (fun i ↦ P i k) :=
  spectralMatrix_mulVec_col P hP _ k

/-- Action of `roeNegPart P lam` on the `k`-th column of `P`. -/
theorem roeNegPart_mulVec_col {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    (lam : Fin N → ℝ) (k : Fin N) :
    roeNegPart P lam *ᵥ (fun i ↦ P i k) = min (lam k) 0 • (fun i ↦ P i k) :=
  spectralMatrix_mulVec_col P hP _ k

private lemma eigen_basis_expansion {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    (w : Fin N → ℝ) :
    w = ∑ k : Fin N, ((P⁻¹ *ᵥ w) k) • (fun i ↦ P i k) := by
  have hmul : P *ᵥ (P⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  conv_lhs => rw [← hmul]
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma inv_mulVec_eigen_col {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    (j : Fin N) :
    P⁻¹ *ᵥ (fun i ↦ P i j) = Pi.single j (1 : ℝ) := by
  have hcol : (fun i ↦ P i j) = P *ᵥ Pi.single j (1 : ℝ) := by
    ext i; simp
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]

private lemma eigen_coords_of_eigenvector {N : ℕ}
    {M P : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hM : HasRealEigenDecomp M P lam)
    {σ : ℝ} {w : Fin N → ℝ} (hw : M *ᵥ w = σ • w) :
    ∀ k : Fin N, (P⁻¹ *ᵥ w) k * (lam k - σ) = 0 := by
  let c : Fin N → ℝ := P⁻¹ *ᵥ w
  have hc_w : w = ∑ k : Fin N, c k • (fun i ↦ P i k) := eigen_basis_expansion hM.1 w
  have hM_col : ∀ k : Fin N, M *ᵥ (fun i ↦ P i k) = lam k • (fun i ↦ P i k) := fun k ↦ by
    rw [hM.2]; exact spectralMatrix_mulVec_col P hM.1 lam k
  have hcomb_eq : ∑ k : Fin N, (c k * (lam k - σ)) • (fun i ↦ P i k) = 0 := by
    have h1 : M *ᵥ w - σ • w = 0 := sub_eq_zero.mpr hw
    have h2 : M *ᵥ w = ∑ k : Fin N, (c k * lam k) • (fun i ↦ P i k) := by
      conv_lhs => rw [hc_w]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, hM_col k, smul_smul]
    have h3 : σ • w = ∑ k : Fin N, (c k * σ) • (fun i ↦ P i k) := by
      conv_lhs => rw [hc_w]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [h2, h3, ← Finset.sum_sub_distrib] at h1
    simpa [sub_smul, mul_sub] using h1
  have hinv_comb : P⁻¹ *ᵥ (∑ k : Fin N, (c k * (lam k - σ)) • (fun i ↦ P i k)) = 0 := by
    rw [hcomb_eq, Matrix.mulVec_zero]
  intro k
  have hproj := congrFun hinv_comb k
  rw [Matrix.mulVec_sum] at hproj
  simp only [Matrix.mulVec_smul, inv_mulVec_eigen_col hM.1, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at hproj
  simpa using hproj

private lemma spectralMatrix_mulVec_of_coord_eq {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsUnit P.det)
    {w : Fin N → ℝ} {μ : Fin N → ℝ} {c0 : ℝ}
    (hcoeff : ∀ k : Fin N, (P⁻¹ *ᵥ w) k * μ k = (P⁻¹ *ᵥ w) k * c0) :
    spectralMatrix P μ *ᵥ w = c0 • w := by
  let c : Fin N → ℝ := P⁻¹ *ᵥ w
  have hc_w : w = ∑ k : Fin N, c k • (fun i ↦ P i k) := eigen_basis_expansion hP w
  calc spectralMatrix P μ *ᵥ w
      = spectralMatrix P μ *ᵥ ∑ k : Fin N, c k • (fun i ↦ P i k) := by
          conv_lhs => rw [hc_w]
    _ = ∑ k : Fin N, (c k * μ k) • (fun i ↦ P i k) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec_smul, spectralMatrix_mulVec_col P hP _ k, smul_smul]
    _ = ∑ k : Fin N, (c k * c0) • (fun i ↦ P i k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcoeff k]
    _ = c0 • w := by
          conv_rhs => rw [hc_w]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, mul_comm]

/-- Functional spectral calculus on an eigenvector without eigenvalue-injectivity assumptions:
for any `f : ℝ → ℝ` and any eigenvector `M *ᵥ w = σ • w` of `M = P diag(lam) P⁻¹`,
`spectralMatrix P (fun k ↦ f (lam k)) *ᵥ w = f σ • w`. -/
theorem spectralMatrix_comp_mulVec_of_eigenvector {N : ℕ}
    {M P : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hM : HasRealEigenDecomp M P lam)
    (f : ℝ → ℝ) {σ : ℝ} {w : Fin N → ℝ} (hw : M *ᵥ w = σ • w) :
    spectralMatrix P (fun k ↦ f (lam k)) *ᵥ w = f σ • w := by
  have hcoord := eigen_coords_of_eigenvector hM hw
  refine spectralMatrix_mulVec_of_coord_eq hM.1 fun k ↦ ?_
  by_cases hk : lam k = σ
  · rw [hk]
  · have hck : (P⁻¹ *ᵥ w) k = 0 :=
      (mul_eq_zero.mp (hcoord k)).resolve_right (sub_ne_zero.mpr hk)
    rw [hck, zero_mul, zero_mul]

/-- Basis-independence of functional spectral calculus `spectralMatrix P (f ∘ lam)`: if
`(P₁, lam₁)` and `(P₂, lam₂)` are any two real eigen-decompositions of the same matrix `M`, then
`spectralMatrix P₁ (fun k ↦ f (lam₁ k)) = spectralMatrix P₂ (fun k ↦ f (lam₂ k))`. -/
theorem spectralMatrix_comp_eq_of_hasRealEigenDecomp {N : ℕ}
    {M P₁ P₂ : Matrix (Fin N) (Fin N) ℝ} {lam₁ lam₂ : Fin N → ℝ}
    (hM₁ : HasRealEigenDecomp M P₁ lam₁) (hM₂ : HasRealEigenDecomp M P₂ lam₂)
    (f : ℝ → ℝ) :
    spectralMatrix P₁ (fun k ↦ f (lam₁ k)) = spectralMatrix P₂ (fun k ↦ f (lam₂ k)) := by
  ext i j
  have heq : ∀ v : Fin N → ℝ,
      spectralMatrix P₁ (fun k ↦ f (lam₁ k)) *ᵥ v =
        spectralMatrix P₂ (fun k ↦ f (lam₂ k)) *ᵥ v := fun v ↦ by
    let c : Fin N → ℝ := P₁⁻¹ *ᵥ v
    have hv : v = ∑ k : Fin N, c k • (fun r ↦ P₁ r k) := eigen_basis_expansion hM₁.1 v
    have hM_col : ∀ k : Fin N, M *ᵥ (fun r ↦ P₁ r k) = lam₁ k • (fun r ↦ P₁ r k) := fun k ↦ by
      rw [hM₁.2]; exact spectralMatrix_mulVec_col P₁ hM₁.1 lam₁ k
    calc spectralMatrix P₁ (fun k ↦ f (lam₁ k)) *ᵥ v
        = ∑ k : Fin N, c k • (spectralMatrix P₁ (fun k ↦ f (lam₁ k)) *ᵥ (fun r ↦ P₁ r k)) := by
            conv_lhs => rw [hv]
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.mulVec_smul]
      _ = ∑ k : Fin N, c k • (f (lam₁ k) • (fun r ↦ P₁ r k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [spectralMatrix_mulVec_col P₁ hM₁.1 _ k]
      _ = ∑ k : Fin N, c k • (spectralMatrix P₂ (fun k ↦ f (lam₂ k)) *ᵥ (fun r ↦ P₁ r k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [spectralMatrix_comp_mulVec_of_eigenvector hM₂ f (hM_col k)]
      _ = spectralMatrix P₂ (fun k ↦ f (lam₂ k)) *ᵥ v := by
            conv_rhs => rw [hv]
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.mulVec_smul]
  simpa [Matrix.mulVec_single] using congrFun (heq (Pi.single j 1)) i

/-- Basis-independence of `roePosPart`: any two real eigen-decompositions of `M` produce the
exact same positive spectral matrix `roePosPart`. -/
theorem roePosPart_eq_of_hasRealEigenDecomp {N : ℕ}
    {M P₁ P₂ : Matrix (Fin N) (Fin N) ℝ} {lam₁ lam₂ : Fin N → ℝ}
    (hM₁ : HasRealEigenDecomp M P₁ lam₁) (hM₂ : HasRealEigenDecomp M P₂ lam₂) :
    roePosPart P₁ lam₁ = roePosPart P₂ lam₂ :=
  spectralMatrix_comp_eq_of_hasRealEigenDecomp hM₁ hM₂ (fun x ↦ max x 0)

/-- Basis-independence of `roeNegPart`: any two real eigen-decompositions of `M` produce the
exact same negative spectral matrix `roeNegPart`. -/
theorem roeNegPart_eq_of_hasRealEigenDecomp {N : ℕ}
    {M P₁ P₂ : Matrix (Fin N) (Fin N) ℝ} {lam₁ lam₂ : Fin N → ℝ}
    (hM₁ : HasRealEigenDecomp M P₁ lam₁) (hM₂ : HasRealEigenDecomp M P₂ lam₂) :
    roeNegPart P₁ lam₁ = roeNegPart P₂ lam₂ :=
  spectralMatrix_comp_eq_of_hasRealEigenDecomp hM₁ hM₂ (fun x ↦ min x 0)

/-- Action of `spectralMatrix P μ` on an arbitrary eigenvector `M *ᵥ w = σ • w` when `M` has
eigen-decomposition `(P, lam)` with injective eigenvalues `lam`: forces
`spectralMatrix P μ *ᵥ w = μ k₀ • w` for the unique index `k₀` with `lam k₀ = σ` (when
`w ≠ 0`). -/
theorem spectralMatrix_mulVec_of_eigenvector {N : ℕ}
    {M P : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ}
    (hM : HasRealEigenDecomp M P lam) (hlam_inj : Function.Injective lam)
    {σ : ℝ} {w : Fin N → ℝ} (hw_ne : w ≠ 0) (hw : M *ᵥ w = σ • w) (μ : Fin N → ℝ) :
    ∃ k₀ : Fin N, lam k₀ = σ ∧ spectralMatrix P μ *ᵥ w = μ k₀ • w := by
  let c : Fin N → ℝ := P⁻¹ *ᵥ w
  have hc_w : w = ∑ k : Fin N, c k • (fun i ↦ P i k) := eigen_basis_expansion hM.1 w
  have hc_ne : ∃ k₀ : Fin N, c k₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hw_ne
    rw [hc_w]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, zero_smul]
  obtain ⟨k₀, hk₀⟩ := hc_ne
  have hcoord := eigen_coords_of_eigenvector hM hw
  have hlam₀ : lam k₀ = σ := sub_eq_zero.mp ((mul_eq_zero.mp (hcoord k₀)).resolve_left hk₀)
  refine ⟨k₀, hlam₀, spectralMatrix_mulVec_of_coord_eq hM.1 fun k ↦ ?_⟩
  by_cases hk : lam k = σ
  · rw [← hlam₀] at hk
    rw [hlam_inj hk]
  · have hck : (P⁻¹ *ᵥ w) k = 0 :=
      (mul_eq_zero.mp (hcoord k)).resolve_right (sub_ne_zero.mpr hk)
    rw [hck, zero_mul, zero_mul]

/-- Left Toumi–Roe fluctuation $\mathcal{D}_R^-(u_L, u_R) = A^-(u_L, u_R)(u_R - u_L)$ induced by
an eigen-decomposition `(P uL uR, lam uL uR)`. -/
noncomputable def roeFluctuationMinus {N : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  roeNegPart (P uL uR) (lam uL uR) *ᵥ (uR - uL)

/-- Right Toumi–Roe fluctuation $\mathcal{D}_R^+(u_L, u_R) = A^+(u_L, u_R)(u_R - u_L)$ induced by
an eigen-decomposition `(P uL uR, lam uL uR)`. -/
noncomputable def roeFluctuationPlus {N : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  roePosPart (P uL uR) (lam uL uR) *ᵥ (uR - uL)

theorem roeFluctuationMinus_def {N : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (uL uR : Fin N → ℝ) :
    roeFluctuationMinus P lam uL uR =
      roeNegPart (P uL uR) (lam uL uR) *ᵥ (uR - uL) := by rfl

theorem roeFluctuationPlus_def {N : ℕ}
    (P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (uL uR : Fin N → ℝ) :
    roeFluctuationPlus P lam uL uR =
      roePosPart (P uL uR) (lam uL uR) *ᵥ (uR - uL) := by rfl

/-- Toumi–Roe fluctuations are path-conservative whenever `APhi` is a Roe linearization of `(A, Φ)`
on `Ω` with eigen-decompositions `(P uL uR, lam uL uR)`. -/
theorem isPathConservativeFluctuation_roe {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hRoe : IsRoeLinearization Ω A Φ APhi)
    {P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ}
    (hDecomp : ∀ uL ∈ Ω, ∀ uR ∈ Ω, HasRealEigenDecomp (APhi uL uR) (P uL uR) (lam uL uR)) :
    IsPathConservativeFluctuation Ω A Φ
      (roeFluctuationMinus P lam) (roeFluctuationPlus P lam) := by
  refine ⟨fun u _ ↦ ?_, fun uL huL uR huR ↦ ?_⟩
  · simp [roeFluctuationMinus_def, roeFluctuationPlus_def]
  · rw [roeFluctuationMinus_def, roeFluctuationPlus_def, ← Matrix.add_mulVec, add_comm,
      roePosPart_add_roeNegPart (hDecomp uL huL uR huR), hRoe.2.2 uL huL uR huR]

/-- Exact upwind shock recognition for Toumi–Roe fluctuations: if `APhi uL uR` has
eigen-decomposition `(P uL uR, lam uL uR)` and `uR - uL` is a `σ`-eigenvector of `APhi uL uR`,
then `roeFluctuationMinus P lam uL uR = min σ 0 • (uR - uL)` and
`roeFluctuationPlus P lam uL uR = max σ 0 • (uR - uL)` (so `D⁻ = 0` for `σ ≥ 0` and `D⁺ = 0` for
`σ ≤ 0`). -/
theorem roeFluctuation_upwind_of_shock {N : ℕ}
    {APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {P : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {lam : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ}
    {uL uR : Fin N → ℝ} {σ : ℝ}
    (hDecomp : HasRealEigenDecomp (APhi uL uR) (P uL uR) (lam uL uR))
    (hShock : APhi uL uR *ᵥ (uR - uL) = σ • (uR - uL)) :
    roeFluctuationMinus P lam uL uR = min σ 0 • (uR - uL) ∧
      roeFluctuationPlus P lam uL uR = max σ 0 • (uR - uL) ∧
      (0 ≤ σ → roeFluctuationMinus P lam uL uR = 0) ∧
      (σ ≤ 0 → roeFluctuationPlus P lam uL uR = 0) := by
  have hMinus : roeFluctuationMinus P lam uL uR = min σ 0 • (uR - uL) :=
    spectralMatrix_comp_mulVec_of_eigenvector hDecomp (fun x ↦ min x 0) hShock
  have hPlus : roeFluctuationPlus P lam uL uR = max σ 0 • (uR - uL) :=
    spectralMatrix_comp_mulVec_of_eigenvector hDecomp (fun x ↦ max x 0) hShock
  refine ⟨hMinus, hPlus, fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [hMinus, min_eq_right hσ, zero_smul]
  · rw [hPlus, max_eq_right hσ, zero_smul]

/-- Maximum absolute eigenvalue $\max_{k} |\lambda_k|$ over `Fin N`, returning `0` when `N = 0`.
-/
def maxAbsEigenvalue {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun k ↦ |lam k|)

theorem maxAbsEigenvalue_def {N : ℕ} (lam : Fin N → ℝ) :
    maxAbsEigenvalue lam = Finset.univ.fold max 0 (fun k ↦ |lam k|) := by rfl

/-- Nonnegativity of `maxAbsEigenvalue`. -/
theorem maxAbsEigenvalue_nonneg {N : ℕ} (lam : Fin N → ℝ) : 0 ≤ maxAbsEigenvalue lam := by
  classical
  rw [maxAbsEigenvalue_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every `|lam k|` is bounded above by `maxAbsEigenvalue lam`. -/
theorem abs_le_maxAbsEigenvalue {N : ℕ} (lam : Fin N → ℝ) (k : Fin N) :
    |lam k| ≤ maxAbsEigenvalue lam := by
  classical
  rw [maxAbsEigenvalue_def, Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩

/-- Left path-conservative Rusanov fluctuation
$\mathcal{D}_{\mathrm{Rus}}^-(u_L, u_R) = \frac{1}{2}\bigl(\mathcal{A}_\Phi(u_L, u_R)(u_R - u_L)
- \alpha(u_L, u_R)(u_R - u_L)\bigr)$. -/
noncomputable def rusanovFluctuationMinus {N : ℕ}
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  (1 / 2 : ℝ) • (APhi uL uR *ᵥ (uR - uL) - α uL uR • (uR - uL))

/-- Right path-conservative Rusanov fluctuation
$\mathcal{D}_{\mathrm{Rus}}^+(u_L, u_R) = \frac{1}{2}\bigl(\mathcal{A}_\Phi(u_L, u_R)(u_R - u_L)
+ \alpha(u_L, u_R)(u_R - u_L)\bigr)$. -/
noncomputable def rusanovFluctuationPlus {N : ℕ}
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (uL uR : Fin N → ℝ) : Fin N → ℝ :=
  (1 / 2 : ℝ) • (APhi uL uR *ᵥ (uR - uL) + α uL uR • (uR - uL))

theorem rusanovFluctuationMinus_def {N : ℕ}
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (uL uR : Fin N → ℝ) :
    rusanovFluctuationMinus APhi α uL uR =
      (1 / 2 : ℝ) • (APhi uL uR *ᵥ (uR - uL) - α uL uR • (uR - uL)) := by rfl

theorem rusanovFluctuationPlus_def {N : ℕ}
    (APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (uL uR : Fin N → ℝ) :
    rusanovFluctuationPlus APhi α uL uR =
      (1 / 2 : ℝ) • (APhi uL uR *ᵥ (uR - uL) + α uL uR • (uR - uL)) := by rfl

/-- Path-conservative Rusanov fluctuations satisfy `IsPathConservativeFluctuation` whenever `APhi`
satisfies the generalized Roe jump identity `APhi uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR`
on `Ω`. -/
theorem isPathConservativeFluctuation_rusanov {N : ℕ} {Ω : Set (Fin N → ℝ)}
    {A : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {Φ : ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ)}
    {APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (hJump : ∀ uL ∈ Ω, ∀ uR ∈ Ω, APhi uL uR *ᵥ (uR - uL) = ncPathIntegral A Φ uL uR)
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) :
    IsPathConservativeFluctuation Ω A Φ
      (rusanovFluctuationMinus APhi α) (rusanovFluctuationPlus APhi α) := by
  refine ⟨fun u _ ↦ ?_, fun uL huL uR huR ↦ ?_⟩
  · simp [rusanovFluctuationMinus_def, rusanovFluctuationPlus_def]
  · rw [rusanovFluctuationMinus_def, rusanovFluctuationPlus_def, ← smul_add,
      hJump uL huL uR huR]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- Conservative Rusanov / Lax–Friedrichs reduction: when `APhi uL uR *ᵥ (uR - uL)` equals
`F uR - F uL`, the numerical flux induced by `rusanovFluctuationPlus APhi α` equals
`laxFriedrichsFlux F (α uL uR) uL uR`. -/
theorem rusanovNumericalFlux_eq_laxFriedrichsFlux {N : ℕ}
    {F : (Fin N → ℝ) → Fin N → ℝ}
    {APhi : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    (α : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) {uL uR : Fin N → ℝ}
    (hFlux : APhi uL uR *ᵥ (uR - uL) = F uR - F uL) :
    fluxOfPathConservative F (rusanovFluctuationPlus APhi α) uL uR =
      laxFriedrichsFlux F (α uL uR) uL uR := by
  rw [fluxOfPathConservative_def, rusanovFluctuationPlus_def, laxFriedrichsFlux_def, hFlux]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end RoeAndRusanov

end PaperLib.NumericalAnalysis.FiniteVolume
