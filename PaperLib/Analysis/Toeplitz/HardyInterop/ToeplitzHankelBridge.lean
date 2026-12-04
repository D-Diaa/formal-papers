/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpaceInterop.HardyBergmanChain
public import PaperLib.Analysis.Complex.WeightedHardy.ShiftCommutator
public import PaperLib.Analysis.Complex.WeightedComposition.Basic
public import TauCeti.Analysis.Fourier.Hardy.BrownHalmos
public import TauCeti.Analysis.Fourier.Hardy.Coburn
public import TauCeti.Analysis.Fourier.Hardy.Hankel.Basic
public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz

/-!
# Toeplitz, Hankel, and Weighted Shift Operator Interoperability Bridge

Transports `TauCeti`'s Toeplitz and Hankel operators on `TauCeti.HardySpace` across the unitary
isomorphism `ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv` to the constant-weight
`Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))`, and proves their core algebraic,
multiplier-theoretic, shift-commutant, and Fredholm-spectral bridges under standard Lean axioms:

1. **Unitary Transport (`weightedHardyToeplitz`, `weightedHardyHankel`)**: defines the conjugated
   Toeplitz operator $T_\varphi^{\mathrm{WH}} = U \circ T_\varphi \circ U^{-1}$ and Hankel
   operator $H_\varphi^{\mathrm{WH}} = U \circ J \circ H_\varphi \circ U^{-1}$ on
   `Complex.WeightedHardySpace (fun _ ↦ 1)`, preserving operator norms, adjoints, matrix entries
   in the monomial basis, and the Hankel-product defect identity.
2. **Unilateral Shift Bridge**: proves that the constant-weight shift `shiftCLM` on
   `Complex.WeightedHardySpace (fun _ ↦ 1)` is unitarily conjugated to the unilateral Toeplitz
   shift `TauCeti.toeplitz (fourierLp 1 ∞ 1)` (`S = T_z`), that `S` is an isometry (`S^* S = 1`),
   and that the rank-one self-commutator `[S^*, S] = 1 - S S^*` projects onto constants.
3. **Analytic Toeplitz–Multiplier Identification (`analyticToeplitz_eq_hardyMultiplier`)**:
   identifies every bounded holomorphic disk multiplier `ψ ∈ H^\infty(𝔻)` with a unique symbol
   `a ∈ TauCeti.hardyMultiplierAlgebra` whose Toeplitz operator satisfies
   `‖T_a‖ = ‖a‖_∞ = sup_{z ∈ 𝔻} |ψ(z)|` and acts pointwise on `WeightedHardySpace (fun _ ↦ 1)` by
   `(T_a^{\mathrm{WH}} f)(z) = ψ(z) f(z)`.
4. **Brown–Halmos Commutant & Hankel-Product Coupling
   (`brownHalmos_commutant_hankelProduct_identity`)**: transports the fundamental algebraic
   coupling `T_{a b} - T_a T_b = H_{ā}^* H_b`, the Brown–Halmos Toeplitz characterization
   `S^* T S = T`, and the analytic commutant characterization `T S = S T ↔ ∃! a ∈ H^\infty, T = T_a`
   to `WeightedHardySpace (fun _ ↦ 1)`.
5. **Coburn's Alternative & Fredholm Index–Invertibility Bridge
   (`coburnAlternative_fredholmIndex_shift_bridge`)**: transports Coburn's alternative
   (`ker T_a = {0}` or `ker T_a^* = {0}` for `a ≠ 0`), deduces that every Fredholm Toeplitz
   operator of index `0` is invertible on `WeightedHardySpace (fun _ ↦ 1)`, and provides concrete
   non-vacuity witnesses (`T_1 = 1` invertible; unilateral shift `T_z` injective with
   `1 ∈ ker T_z^* \ {0}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Analysis.Toeplitz.HardyInterop

/-- Abbreviation for the unit-weight Hardy space `Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))`.
-/
abbrev UnitWeightedHardy : Type :=
  Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))

/-- Abbreviation for `L^∞(𝕋)` with normalized Haar measure on `AddCircle (1 : ℝ)`. -/
abbrev CircleLInfty : Type :=
  Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))

/-- The constant unit weight sequence `fun _ ↦ (1 : ℝ)` has a bounded unilateral shift. -/
theorem hasBoundedShift_unitWeight :
    Complex.WeightedHardySpace.HasBoundedShift (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Complex.WeightedHardySpace.hasBoundedShift_iff]
  exact ⟨1, by rintro _ ⟨n, rfl⟩; norm_num⟩

/-- The unitary conjugation equivalence `UnitWeightedHardy ≃ₗᵢ[ℂ] TauCeti.HardySpace`
(inverse of `ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv`). -/
abbrev toTauCetiHardy : UnitWeightedHardy ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.symm

/-- Conjugation of an operator on `TauCeti.HardySpace` to an operator on `UnitWeightedHardy` via
`tauCetiHardyEquiv`. -/
def conjToWeightedHardy (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    UnitWeightedHardy →L[ℂ] UnitWeightedHardy :=
  ((ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv :
      TauCeti.HardySpace →L[ℂ] UnitWeightedHardy).comp T).comp
    (toTauCetiHardy : UnitWeightedHardy →L[ℂ] TauCeti.HardySpace)

theorem conjToWeightedHardy_def (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    conjToWeightedHardy T =
      ((ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv :
          TauCeti.HardySpace →L[ℂ] UnitWeightedHardy).comp T).comp
        (toTauCetiHardy : UnitWeightedHardy →L[ℂ] TauCeti.HardySpace) := by
  rfl

@[simp, grind =] theorem conjToWeightedHardy_apply
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (f : UnitWeightedHardy) :
    conjToWeightedHardy T f =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (T (toTauCetiHardy f)) := by
  rfl

@[simp, grind =] theorem conjToWeightedHardy_id :
    conjToWeightedHardy (ContinuousLinearMap.id ℂ TauCeti.HardySpace) =
      ContinuousLinearMap.id ℂ UnitWeightedHardy :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [conjToWeightedHardy_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    exact ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply f

@[simp, grind =] theorem conjToWeightedHardy_one :
    conjToWeightedHardy (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 1 :=
  conjToWeightedHardy_id

@[simp, grind =] theorem conjToWeightedHardy_zero :
    conjToWeightedHardy (0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 0 :=
  ContinuousLinearMap.ext fun f ↦ by simp [conjToWeightedHardy_apply]

theorem conjToWeightedHardy_add (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    conjToWeightedHardy (S + T) = conjToWeightedHardy S + conjToWeightedHardy T :=
  ContinuousLinearMap.ext fun f ↦ by simp [conjToWeightedHardy_apply]

theorem conjToWeightedHardy_sub (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    conjToWeightedHardy (S - T) = conjToWeightedHardy S - conjToWeightedHardy T :=
  ContinuousLinearMap.ext fun f ↦ by simp [conjToWeightedHardy_apply]

theorem conjToWeightedHardy_smul (c : ℂ) (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    conjToWeightedHardy (c • T) = c • conjToWeightedHardy T :=
  ContinuousLinearMap.ext fun f ↦ by simp [conjToWeightedHardy_apply]

theorem conjToWeightedHardy_comp (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    conjToWeightedHardy (S.comp T) = (conjToWeightedHardy S).comp (conjToWeightedHardy T) :=
  ContinuousLinearMap.ext fun f ↦ by
    rw [conjToWeightedHardy_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      conjToWeightedHardy_apply, conjToWeightedHardy_apply, toTauCetiHardy,
      LinearIsometryEquiv.symm_apply_apply]

theorem conjToWeightedHardy_pow (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (m : ℕ) :
    conjToWeightedHardy (T ^ m) = (conjToWeightedHardy T) ^ m := by
  induction m with
  | zero => exact conjToWeightedHardy_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change conjToWeightedHardy ((T ^ k).comp T) =
      (conjToWeightedHardy T ^ k).comp (conjToWeightedHardy T)
    rw [conjToWeightedHardy_comp, ih]

theorem norm_conjToWeightedHardy (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖conjToWeightedHardy T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ ?_
    rw [conjToWeightedHardy_apply, LinearIsometryEquiv.norm_map]
    simpa [toTauCetiHardy] using T.le_opNorm (toTauCetiHardy f)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have h := (conjToWeightedHardy T).le_opNorm
      (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv x)
    rw [conjToWeightedHardy_apply, toTauCetiHardy,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h
    exact h

theorem adjoint_conjToWeightedHardy (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ContinuousLinearMap.adjoint (conjToWeightedHardy T) =
      conjToWeightedHardy (ContinuousLinearMap.adjoint T) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, conjToWeightedHardy_apply,
    conjToWeightedHardy_apply]
  have h1 : ⟪ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (T (toTauCetiHardy g)), f⟫_ℂ =
      ⟪T (toTauCetiHardy g), toTauCetiHardy f⟫_ℂ := by
    have hinv : f = ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (toTauCetiHardy f) :=
      (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply f).symm
    conv_lhs => rw [hinv]
    exact ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv _ _
  have h2 : ⟪g, ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
      (ContinuousLinearMap.adjoint T (toTauCetiHardy f))⟫_ℂ =
      ⟪toTauCetiHardy g, ContinuousLinearMap.adjoint T (toTauCetiHardy f)⟫_ℂ := by
    have hinv : g = ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (toTauCetiHardy g) :=
      (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply g).symm
    conv_lhs => rw [hinv]
    exact ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv _ _
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right]

theorem conjToWeightedHardy_injective : Function.Injective conjToWeightedHardy := by
  intro S T hST
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h := congrArg (fun L ↦ L (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv x)) hST
  simp only [conjToWeightedHardy_apply, toTauCetiHardy,
    LinearIsometryEquiv.symm_apply_apply] at h
  exact ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.injective h

theorem conjToWeightedHardy_surjective : Function.Surjective conjToWeightedHardy := by
  intro L
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    ((toTauCetiHardy : UnitWeightedHardy →L[ℂ] TauCeti.HardySpace).comp L).comp
      (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv :
        TauCeti.HardySpace →L[ℂ] UnitWeightedHardy)
  refine ⟨T, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [conjToWeightedHardy_apply]
  change ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
    (toTauCetiHardy (L (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (toTauCetiHardy f)))) =
    L f
  rw [ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply,
    ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply]

theorem conjToWeightedHardy_eq_iff {S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} :
    conjToWeightedHardy S = conjToWeightedHardy T ↔ S = T :=
  conjToWeightedHardy_injective.eq_iff

theorem commute_conjToWeightedHardy_iff {S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} :
    Commute (conjToWeightedHardy S) (conjToWeightedHardy T) ↔ Commute S T := by
  constructor
  · intro h
    refine conjToWeightedHardy_injective ?_
    change conjToWeightedHardy (S.comp T) = conjToWeightedHardy (T.comp S)
    rw [conjToWeightedHardy_comp, conjToWeightedHardy_comp]
    exact h
  · intro h
    change (conjToWeightedHardy S).comp (conjToWeightedHardy T) =
      (conjToWeightedHardy T).comp (conjToWeightedHardy S)
    rw [← conjToWeightedHardy_comp, ← conjToWeightedHardy_comp]
    exact congrArg conjToWeightedHardy h

/-! ### 1. Transported Toeplitz and Hankel Operators on `UnitWeightedHardy` -/

/-- The Toeplitz operator `T_a` with symbol `a ∈ L^∞(𝕋)` transported unitarily to
`UnitWeightedHardy`. -/
def weightedHardyToeplitz (a : CircleLInfty) :
    UnitWeightedHardy →L[ℂ] UnitWeightedHardy :=
  conjToWeightedHardy (TauCeti.toeplitz a)

theorem weightedHardyToeplitz_def (a : CircleLInfty) :
    weightedHardyToeplitz a = conjToWeightedHardy (TauCeti.toeplitz a) := by
  rfl

/-- The Hankel operator `H_a` with symbol `a ∈ L^∞(𝕋)` transported unitarily to
`UnitWeightedHardy` via the flip `TauCeti.hardyFlip : hardySubmoduleᗮ ≃ₗᵢ[ℂ] HardySpace` and
`tauCetiHardyEquiv`. -/
def weightedHardyHankel (a : CircleLInfty) :
    UnitWeightedHardy →L[ℂ] UnitWeightedHardy :=
  ((ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv :
      TauCeti.HardySpace →L[ℂ] UnitWeightedHardy).comp
    ((TauCeti.hardyFlip : ↥TauCeti.hardySubmoduleᗮ →L[ℂ] TauCeti.HardySpace).comp
      (TauCeti.hankel a))).comp
    (toTauCetiHardy : UnitWeightedHardy →L[ℂ] TauCeti.HardySpace)

theorem weightedHardyHankel_def (a : CircleLInfty) :
    weightedHardyHankel a =
      ((ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv :
          TauCeti.HardySpace →L[ℂ] UnitWeightedHardy).comp
        ((TauCeti.hardyFlip : ↥TauCeti.hardySubmoduleᗮ →L[ℂ] TauCeti.HardySpace).comp
          (TauCeti.hankel a))).comp
        (toTauCetiHardy : UnitWeightedHardy →L[ℂ] TauCeti.HardySpace) := by
  rfl

@[simp, grind =] theorem weightedHardyToeplitz_apply (a : CircleLInfty) (f : UnitWeightedHardy) :
    weightedHardyToeplitz a f =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
        (TauCeti.toeplitz a (toTauCetiHardy f)) := by
  rfl

@[simp, grind =] theorem weightedHardyHankel_apply (a : CircleLInfty) (f : UnitWeightedHardy) :
    weightedHardyHankel a f =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
        (TauCeti.hardyFlip (TauCeti.hankel a (toTauCetiHardy f))) := by
  rfl

theorem norm_weightedHardyToeplitz (a : CircleLInfty) :
    ‖weightedHardyToeplitz a‖ = ‖a‖ := by
  rw [weightedHardyToeplitz_def, norm_conjToWeightedHardy, TauCeti.norm_toeplitz]

theorem norm_weightedHardyHankel_le (a : CircleLInfty) :
    ‖weightedHardyHankel a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun f ↦ ?_
  rw [weightedHardyHankel_apply, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  calc ‖TauCeti.hankel a (toTauCetiHardy f)‖
      ≤ ‖TauCeti.hankel a‖ * ‖toTauCetiHardy f‖ := (TauCeti.hankel a).le_opNorm _
    _ ≤ ‖a‖ * ‖f‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right (TauCeti.norm_hankel_le a) (norm_nonneg f)

theorem weightedHardyToeplitz_const (c : ℂ) :
    weightedHardyToeplitz (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) =
      c • ContinuousLinearMap.id ℂ UnitWeightedHardy := by
  rw [weightedHardyToeplitz_def, TauCeti.toeplitz_const, conjToWeightedHardy_smul,
    conjToWeightedHardy_id]

theorem weightedHardyHankel_const (c : ℂ) :
    weightedHardyHankel (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) = 0 :=
  ContinuousLinearMap.ext fun f ↦ by
    simp [weightedHardyHankel_apply, TauCeti.hankel_const]

theorem adjoint_weightedHardyToeplitz (a : CircleLInfty) :
    ContinuousLinearMap.adjoint (weightedHardyToeplitz a) =
      weightedHardyToeplitz (star a) := by
  rw [weightedHardyToeplitz_def, adjoint_conjToWeightedHardy, TauCeti.adjoint_toeplitz]
  rfl

theorem inner_monomial_weightedHardyToeplitz_monomial (a : CircleLInfty) (m n : ℕ) :
    ⟪Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) m,
      weightedHardyToeplitz a
        (Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n)⟫_ℂ =
      fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((m : ℤ) - (n : ℤ)) := by
  rw [weightedHardyToeplitz_apply]
  have hm : Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) m =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (TauCeti.hardyBasis m) :=
    (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_hardyBasis m).symm
  have hn : Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (TauCeti.hardyBasis n) :=
    (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_hardyBasis n).symm
  rw [hm, hn, toTauCetiHardy, LinearIsometryEquiv.symm_apply_apply,
    ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv]
  exact TauCeti.inner_hardyBasis_toeplitz_hardyBasis a m n

theorem inner_monomial_weightedHardyHankel_monomial (a : CircleLInfty) (i j : ℕ) :
    ⟪Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) i,
      weightedHardyHankel a
        (Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) j)⟫_ℂ =
      fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (-((i : ℤ) + (j : ℤ) + 1)) := by
  rw [weightedHardyHankel_apply]
  have hi : Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) i =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (TauCeti.hardyBasis i) :=
    (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_hardyBasis i).symm
  have hj : Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) j =
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (TauCeti.hardyBasis j) :=
    (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_hardyBasis j).symm
  rw [hi, hj, toTauCetiHardy, LinearIsometryEquiv.symm_apply_apply]
  rw [ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv (TauCeti.hardyBasis i)
    (TauCeti.hardyFlip (TauCeti.hankel a (TauCeti.hardyBasis j)))]
  rw [← TauCeti.hardyFlip_negativeHardyBasis i, TauCeti.hardyFlip.inner_map_map]
  have h := TauCeti.inner_negativeHardyBasis_hankel_hardyBasis a i j
  have hidx : -(i : ℤ) - 1 - (j : ℤ) = -((i : ℤ) + (j : ℤ) + 1) := by ring
  simpa only [hidx] using h

theorem weightedHardyHankel_eq_zero_iff (a : CircleLInfty) :
    weightedHardyHankel a = 0 ↔
      ∀ k : ℤ, k < 0 → fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) k = 0 := by
  rw [← TauCeti.hankel_eq_zero_iff a]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := congrArg (fun L ↦ L (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv x)) h
    rw [weightedHardyHankel_apply, toTauCetiHardy, LinearIsometryEquiv.symm_apply_apply] at hx
    have hx0 : ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
        (TauCeti.hardyFlip (TauCeti.hankel a x)) = 0 := by
      simpa using hx
    have h1 : TauCeti.hardyFlip (TauCeti.hankel a x) = 0 :=
      ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.injective (by simpa using hx0)
    have h2 : TauCeti.hankel a x = 0 := TauCeti.hardyFlip.injective (by simpa using h1)
    simpa using h2
  · intro h
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp [weightedHardyHankel_apply, h]

theorem weightedHardyToeplitz_comp_sub_weightedHardyToeplitz (a b : CircleLInfty) :
    weightedHardyToeplitz (a * b) -
        (weightedHardyToeplitz a).comp (weightedHardyToeplitz b) =
      (ContinuousLinearMap.adjoint (weightedHardyHankel (star a))).comp
        (weightedHardyHankel b) := by
  have htc : TauCeti.toeplitz (a * b) - (TauCeti.toeplitz a).comp (TauCeti.toeplitz b) =
      (ContinuousLinearMap.adjoint (TauCeti.hankel (star a))).comp (TauCeti.hankel b) := by
    have h := TauCeti.toeplitz_comp_sub_toeplitz a b
    have hneg := congrArg Neg.neg h
    simpa only [neg_sub, neg_neg] using hneg
  have hconj : weightedHardyToeplitz (a * b) -
      (weightedHardyToeplitz a).comp (weightedHardyToeplitz b) =
      conjToWeightedHardy ((ContinuousLinearMap.adjoint (TauCeti.hankel (star a))).comp
        (TauCeti.hankel b)) := by
    calc weightedHardyToeplitz (a * b) -
            (weightedHardyToeplitz a).comp (weightedHardyToeplitz b)
        = conjToWeightedHardy (TauCeti.toeplitz (a * b)) -
            (conjToWeightedHardy (TauCeti.toeplitz a)).comp
              (conjToWeightedHardy (TauCeti.toeplitz b)) := rfl
      _ = conjToWeightedHardy (TauCeti.toeplitz (a * b)) -
            conjToWeightedHardy ((TauCeti.toeplitz a).comp (TauCeti.toeplitz b)) := by
            rw [conjToWeightedHardy_comp]
      _ = conjToWeightedHardy
            (TauCeti.toeplitz (a * b) - (TauCeti.toeplitz a).comp (TauCeti.toeplitz b)) :=
            (conjToWeightedHardy_sub _ _).symm
      _ = conjToWeightedHardy ((ContinuousLinearMap.adjoint (TauCeti.hankel (star a))).comp
            (TauCeti.hankel b)) := by rw [htc]
  rw [hconj]
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  have hlhs : ⟪g, conjToWeightedHardy
      ((ContinuousLinearMap.adjoint (TauCeti.hankel (star a))).comp (TauCeti.hankel b)) f⟫_ℂ =
      ⟪TauCeti.hankel (star a) (toTauCetiHardy g), TauCeti.hankel b (toTauCetiHardy f)⟫_ℂ := by
    rw [conjToWeightedHardy_apply, ContinuousLinearMap.comp_apply]
    have hinv : g = ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv (toTauCetiHardy g) :=
      (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.apply_symm_apply g).symm
    conv_lhs => rw [hinv]
    rw [ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv,
      ContinuousLinearMap.adjoint_inner_right]
  have hrhs : ⟪g, ((ContinuousLinearMap.adjoint (weightedHardyHankel (star a))).comp
      (weightedHardyHankel b)) f⟫_ℂ =
      ⟪TauCeti.hankel (star a) (toTauCetiHardy g), TauCeti.hankel b (toTauCetiHardy f)⟫_ℂ :=
    calc ⟪g, ((ContinuousLinearMap.adjoint (weightedHardyHankel (star a))).comp
            (weightedHardyHankel b)) f⟫_ℂ
        = ⟪g, (ContinuousLinearMap.adjoint (weightedHardyHankel (star a)))
            (weightedHardyHankel b f)⟫_ℂ := rfl
      _ = ⟪weightedHardyHankel (star a) g, weightedHardyHankel b f⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right (weightedHardyHankel (star a)) g
              (weightedHardyHankel b f)
      _ = ⟪ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
              (TauCeti.hardyFlip (TauCeti.hankel (star a) (toTauCetiHardy g))),
            ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
              (TauCeti.hardyFlip (TauCeti.hankel b (toTauCetiHardy f)))⟫_ℂ := rfl
      _ = ⟪TauCeti.hardyFlip (TauCeti.hankel (star a) (toTauCetiHardy g)),
            TauCeti.hardyFlip (TauCeti.hankel b (toTauCetiHardy f))⟫_ℂ :=
            ComplexAnalysis.DiskSpaceInterop.inner_tauCetiHardyEquiv _ _
      _ = ⟪TauCeti.hankel (star a) (toTauCetiHardy g),
            TauCeti.hankel b (toTauCetiHardy f)⟫_ℂ :=
            TauCeti.hardyFlip.inner_map_map _ _
  exact hlhs.trans hrhs.symm

/-! ### 2. Unilateral Shift Bridge (`shiftCLM` vs `TauCeti.toeplitz (fourierLp 1 ∞ 1)`) -/

/-- The canonical unilateral shift `S : f(z) ↦ z f(z)` on `UnitWeightedHardy`. -/
def unitWeightedShift : UnitWeightedHardy →L[ℂ] UnitWeightedHardy :=
  Complex.WeightedHardySpace.shiftCLM (β := fun _ : ℕ ↦ (1 : ℝ)) hasBoundedShift_unitWeight

theorem unitWeightedShift_def :
    unitWeightedShift =
      Complex.WeightedHardySpace.shiftCLM
        (β := fun _ : ℕ ↦ (1 : ℝ)) hasBoundedShift_unitWeight := by
  rfl

theorem unitWeightedShift_eq_weightedHardyToeplitz_fourierLp_one :
    unitWeightedShift = weightedHardyToeplitz (fourierLp (T := 1) ∞ 1) := by
  refine ContinuousLinearMap.ext fun f ↦ Complex.WeightedHardySpace.ext fun z hz ↦ ?_
  have hshift : unitWeightedShift f z = z * f z :=
    Complex.WeightedHardySpace.shiftCLM_apply_of_mem hasBoundedShift_unitWeight f hz
  rw [hshift, weightedHardyToeplitz_apply]
  have hev : (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
      (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (toTauCetiHardy f))) z =
      (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (toTauCetiHardy f)).diskFunction z :=
    ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_apply_of_mem _ hz
  rw [hev]
  have hdisk : (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (toTauCetiHardy f)).diskFunction z =
      z * (toTauCetiHardy f).diskFunction z := by
    rw [← PaperLib.HardySpace.analyticToeplitz_id_eq_toeplitz_fourierLp_one,
      PaperLib.HardySpace.diskFunction_analyticToeplitz _ _ hz]
  rw [hdisk, ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_symm_diskFunction f hz]

theorem unitWeightedShift_pow_eq_weightedHardyToeplitz (m : ℕ) :
    unitWeightedShift ^ m = weightedHardyToeplitz (fourierLp (T := 1) ∞ (m : ℤ)) := by
  rw [unitWeightedShift_eq_weightedHardyToeplitz_fourierLp_one, weightedHardyToeplitz_def,
    weightedHardyToeplitz_def, ← conjToWeightedHardy_pow (TauCeti.toeplitz (fourierLp (T :=
      1) ∞ 1)) m,
    ← TauCeti.toeplitz_fourierLp_natCast m]

theorem isometry_unitWeightedShift : Isometry unitWeightedShift := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [unitWeightedShift_eq_weightedHardyToeplitz_fourierLp_one, dist_eq_norm, dist_eq_norm,
    ← map_sub, weightedHardyToeplitz_apply, LinearIsometryEquiv.norm_map]
  have h1 := TauCeti.isometry_toeplitz_fourierLp_natCast 1
  have hnorm : ‖TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (toTauCetiHardy (f - g))‖ =
      ‖toTauCetiHardy (f - g)‖ := by
    have hd := h1.dist_eq (toTauCetiHardy (f - g)) 0
    simpa [dist_eq_norm] using hd
  rw [hnorm, LinearIsometryEquiv.norm_map]

theorem norm_unitWeightedShift : ‖unitWeightedShift‖ = 1 := by
  have hsq : ‖unitWeightedShift‖ ^ 2 = 1 := by
    rw [unitWeightedShift_def, Complex.WeightedHardySpace.norm_shiftCLM_sq_eq]
    simp
  nlinarith [norm_nonneg unitWeightedShift]

theorem adjoint_unitWeightedShift_comp_self :
    (ContinuousLinearMap.adjoint unitWeightedShift).comp unitWeightedShift =
      ContinuousLinearMap.id ℂ UnitWeightedHardy := by
  refine ContinuousLinearMap.ext fun f ↦ Complex.WeightedHardySpace.ext_coeff fun n ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, unitWeightedShift_def,
    Complex.WeightedHardySpace.adjoint_shiftCLM_coeff,
    Complex.WeightedHardySpace.coeff_shiftCLM_succ]
  simp

theorem unitWeightedShift_selfCommutator_monomial_zero :
    ((ContinuousLinearMap.adjoint unitWeightedShift).comp unitWeightedShift -
        unitWeightedShift.comp (ContinuousLinearMap.adjoint unitWeightedShift))
      (Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0) =
      Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0 := by
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, unitWeightedShift_def,
    Complex.WeightedHardySpace.adjoint_shiftCLM_monomial_zero, map_zero, sub_zero,
    Complex.WeightedHardySpace.shiftCLM_monomial,
    Complex.WeightedHardySpace.adjoint_shiftCLM_monomial_succ]
  simp

theorem unitWeightedShift_selfCommutator_monomial_succ (n : ℕ) :
    ((ContinuousLinearMap.adjoint unitWeightedShift).comp unitWeightedShift -
        unitWeightedShift.comp (ContinuousLinearMap.adjoint unitWeightedShift))
      (Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) (n + 1)) = 0 := by
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, unitWeightedShift_def,
    Complex.WeightedHardySpace.shiftCLM_monomial,
    Complex.WeightedHardySpace.adjoint_shiftCLM_monomial_succ,
    Complex.WeightedHardySpace.adjoint_shiftCLM_monomial_succ]
  simp [Complex.WeightedHardySpace.shiftCLM_monomial]

/-! ### 3. Analytic Toeplitz–Multiplier Identification (`H^∞(𝔻)` vs `hardyMultiplierAlgebra`) -/

/-- The analytic Toeplitz operator on `UnitWeightedHardy` associated with a bounded holomorphic
function `ψ ∈ H^∞(𝔻)`, acting pointwise by `(T_ψ f)(z) = ψ(z) f(z)`. -/
def weightedHardyAnalyticToeplitz (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    UnitWeightedHardy →L[ℂ] UnitWeightedHardy :=
  conjToWeightedHardy (PaperLib.HardySpace.analyticToeplitz ψ hψ)

theorem weightedHardyAnalyticToeplitz_def (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    weightedHardyAnalyticToeplitz ψ hψ =
      conjToWeightedHardy (PaperLib.HardySpace.analyticToeplitz ψ hψ) := by
  rfl

@[simp, grind =] theorem weightedHardyAnalyticToeplitz_apply_of_mem (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ)
    (f : UnitWeightedHardy) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedHardyAnalyticToeplitz ψ hψ f z = ψ z * f z := by
  rw [weightedHardyAnalyticToeplitz_def, conjToWeightedHardy_apply]
  have hev : (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv
      (PaperLib.HardySpace.analyticToeplitz ψ hψ (toTauCetiHardy f))) z =
      (PaperLib.HardySpace.analyticToeplitz ψ hψ (toTauCetiHardy f)).diskFunction z :=
    ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_apply_of_mem _ hz
  rw [hev, PaperLib.HardySpace.diskFunction_analyticToeplitz hψ _ hz,
    ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv_symm_diskFunction f hz]

theorem norm_weightedHardyAnalyticToeplitz_eq (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    ‖weightedHardyAnalyticToeplitz ψ hψ‖ = sSup ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) := by
  rw [weightedHardyAnalyticToeplitz_def, norm_conjToWeightedHardy,
    PaperLib.HardySpace.norm_analyticToeplitz_eq hψ]

/-- **Analytic Toeplitz–Hardy Multiplier Bridge**: every bounded holomorphic disk function
`ψ ∈ H^∞(𝔻)` corresponds to a unique boundary multiplier `a ∈ TauCeti.hardyMultiplierAlgebra`
whose transported Toeplitz operator `weightedHardyToeplitz a` acts pointwise as multiplication by
`ψ`, commutes with the unilateral shift, and satisfies the exact isometric norm identity
`‖weightedHardyToeplitz a‖ = ‖a‖ = sup_{z ∈ 𝔻} |ψ(z)|`. -/
theorem analyticToeplitz_eq_hardyMultiplier (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) ψ) :
    ∃! a : TauCeti.hardyMultiplierAlgebra,
      weightedHardyToeplitz (a : CircleLInfty) = weightedHardyAnalyticToeplitz ψ hψ ∧
      (∀ (f : UnitWeightedHardy) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        weightedHardyToeplitz (a : CircleLInfty) f z = ψ z * f z) ∧
      ‖weightedHardyToeplitz (a : CircleLInfty)‖ = ‖(a : CircleLInfty)‖ ∧
      ‖weightedHardyToeplitz (a : CircleLInfty)‖ =
        sSup ((fun z : ℂ ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) := by
  obtain ⟨a, ha_eq, ha_uniq⟩ :=
    PaperLib.HardySpace.existsUnique_hardyMultiplierAlgebra_toeplitz_eq_analyticToeplitz hψ
  refine ⟨a, ?_, ?_⟩
  · have hT : weightedHardyToeplitz (a : CircleLInfty) = weightedHardyAnalyticToeplitz ψ hψ := by
      rw [weightedHardyToeplitz_def, weightedHardyAnalyticToeplitz_def, ha_eq]
    refine ⟨hT, fun f _ hz ↦ ?_, norm_weightedHardyToeplitz _, ?_⟩
    · rw [hT, weightedHardyAnalyticToeplitz_apply_of_mem ψ hψ f hz]
    · rw [hT, norm_weightedHardyAnalyticToeplitz_eq ψ hψ]
  · intro b hb
    have hb_tc :
        TauCeti.toeplitz (b : CircleLInfty) = PaperLib.HardySpace.analyticToeplitz ψ hψ :=
      conjToWeightedHardy_injective (by simpa [weightedHardyToeplitz_def,
        weightedHardyAnalyticToeplitz_def] using hb.1)
    have hval : (b : CircleLInfty) = (a : CircleLInfty) :=
      TauCeti.toeplitz_injective (hb_tc.trans ha_eq.symm)
    exact Subtype.ext hval

/-! ### 4. Brown–Halmos Characterization, Shift Commutant & Hankel-Product Coupling -/

/-- **Brown–Halmos Theorem on `UnitWeightedHardy`**: an operator `T` on `UnitWeightedHardy` is a
Toeplitz operator `weightedHardyToeplitz a` (with unique symbol `a ∈ L^∞(𝕋)`) if and only if
`S^* T S = T`. -/
theorem existsUnique_weightedHardyToeplitz_iff (T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
    (∃! a : CircleLInfty, weightedHardyToeplitz a = T) ↔
      ((ContinuousLinearMap.adjoint unitWeightedShift).comp T).comp unitWeightedShift = T := by
  obtain ⟨T₀, rfl⟩ := conjToWeightedHardy_surjective T
  have h1 : (∃! a : CircleLInfty, weightedHardyToeplitz a = conjToWeightedHardy T₀) ↔
      (∃! a : CircleLInfty, TauCeti.toeplitz a = T₀) := by
    constructor
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, conjToWeightedHardy_injective (by simpa [weightedHardyToeplitz_def] using ha),
        fun b hb ↦ hu b (by dsimp only; rw [weightedHardyToeplitz_def, hb])⟩
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, by dsimp only; rw [weightedHardyToeplitz_def, ha],
        fun b hb ↦ hu b (conjToWeightedHardy_injective (by
          simpa [weightedHardyToeplitz_def] using hb))⟩
  rw [h1, TauCeti.existsUnique_toeplitz_eq_iff_adjoint_comp_comp_eq T₀]
  have hrhs : ((ContinuousLinearMap.adjoint unitWeightedShift).comp (conjToWeightedHardy T₀)).comp
      unitWeightedShift =
      conjToWeightedHardy
        ((ContinuousLinearMap.adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1))).comp
          (T₀.comp (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)))) := by
    rw [unitWeightedShift_eq_weightedHardyToeplitz_fourierLp_one, weightedHardyToeplitz_def,
      adjoint_conjToWeightedHardy, ContinuousLinearMap.comp_assoc,
      ← conjToWeightedHardy_comp, ← conjToWeightedHardy_comp]
  rw [hrhs, conjToWeightedHardy_eq_iff]

/-- **Analytic Shift Commutant Characterization on `UnitWeightedHardy`**: an operator `T` commutes
with `unitWeightedShift` if and only if `T = weightedHardyToeplitz a` for a unique analytic
multiplier `a ∈ TauCeti.hardyMultiplierAlgebra`. -/
theorem existsUnique_analyticToeplitz_iff_commute
    (T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
    (∃! a : TauCeti.hardyMultiplierAlgebra, weightedHardyToeplitz (a : CircleLInfty) = T) ↔
      Commute T unitWeightedShift := by
  obtain ⟨T₀, rfl⟩ := conjToWeightedHardy_surjective T
  have h1 : (∃! a : TauCeti.hardyMultiplierAlgebra,
        weightedHardyToeplitz (a : CircleLInfty) = conjToWeightedHardy T₀) ↔
      (∃! a : TauCeti.hardyMultiplierAlgebra, TauCeti.toeplitz (a : CircleLInfty) = T₀) := by
    constructor
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, conjToWeightedHardy_injective (by simpa [weightedHardyToeplitz_def] using ha),
        fun b hb ↦ hu b (by dsimp only; rw [weightedHardyToeplitz_def, hb])⟩
    · rintro ⟨a, ha, hu⟩
      refine ⟨a, by dsimp only; rw [weightedHardyToeplitz_def, ha],
        fun b hb ↦ hu b (conjToWeightedHardy_injective (by
          simpa [weightedHardyToeplitz_def] using hb))⟩
  rw [h1, TauCeti.existsUnique_toeplitz_eq_iff_commute T₀,
    unitWeightedShift_eq_weightedHardyToeplitz_fourierLp_one, weightedHardyToeplitz_def,
    commute_conjToWeightedHardy_iff]

/-- **Brown–Halmos Commutant & Hankel-Product Coupling Theorem**: unifies on `UnitWeightedHardy`
the fundamental algebraic coupling `T_{a b} - T_a T_b = H_{ā}^* H_b`, the Brown–Halmos Toeplitz
characterization `S^* T S = T`, the analytic shift-commutant characterization
`T S = S T ↔ ∃! a ∈ H^∞, T = T_a`, and the analytic multiplicativity law `T_{a b} = T_a T_b`
for `b ∈ H^∞(𝕋)`. -/
theorem brownHalmos_commutant_hankelProduct_identity :
    (∀ a b : CircleLInfty,
        weightedHardyToeplitz (a * b) -
            (weightedHardyToeplitz a).comp (weightedHardyToeplitz b) =
          (ContinuousLinearMap.adjoint (weightedHardyHankel (star a))).comp
            (weightedHardyHankel b)) ∧
      (∀ T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy,
        (∃! a : CircleLInfty, weightedHardyToeplitz a = T) ↔
          ((ContinuousLinearMap.adjoint unitWeightedShift).comp T).comp unitWeightedShift = T) ∧
      (∀ T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy,
        (∃! a : TauCeti.hardyMultiplierAlgebra, weightedHardyToeplitz (a : CircleLInfty) = T) ↔
          Commute T unitWeightedShift) ∧
      (∀ (a : CircleLInfty) (b : TauCeti.hardyMultiplierAlgebra),
        weightedHardyToeplitz (a * (b : CircleLInfty)) =
          (weightedHardyToeplitz a).comp (weightedHardyToeplitz (b : CircleLInfty))) := by
  refine ⟨weightedHardyToeplitz_comp_sub_weightedHardyToeplitz,
    existsUnique_weightedHardyToeplitz_iff,
    existsUnique_analyticToeplitz_iff_commute,
    fun a b ↦ ?_⟩
  have hb_zero : weightedHardyHankel (b : CircleLInfty) = 0 := by
    rw [weightedHardyHankel_eq_zero_iff]
    exact (TauCeti.mem_hardyMultiplierAlgebra_iff (b : CircleLInfty)).mp b.2
  have hsub := weightedHardyToeplitz_comp_sub_weightedHardyToeplitz a (b : CircleLInfty)
  rw [hb_zero, ContinuousLinearMap.comp_zero, sub_eq_zero] at hsub
  exact hsub

/-! ### 5. Coburn's Alternative, Fredholm Index, and Shift Witnesses -/

private lemma ker_conjToWeightedHardy_eq_bot_iff
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    LinearMap.ker ((conjToWeightedHardy T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
        UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ ↔
      LinearMap.ker ((T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
        TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff] at h ⊢
    intro x hx
    have hmem : ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv x ∈
        LinearMap.ker ((conjToWeightedHardy T : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
          UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) := by
      rw [LinearMap.mem_ker] at hx ⊢
      have hTx : T x = 0 := hx
      change conjToWeightedHardy T (ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv x) = 0
      rw [conjToWeightedHardy_apply, toTauCetiHardy, LinearIsometryEquiv.symm_apply_apply,
        hTx, map_zero]
    exact ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.injective (by simpa using h _ hmem)
  · intro h
    rw [Submodule.eq_bot_iff] at h ⊢
    intro f hf
    have hmem : toTauCetiHardy f ∈
        LinearMap.ker ((T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
          TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
      rw [LinearMap.mem_ker] at hf ⊢
      change T (toTauCetiHardy f) = 0
      exact ComplexAnalysis.DiskSpaceInterop.tauCetiHardyEquiv.injective
        (by simpa [conjToWeightedHardy_apply] using hf)
    exact toTauCetiHardy.injective (by simpa using h _ hmem)

/-- **Coburn's Alternative on `UnitWeightedHardy`**: for every nonzero symbol `a ∈ L^∞(𝕋)`,
either `ker(weightedHardyToeplitz a) = {0}` or `ker((weightedHardyToeplitz a)^*) = {0}`. -/
theorem ker_weightedHardyToeplitz_eq_bot_or_ker_adjoint_eq_bot {a : CircleLInfty} (ha : a ≠ 0) :
    LinearMap.ker ((weightedHardyToeplitz a : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
        UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ ∨
      LinearMap.ker ((ContinuousLinearMap.adjoint (weightedHardyToeplitz a) :
        UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
          UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ := by
  rw [weightedHardyToeplitz_def, adjoint_conjToWeightedHardy,
    ker_conjToWeightedHardy_eq_bot_iff, ker_conjToWeightedHardy_eq_bot_iff]
  exact TauCeti.ker_toeplitz_eq_bot_or_ker_adjoint_toeplitz_eq_bot ha

/-- **Fredholm Index-Zero Invertibility Criterion on `UnitWeightedHardy`**: every Fredholm
transported Toeplitz operator `weightedHardyToeplitz a` of index `0` is invertible. -/
theorem isInvertible_weightedHardyToeplitz_of_isFredholm_of_index_eq_zero {a : CircleLInfty}
    (hT : (weightedHardyToeplitz a).IsFredholm) (h0 : (weightedHardyToeplitz a).index = 0) :
    (weightedHardyToeplitz a).IsInvertible := by
  by_cases ha : a = 0
  · subst ha
    have hzero : weightedHardyToeplitz 0 = 0 := by
      rw [weightedHardyToeplitz_def, map_zero, conjToWeightedHardy_zero]
    rw [hzero] at hT
    have hfin : FiniteDimensional ℂ UnitWeightedHardy := by
      have hker : LinearMap.ker ((0 : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
          UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊤ := by
        rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
      have hfd : FiniteDimensional ℂ (⊤ : Submodule ℂ UnitWeightedHardy) := by
        rw [← hker]
        exact hT.finite_ker
      exact Module.Finite.equiv (Submodule.topEquiv :
        (⊤ : Submodule ℂ UnitWeightedHardy) ≃ₗ[ℂ] UnitWeightedHardy)
    exfalso
    let b := Complex.WeightedHardySpace.hilbertBasis (fun _ : ℕ ↦ (1 : ℝ))
    let N := Module.finrank ℂ UnitWeightedHardy + 1
    have hli : LinearIndependent ℂ (fun i : Fin N ↦ (b i.1 : UnitWeightedHardy)) :=
      b.orthonormal.linearIndependent.comp (fun i : Fin N ↦ i.1) Fin.val_injective
    have hcard : Fintype.card (Fin N) ≤ Module.finrank ℂ UnitWeightedHardy :=
      hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, N] at hcard
    omega
  · exact hT.isInvertible_of_index_eq_zero h0
      (ker_weightedHardyToeplitz_eq_bot_or_ker_adjoint_eq_bot ha)

/-- The unilateral shift `unitWeightedShift` is injective (`ker S = ⊥`) while `monomial 0` is a
nonzero element of `ker S^*`. -/
theorem unitWeightedShift_ker_and_adjoint_ker_witness :
    LinearMap.ker ((unitWeightedShift : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
        UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ ∧
      Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0 ≠ 0 ∧
      Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0 ∈
        LinearMap.ker ((ContinuousLinearMap.adjoint unitWeightedShift :
          UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
            UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : unitWeightedShift f = 0 := hf
    exact isometry_unitWeightedShift.injective (by simpa using h0)
  · intro h0
    have hc := congrArg (fun g : UnitWeightedHardy ↦ g.coeff 0) h0
    simp at hc
  · rw [LinearMap.mem_ker]
    change ContinuousLinearMap.adjoint unitWeightedShift
      (Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0) = 0
    exact Complex.WeightedHardySpace.adjoint_shiftCLM_monomial_zero hasBoundedShift_unitWeight

/-- **Coburn Alternative and Fredholm Index–Shift Bridge**: combines Coburn's alternative on
`UnitWeightedHardy`, index-zero Fredholm invertibility of transported Toeplitz operators, the
unilateral shift isometry `S^* S = 1`, its rank-one self-commutator on monomials, and concrete
kernel/cokernel witnesses (`T_1 = 1` invertible; `ker S = ⊥` with `1 ∈ ker S^* \ {0}`). -/
theorem coburnAlternative_fredholmIndex_shift_bridge :
    (∀ {a : CircleLInfty}, a ≠ 0 →
        LinearMap.ker ((weightedHardyToeplitz a : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
            UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ ∨
          LinearMap.ker ((ContinuousLinearMap.adjoint (weightedHardyToeplitz a) :
            UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
              UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥) ∧
      (∀ {a : CircleLInfty},
        (weightedHardyToeplitz a).IsFredholm →
        (weightedHardyToeplitz a).index = 0 →
        (weightedHardyToeplitz a).IsInvertible) ∧
      ((ContinuousLinearMap.adjoint unitWeightedShift).comp unitWeightedShift =
        ContinuousLinearMap.id ℂ UnitWeightedHardy) ∧
      (LinearMap.ker ((unitWeightedShift : UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
          UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy) = ⊥ ∧
        Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0 ≠ 0 ∧
        Complex.WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) 0 ∈
          LinearMap.ker ((ContinuousLinearMap.adjoint unitWeightedShift :
            UnitWeightedHardy →L[ℂ] UnitWeightedHardy) :
              UnitWeightedHardy →ₗ[ℂ] UnitWeightedHardy)) ∧
      ((weightedHardyToeplitz (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (1 : ℂ))) =
        ContinuousLinearMap.id ℂ UnitWeightedHardy) := by
  refine ⟨fun ha ↦ ker_weightedHardyToeplitz_eq_bot_or_ker_adjoint_eq_bot ha,
    fun hT h0 ↦ isInvertible_weightedHardyToeplitz_of_isFredholm_of_index_eq_zero hT h0,
    adjoint_unitWeightedShift_comp_self,
    unitWeightedShift_ker_and_adjoint_ker_witness, ?_⟩
  rw [weightedHardyToeplitz_const, one_smul]

end Analysis.Toeplitz.HardyInterop
