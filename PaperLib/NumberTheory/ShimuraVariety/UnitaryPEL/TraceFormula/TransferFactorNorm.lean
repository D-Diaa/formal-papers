/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SmoothOrbitalTransfer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.ArthurSignIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.StableBaseChange

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz–Shelstad Transfer Factor Normalization and Global Product Formula

This module develops the textbook algebraic theory of Kottwitz–Shelstad transfer factor
normalization combining inner-form Kottwitz signs `e ∈ ℤˣ` and splitting-data / cocycle shifts
`u ∈ Rˣ`, its adjoint action on spectral character transfer, compatibility with parabolic
constant-term descent and parabolic induction, twisted base-change `θ`-symmetry and norm-fiber
locality, and global Artin–Kottwitz plus cocycle product cancellation for unitary PEL groups,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Local transfer factor normalization and definite parity laws (`TransferFactorNormalization`)**:
   defines `normalizedTransferFactor e u Δ = unitRescaleTransferFactor u
   (kottwitzRescaleTransferFactor e Δ)`, establishes pointwise evaluation, group functoriality
   (`1`, multiplication, inverse cancellation), exact support invariance, transferred orbital
   integral scaling, smooth orbital transfer equivariance, and the complete parity classification
   for definite unitary inner forms and elliptic endoscopic sign ratios
   (`definiteUnitary_endoscopic_transferFactor_parity_laws`).
2. **Adjoint spectral character transfer, parabolic descent, and twisted symmetry
   (`SpectralTransferNormalization`)**: proves that normalized transfer sections scale adjoint
   spectral character transfer by `((e : ℤ) : R) * (u : R)`, preserve orbital invariance, section
   independence, central characters, and self-duality
   (`spectralCharacterTransfer_normalizedTransferFactor`), commute with parabolic constant-term
   descent and parabolic induction (`normalizedTransferFactor_parabolic_descent_and_induction`),
   and preserve `θ`-invariance, `θ`-symmetrization, anti-invariant vanishing, swap-contragredient
   equivariance, and norm-fiber locality
   (`twistedBaseChange_transferFactor_theta_symmetry_and_normFiber`).
3. **Global transfer factor normalization and Artin–Kottwitz product cancellation
   (`GlobalTransferFactorNorm`)**: proves exact global scaling under local unit cocycles and
   Kottwitz signs (`globalTransferredOrbitalSum_unitRescale`,
   `globalTransferredOrbitalSum_normalizedTransferFactor`), simultaneous global sign-and-cocycle
   cancellation with unramified place extension (`global_transferFactor_product_cancellation`), and
   the global unitary and elliptic endoscopic reciprocity over `GlobalUnitaryInvariants`
   (`global_unitary_endoscopic_kottwitz_product_normalization`).

## Main definitions

* `PaperLib.TraceFormula.TransferFactor.normalizedTransferFactor`: simultaneous Kottwitz-sign
  `e : ℤˣ` and unit cocycle / basepoint-shift `u : Rˣ` normalization of a local transfer factor
  `Δ : ΓH → ΓG →₀ R`.

## Main results

* `PaperLib.TraceFormula.TransferFactor.kottwitzRescaleTransferFactor_apply`,
  `PaperLib.TraceFormula.TransferFactor.transferredOrbitalIntegral_unitRescale`,
  `PaperLib.TraceFormula.TransferFactor.unitRescaleTransferFactor_apply`,
  `PaperLib.TraceFormula.TransferFactor.normalizedTransferFactor_apply`,
  `PaperLib.TraceFormula.TransferFactor.unitRescaleTransferFactor_one`,
  `PaperLib.TraceFormula.TransferFactor.normalizedTransferFactor_one_one`,
  `PaperLib.TraceFormula.TransferFactor.unitRescaleTransferFactor_kottwitzRescale_comm`,
  `PaperLib.TraceFormula.TransferFactor.normalizedTransferFactor_mul`,
  `PaperLib.TraceFormula.TransferFactor.normalizedTransferFactor_inv_cancel`,
  `PaperLib.TraceFormula.TransferFactor.support_normalizedTransferFactor`,
  `PaperLib.TraceFormula.TransferFactor.transferredOrbitalIntegral_normalizedTransferFactor`,
  `PaperLib.TraceFormula.TransferFactor.isSmoothOrbitalTransfer_normalizedTransferFactor_iff`,
  `PaperLib.TraceFormula.TransferFactor.definiteUnitary_endoscopic_transferFactor_parity_laws`:
  pointwise scaling, group functoriality, support invariance, orbital transfer equivariance, and
  definite unitary / elliptic endoscopic parity laws.
* `TransferFactor.spectralCharacterTransfer_normalizedTransferFactor`,
  `TransferFactor.normalizedTransferFactor_parabolic_descent_and_induction`,
  `TransferFactor.twistedBaseChange_transferFactor_theta_symmetry_and_normFiber`:
  adjoint spectral character transfer normalization, parabolic descent and induction commutativity,
  and twisted base-change `θ`-symmetry and norm-fiber locality.
* `PaperLib.TraceFormula.TransferFactor.globalTransferredOrbitalSum_unitRescale`,
  `PaperLib.TraceFormula.TransferFactor.globalTransferredOrbitalSum_normalizedTransferFactor`,
  `PaperLib.TraceFormula.TransferFactor.global_transferFactor_product_cancellation`,
  `PaperLib.TraceFormula.TransferFactor.global_unitary_endoscopic_kottwitz_product_normalization`:
  global product rescaling, simultaneous Artin–Kottwitz and cocycle cancellation, unramified
  extension, and global unitary / elliptic endoscopic transfer normalization.

## References

* R. E. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. Amer. Math. Soc.
  **278** (1983), no. 1, 289–297, DOI 10.2307/1999316.
* R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. (2) **127** (1988), no. 3, 629–646.
* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press, 1989,
  DOI 10.1515/9781400882403.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990.
* R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque **255**, Société
  Mathématique de France, 1999.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace
  Formula*, Stab. Trace Formula Shimura Var. Arith. Appl. **1**, Int. Press, 2011, 429–470.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.TransferFactor

open PaperLib PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open scoped BigOperators

/-! ## Section 1: Kottwitz–Shelstad Transfer Factor Normalization and Parity Laws -/

section TransferFactorNormalization

variable {R : Type*} [CommRing R]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]

private lemma kottwitzRescale_eq_intCast_mul_local (e : ℤˣ) (c : R) :
    kottwitzRescale e c = ((e : ℤ) : R) * c := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [kottwitzRescale_one]
  · simp [kottwitzRescale_neg_one]

private lemma intUnit_mul_self_eq_one (e : ℤˣ) : e * e = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

private lemma transferredOrbitalIntegral_proj_single [DecidableEq ΓG]
    (Δ : ΓH → ΓG →₀ R) (γH : ΓH) (γG : ΓG) :
    transferredOrbitalIntegral Δ (fun γ : ΓG ↦ LinearMap.proj (R := R) γ) γH
        (Pi.single γG (1 : R)) = Δ γH γG := by
  rw [transferredOrbitalIntegral_apply, Finsupp.sum]
  by_cases hmem : γG ∈ (Δ γH).support
  · rw [Finset.sum_eq_single γG]
    · simp [LinearMap.proj_apply]
    · intro γ _ hne
      simp [LinearMap.proj_apply, Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd hmem hnot
  · have hzero : Δ γH γG = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hne : γ ≠ γG := fun heq ↦ hmem (heq ▸ hγ)
    simp [LinearMap.proj_apply, Pi.single_eq_of_ne hne]

/-- Combined Kottwitz–Shelstad transfer factor normalization applying an inner-form Kottwitz sign
`e : ℤˣ` and a unit cocycle / basepoint shift `u : Rˣ` to `Δ : ΓH → ΓG →₀ R`. -/
def normalizedTransferFactor (e : ℤˣ) (u : Rˣ) (Δ : ΓH → ΓG →₀ R) : ΓH → ΓG →₀ R :=
  unitRescaleTransferFactor u (kottwitzRescaleTransferFactor e Δ)

/-- Pointwise evaluation of `kottwitzRescaleTransferFactor e Δ` at `(γH, γG)`. -/
lemma kottwitzRescaleTransferFactor_apply (e : ℤˣ) (Δ : ΓH → ΓG →₀ R) (γH : ΓH) (γG : ΓG) :
    kottwitzRescaleTransferFactor e Δ γH γG = ((e : ℤ) : R) * Δ γH γG := by
  classical
  have h := transferredOrbitalIntegral_kottwitzRescale e Δ
    (fun γ : ΓG ↦ LinearMap.proj (R := R) γ) γH (Pi.single γG (1 : R))
  rwa [transferredOrbitalIntegral_proj_single, transferredOrbitalIntegral_proj_single,
    kottwitzRescale_eq_intCast_mul_local] at h

/-- Rescaling a transfer factor by a unit `u : Rˣ` scales every finite-class transferred orbital
integral by `(u : R)`. -/
lemma transferredOrbitalIntegral_unitRescale [Finite ΓH] (u : Rˣ) (Δ : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) (f : TG) :
    transferredOrbitalIntegral (unitRescaleTransferFactor u Δ) O γH f =
      (u : R) * transferredOrbitalIntegral Δ O γH f := by
  classical
  have _ : Fintype ΓH := Fintype.ofFinite ΓH
  let SO : ΓH → ((ΓH → R) →ₗ[R] R) := fun γ ↦ LinearMap.proj (R := R) γ
  let φ : ΓH → (ΓH → R) := fun γ ↦ Pi.single γ (1 : R)
  have hdual : ∀ γ₁ γ₂ : ΓH, SO γ₂ (φ γ₁) = if γ₂ = γ₁ then 1 else 0 := fun γ₁ γ₂ ↦ by
    simp [SO, φ, Pi.single_apply]
  have h1 : IsSmoothOrbitalTransfer Δ O SO f
      (∑ γ : ΓH, transferredOrbitalIntegral Δ O γ f • φ γ) :=
    exists_smoothOrbitalTransfer_of_dualFamily Δ O SO φ hdual f Finset.univ
      (fun γ hnot ↦ absurd (Finset.mem_univ γ) hnot)
  have h2 : IsSmoothOrbitalTransfer (unitRescaleTransferFactor u Δ) O SO f
      ((u : Rˣ) • ∑ γ : ΓH, transferredOrbitalIntegral Δ O γ f • φ γ) := by
    simpa only [inv_inv] using
      (isSmoothOrbitalTransfer_basepointShift_iff u⁻¹ Δ O SO f
        (∑ γ : ΓH, transferredOrbitalIntegral Δ O γ f • φ γ)).mpr h1
  have h3 : IsSmoothOrbitalTransfer (unitRescaleTransferFactor u Δ) O SO f
      (∑ γ : ΓH, transferredOrbitalIntegral (unitRescaleTransferFactor u Δ) O γ f • φ γ) :=
    exists_smoothOrbitalTransfer_of_dualFamily (unitRescaleTransferFactor u Δ) O SO φ hdual f
      Finset.univ (fun γ hnot ↦ absurd (Finset.mem_univ γ) hnot)
  have hker := (mem_stableOrbitalKernel_iff SO _).mp
    (sub_mem_stableOrbitalKernel_of_isSmoothOrbitalTransfer h3 h2) γH
  have hsum_eval : ∀ (a : ΓH → R), SO γH (∑ γ : ΓH, a γ • φ γ) = a γH := fun a ↦ by
    rw [map_sum, Finset.sum_eq_single γH]
    · simp [SO, φ]
    · intro γ _ hne; simp [SO, φ, Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd (Finset.mem_univ γH) hnot
  rw [map_sub, Units.smul_def, map_smul, smul_eq_mul, hsum_eval, hsum_eval, sub_eq_zero] at hker
  exact hker

/-- Pointwise evaluation of `unitRescaleTransferFactor u Δ` at `(γH, γG)` on finite `ΓH`. -/
lemma unitRescaleTransferFactor_apply [Finite ΓH] (u : Rˣ) (Δ : ΓH → ΓG →₀ R)
    (γH : ΓH) (γG : ΓG) :
    unitRescaleTransferFactor u Δ γH γG = (u : R) * Δ γH γG := by
  classical
  have h := transferredOrbitalIntegral_unitRescale u Δ
    (fun γ : ΓG ↦ LinearMap.proj (R := R) γ) γH (Pi.single γG (1 : R))
  rwa [transferredOrbitalIntegral_proj_single, transferredOrbitalIntegral_proj_single] at h

/-- Pointwise evaluation of `normalizedTransferFactor e u Δ` at `(γH, γG)` on finite `ΓH`. -/
lemma normalizedTransferFactor_apply [Finite ΓH] (e : ℤˣ) (u : Rˣ) (Δ : ΓH → ΓG →₀ R)
    (γH : ΓH) (γG : ΓG) :
    normalizedTransferFactor e u Δ γH γG = ((e : ℤ) : R) * (u : R) * Δ γH γG := by
  rw [normalizedTransferFactor, unitRescaleTransferFactor_apply,
    kottwitzRescaleTransferFactor_apply]
  ring

/-- Unit cocycle rescaling by `1 : Rˣ` fixes every transfer factor on finite `ΓH`. -/
@[simp]
lemma unitRescaleTransferFactor_one [Finite ΓH] (Δ : ΓH → ΓG →₀ R) :
    unitRescaleTransferFactor (1 : Rˣ) Δ = Δ := by
  funext γH; ext γG
  rw [unitRescaleTransferFactor_apply, Units.val_one, one_mul]

/-- Trivial normalization `(e, u) = (1, 1)` fixes every transfer factor on finite `ΓH`. -/
@[simp]
lemma normalizedTransferFactor_one_one [Finite ΓH] (Δ : ΓH → ΓG →₀ R) :
    normalizedTransferFactor (1 : ℤˣ) (1 : Rˣ) Δ = Δ := by
  rw [normalizedTransferFactor, kottwitzRescaleTransferFactor_one, unitRescaleTransferFactor_one]

/-- Kottwitz-sign rescaling and unit cocycle rescaling commute on finite `ΓH`. -/
lemma unitRescaleTransferFactor_kottwitzRescale_comm [Finite ΓH] (u : Rˣ) (e : ℤˣ)
    (Δ : ΓH → ΓG →₀ R) :
    unitRescaleTransferFactor u (kottwitzRescaleTransferFactor e Δ) =
      kottwitzRescaleTransferFactor e (unitRescaleTransferFactor u Δ) := by
  funext γH; ext γG
  rw [unitRescaleTransferFactor_apply, kottwitzRescaleTransferFactor_apply,
    kottwitzRescaleTransferFactor_apply, unitRescaleTransferFactor_apply]
  ring

/-- Multiplicativity of combined Kottwitz-sign and unit cocycle transfer factor normalization. -/
@[simp]
lemma normalizedTransferFactor_mul [Finite ΓH] (e₁ e₂ : ℤˣ) (u₁ u₂ : Rˣ) (Δ : ΓH → ΓG →₀ R) :
    normalizedTransferFactor e₁ u₁ (normalizedTransferFactor e₂ u₂ Δ) =
      normalizedTransferFactor (e₁ * e₂) (u₁ * u₂) Δ := by
  rw [normalizedTransferFactor, normalizedTransferFactor, normalizedTransferFactor,
    ← unitRescaleTransferFactor_kottwitzRescale_comm u₂ e₁,
    unitRescaleTransferFactor_mul, kottwitzRescaleTransferFactor_mul]

/-- Inverse cancellation of transfer factor normalization: applying `(e, u⁻¹)` after `(e, u)`
recovers `Δ` identically. -/
lemma normalizedTransferFactor_inv_cancel [Finite ΓH] (e : ℤˣ) (u : Rˣ) (Δ : ΓH → ΓG →₀ R) :
    normalizedTransferFactor e u⁻¹ (normalizedTransferFactor e u Δ) = Δ := by
  rw [normalizedTransferFactor_mul, intUnit_mul_self_eq_one, inv_mul_cancel,
    normalizedTransferFactor_one_one]

/-- Exact support invariance: normalizing a transfer factor by invertible `(e, u)` preserves
`(Δ γH).support` identically over any commutative ring `R`. -/
lemma support_normalizedTransferFactor [Finite ΓH] (e : ℤˣ) (u : Rˣ) (Δ : ΓH → ΓG →₀ R)
    (γH : ΓH) :
    (normalizedTransferFactor e u Δ γH).support = (Δ γH).support := by
  ext γG
  simp only [Finsupp.mem_support_iff, ne_eq, normalizedTransferFactor_apply]
  constructor
  · intro hne h0; exact hne (by rw [h0, mul_zero])
  · intro hne hmul
    have hinv : (((e : ℤ) : R) * ((u⁻¹ : Rˣ) : R)) * (((e : ℤ) : R) * (u : R)) = 1 := by
      have he : ((e : ℤ) : R) * ((e : ℤ) : R) = 1 := by
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp
      have hu : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (((e : ℤ) : R) * ((u⁻¹ : Rˣ) : R)) * (((e : ℤ) : R) * (u : R))
          = (((e : ℤ) : R) * ((e : ℤ) : R)) * (((u⁻¹ : Rˣ) : R) * (u : R)) := by ring
        _ = 1 := by rw [he, hu, mul_one]
    have h0 : Δ γH γG = 0 := by
      calc Δ γH γG = 1 * Δ γH γG := (one_mul _).symm
        _ = ((((e : ℤ) : R) * ((u⁻¹ : Rˣ) : R)) * (((e : ℤ) : R) * (u : R))) * Δ γH γG := by
              rw [hinv]
        _ = (((e : ℤ) : R) * ((u⁻¹ : Rˣ) : R)) * (((e : ℤ) : R) * (u : R) * Δ γH γG) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    exact hne h0

/-- Exact scaling of transferred orbital integrals under `normalizedTransferFactor e u Δ`. -/
theorem transferredOrbitalIntegral_normalizedTransferFactor [Finite ΓH] (e : ℤˣ) (u : Rˣ)
    (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) (f : TG) :
    transferredOrbitalIntegral (normalizedTransferFactor e u Δ) O γH f =
      ((e : ℤ) : R) * (u : R) * transferredOrbitalIntegral Δ O γH f := by
  rw [normalizedTransferFactor, transferredOrbitalIntegral_unitRescale,
    transferredOrbitalIntegral_kottwitzRescale, kottwitzRescale_eq_intCast_mul_local]
  ring

/-- **Simultaneous Kottwitz-Sign and Cocycle-Shift Smooth Orbital Transfer Equivariance**:
valid for arbitrary (possibly infinite) `ΓH` and `ΓG` over any commutative ring `R`. -/
theorem isSmoothOrbitalTransfer_normalizedTransferFactor_iff (e : ℤˣ) (u : Rˣ)
    (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f
        (((e : ℤ) : R) • ((u : R) • fH)) ↔
      IsSmoothOrbitalTransfer Δ O SO f fH := by
  have hsmul : ((e : ℤ) : R) • ((u : R) • fH) = (u : Rˣ) • (((e : ℤ) : R) • fH) := by
    rw [Units.smul_def, smul_comm]
  rw [normalizedTransferFactor, hsmul]
  have h1 := isSmoothOrbitalTransfer_basepointShift_iff u⁻¹ (kottwitzRescaleTransferFactor e Δ)
    O SO f (((e : ℤ) : R) • fH)
  rw [inv_inv] at h1
  exact h1.trans (isSmoothOrbitalTransfer_kottwitzRescale_iff e Δ O SO f fH)

/-- **Definite Unitary and Elliptic Endoscopic Transfer-Factor Parity Classification**:
synthesizes Kottwitz-sign and cocycle-shift transfer normalization across all ranks `n`, odd ranks,
even ranks `2 * m`, `n ≡ 2 (mod 4)`, and elliptic endoscopic transfers
`U(n₁) × U(n₂) ↪ U(n₁ + n₂)`. -/
theorem definiteUnitary_endoscopic_transferFactor_parity_laws (u : Rˣ)
    (Δqs : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    (∀ n : ℕ,
      IsSmoothOrbitalTransfer (normalizedTransferFactor (kottwitzSignDefinite n) u Δqs)
          O SO f (((kottwitzSignDefinite n : ℤ) : R) • ((u : R) • fH)) ↔
        IsSmoothOrbitalTransfer Δqs O SO f fH) ∧
    (∀ {n : ℕ}, Odd n →
      kottwitzSignDefinite n = 1 ∧
      (IsSmoothOrbitalTransfer (normalizedTransferFactor (kottwitzSignDefinite n) u Δqs)
          O SO f ((u : R) • fH) ↔
        IsSmoothOrbitalTransfer Δqs O SO f fH)) ∧
    (∀ m : ℕ,
      IsSmoothOrbitalTransfer (normalizedTransferFactor (kottwitzSignDefinite (2 * m)) u Δqs)
          O SO f (((-1 : R) ^ m) • ((u : R) • fH)) ↔
        IsSmoothOrbitalTransfer Δqs O SO f fH) ∧
    (∀ {n : ℕ}, n % 4 = 2 →
      (IsSmoothOrbitalTransfer (normalizedTransferFactor (kottwitzSignDefinite n) u Δqs)
          O SO f (-((u : R) • fH)) ↔
        IsSmoothOrbitalTransfer Δqs O SO f fH)) ∧
    (∀ n₁ n₂ : ℕ,
      IsSmoothOrbitalTransfer (normalizedTransferFactor (endoscopicDefiniteSignRatio n₁ n₂) u Δqs)
          O SO f (((endoscopicDefiniteSignRatio n₁ n₂ : ℤ) : R) • ((u : R) • fH)) ↔
        IsSmoothOrbitalTransfer Δqs O SO f fH) := by
  refine ⟨fun n ↦
      isSmoothOrbitalTransfer_normalizedTransferFactor_iff (kottwitzSignDefinite n) u Δqs O SO f fH,
    ?_, ?_, ?_, fun n₁ n₂ ↦
      isSmoothOrbitalTransfer_normalizedTransferFactor_iff (endoscopicDefiniteSignRatio n₁ n₂) u
        Δqs O SO f fH⟩
  · intro n hodd
    have h1 : kottwitzSignDefinite n = 1 := kottwitzSignDefinite_of_odd hodd
    refine ⟨h1, ?_⟩
    simpa [h1] using
      isSmoothOrbitalTransfer_normalizedTransferFactor_iff (kottwitzSignDefinite n) u Δqs O SO f fH
  · intro m
    have hcast : ((kottwitzSignDefinite (2 * m) : ℤ) : R) = (-1 : R) ^ m := by
      rw [kottwitzSignDefinite_two_mul]; simp
    simpa [hcast] using
      isSmoothOrbitalTransfer_normalizedTransferFactor_iff (kottwitzSignDefinite (2 * m)) u Δqs
        O SO f fH
  · intro n hmod
    have hneg : ((kottwitzSignDefinite n : ℤ) : R) = -1 := by
      rw [(kottwitzSignDefinite_eq_neg_one_iff n).mpr hmod]; simp
    simpa [hneg] using
      isSmoothOrbitalTransfer_normalizedTransferFactor_iff (kottwitzSignDefinite n) u Δqs O SO f fH

end TransferFactorNormalization

/-! ## Section 2: Adjoint Spectral Transfer, Parabolic Compatibility, and Twisted Symmetry -/

section SpectralTransferNormalization

variable {R : Type*} [CommRing R]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]

/-- **Adjoint Spectral Character Transfer under Transfer-Factor Normalization**:
given a linear transfer section `τ` for `(Δ, O, SO)` and normalization `(e, u)`, the rescaled
section `τ_norm = ((e : ℤ) : R) • ((u : R) • τ)` is a smooth orbital transfer section for
`normalizedTransferFactor e u Δ` whose adjoint spectral character transfer scales by
`((e : ℤ) : R) * (u : R)`, sends stable distributions to orbitally invariant distributions, is
independent of the chosen normalized transfer section, and preserves central characters and
self-duality. -/
theorem spectralCharacterTransfer_normalizedTransferFactor (e : ℤˣ) (u : Rˣ)
    {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)}
    (τ : TG →ₗ[R] TH) (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f)) :
    let τ_norm : TG →ₗ[R] TH := ((e : ℤ) : R) • ((u : R) • τ)
    (∀ f : TG, IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f (τ_norm f)) ∧
    (∀ (ΘH : TH →ₗ[R] R) (f : TG),
      spectralCharacterTransfer τ_norm ΘH f =
        ((e : ℤ) : R) * (u : R) * spectralCharacterTransfer τ ΘH f) ∧
    (∀ {ΘH : TH →ₗ[R] R}, IsStableDistribution SO ΘH →
      IsOrbitalInvariantDistribution O (spectralCharacterTransfer τ_norm ΘH) ∧
      (∀ (τ' : TG →ₗ[R] TH),
        (∀ f : TG, IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f (τ' f)) →
        spectralCharacterTransfer τ' ΘH = spectralCharacterTransfer τ_norm ΘH) ∧
      (∀ {f : TG} {fH : TH}, IsSmoothOrbitalTransfer Δ O SO f fH →
        spectralCharacterTransfer τ_norm ΘH f = ((e : ℤ) : R) * (u : R) * ΘH fH)) ∧
    (∀ {Z : Type*} (ρG : Z → (TG →ₗ[R] TG)) (ρH : Z → (TH →ₗ[R] TH)),
      (∀ z f, IsSmoothOrbitalTransfer Δ O SO (ρG z f) (ρH z (τ f))) →
      ∀ {ΘH : TH →ₗ[R] R}, IsStableDistribution SO ΘH → ∀ (ω : Z → R),
      (∀ z fH, ΘH (ρH z fH) = ω z * ΘH fH) →
      ∀ z f, spectralCharacterTransfer τ_norm ΘH (ρG z f) =
        ω z * spectralCharacterTransfer τ_norm ΘH f) ∧
    (∀ (ιG : TG →ₗ[R] TG) (ιH : TH →ₗ[R] TH),
      (∀ f, IsSmoothOrbitalTransfer Δ O SO (ιG f) (ιH (τ f))) →
      ∀ {ΘH : TH →ₗ[R] R}, IsStableDistribution SO ΘH →
      (∀ fH, ΘH (ιH fH) = ΘH fH) →
      ∀ f, spectralCharacterTransfer τ_norm ΘH (ιG f) =
        spectralCharacterTransfer τ_norm ΘH f) := by
  intro τ_norm
  have hτ_norm : ∀ f : TG,
      IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f (τ_norm f) := fun f ↦ by
    change IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f
      (((e : ℤ) : R) • ((u : R) • τ f))
    exact (isSmoothOrbitalTransfer_normalizedTransferFactor_iff e u Δ O SO f (τ f)).mpr (hτ f)
  have hscale : ∀ (ΘH : TH →ₗ[R] R) (f : TG),
      spectralCharacterTransfer τ_norm ΘH f =
        ((e : ℤ) : R) * (u : R) * spectralCharacterTransfer τ ΘH f := fun ΘH f ↦ by
    rw [spectralCharacterTransfer_apply, spectralCharacterTransfer_apply]
    change ΘH (((e : ℤ) : R) • ((u : R) • τ f)) = _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine ⟨hτ_norm, hscale, fun {ΘH} hΘ ↦ ⟨?_, fun τ' hτ' ↦ ?_, fun {f fH} hT ↦ ?_⟩,
    fun {Z} ρG ρH hequiv {ΘH} hΘ ω hω z f ↦ ?_,
    fun ιG ιH hcompat {ΘH} hΘ hsd f ↦ ?_⟩
  · exact isOrbitalInvariantDistribution_spectralCharacterTransfer hτ_norm hΘ
  · exact spectralCharacterTransfer_indep_of_section hτ' hτ_norm hΘ
  · rw [hscale ΘH f, spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ hΘ hT]
  · rw [hscale ΘH (ρG z f), hscale ΘH f,
      spectralCharacterTransfer_centralChar hτ ρG ρH hequiv hΘ ω hω z f]
    ring
  · rw [hscale ΘH (ιG f), hscale ΘH f,
      spectralCharacterTransfer_selfDual hτ ιG ιH hcompat hΘ hsd f]

/-- **Parabolic Constant-Term Descent and Parabolic Induction under Normalized Transfer Factors**:
under Levi restriction `hΔ : ∀ γMH, Δ (ιH γMH) = (ΔM γMH).mapDomain ιG` and orbital descent,
transfer-factor normalization `(e, u)` commutes simultaneously with parabolic constant-term descent
on matching test functions and with parabolic induction of stable Levi characters. -/
theorem normalizedTransferFactor_parabolic_descent_and_induction
    {ΓM ΓMH TM TMH : Type*}
    [AddCommGroup TM] [Module R TM] [AddCommGroup TMH] [Module R TMH]
    (e : ℤˣ) (u : Rˣ)
    {Δ : ΓH → ΓG →₀ R} {ΔM : ΓMH → ΓM →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)}
    {OM : ΓM → (TM →ₗ[R] R)} {SOMH : ΓMH → (TMH →ₗ[R] R)}
    (constTermG : TG →ₗ[R] TM) (constTermH : TH →ₗ[R] TMH)
    (ιG : ΓM → ΓG) (ιH : ΓMH → ΓH)
    (hOG : ∀ γM f, OM γM (constTermG f) = O (ιG γM) f)
    (hOH : ∀ γMH fH, SOMH γMH (constTermH fH) = SO (ιH γMH) fH)
    (hΔ : ∀ γMH, Δ (ιH γMH) = (ΔM γMH).mapDomain ιG) :
    (∀ {f : TG} {fH : TH},
      IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f
        (((e : ℤ) : R) • ((u : R) • fH)) →
      IsSmoothOrbitalTransfer (normalizedTransferFactor e u ΔM) OM SOMH (constTermG f)
        (constTermH (((e : ℤ) : R) • ((u : R) • fH)))) ∧
    (∀ (τ : TG →ₗ[R] TH) (τM : TM →ₗ[R] TMH),
      (∀ f, IsSmoothOrbitalTransfer Δ O SO f (τ f)) →
      (∀ fM, IsSmoothOrbitalTransfer ΔM OM SOMH fM (τM fM)) →
      ∀ {ΘMH : TMH →ₗ[R] R}, IsStableDistribution SOMH ΘMH →
      spectralCharacterTransfer (((e : ℤ) : R) • ((u : R) • τ)) (ΘMH.comp constTermH) =
        (spectralCharacterTransfer (((e : ℤ) : R) • ((u : R) • τM)) ΘMH).comp constTermG) := by
  refine ⟨fun {f fH} hT ↦ ?_, fun τ τM hτ hτM {ΘMH} hΘ ↦ ?_⟩
  · have hbase : IsSmoothOrbitalTransfer Δ O SO f fH :=
      (isSmoothOrbitalTransfer_normalizedTransferFactor_iff e u Δ O SO f fH).mp hT
    have hdesc : IsSmoothOrbitalTransfer ΔM OM SOMH (constTermG f) (constTermH fH) :=
      isSmoothOrbitalTransfer_parabolicDescent constTermG constTermH ιG ιH hOG hOH hΔ hbase
    rw [map_smul, map_smul]
    exact (isSmoothOrbitalTransfer_normalizedTransferFactor_iff e u ΔM OM SOMH
      (constTermG f) (constTermH fH)).mpr hdesc
  · ext f
    have h1 := spectralCharacterTransfer_parabolicInduction constTermG constTermH ιG ιH
      hOG hOH hΔ hτ hτM hΘ
    have h1f := LinearMap.congr_fun h1 f
    simp only [LinearMap.comp_apply] at h1f ⊢
    rw [spectralCharacterTransfer_apply, spectralCharacterTransfer_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [← spectralCharacterTransfer_apply τ (ΘMH.comp constTermH) f,
      ← spectralCharacterTransfer_apply τM ΘMH (constTermG f), h1f]

/-- **Twisted Base-Change `θ`-Symmetry, Anti-Invariant Vanishing, and Norm-Fiber Locality under
Normalized Transfer Factors**: over any commutative ring `R` with `[Invertible (2 : R)]` and
finite `ΓG`, for `Δ_norm = normalizedTransferFactor e u ΔBC`:
1. `θ`-invariance of `TO` yields invariance of `IsTwistedBaseChangeTransfer Δ_norm TO SO` under
   both `θ` and `thetaSymm θ` (which is itself `θ`-invariant when `θ² = id`), and forces every
   transfer of a `θ`-anti-invariant test function into `stableOrbitalKernel SO`;
2. any compatible linear endomorphism pair `(ι, ιG)` satisfies swap-contragredient equivariance
   `(ι (θ fTilde), ιG fG)`;
3. norm-fiber support on `ΔBC γ` transfers identically to `Δ_norm γ` and ensures that
   `transferredOrbitalIntegral Δ_norm TO γ fTilde` depends only on `TO δ fTilde` over the fiber
   `N δ = γ`. -/
theorem twistedBaseChange_transferFactor_theta_symmetry_and_normFiber
    {Γt TGt : Type*} [AddCommGroup TGt] [Module R TGt] [Invertible (2 : R)] [Finite ΓG]
    (e : ℤˣ) (u : Rˣ) (θ : TGt →ₗ[R] TGt) (ΔBC : ΓG → Γt →₀ R)
    (TO : Γt → (TGt →ₗ[R] R)) (SO : ΓG → (TG →ₗ[R] R))
    (hθ : IsThetaInvariantOrbital θ TO) :
    let Δ_norm := normalizedTransferFactor e u ΔBC
    (∀ fTilde fG,
      IsTwistedBaseChangeTransfer Δ_norm TO SO (θ fTilde) fG ↔
        IsTwistedBaseChangeTransfer Δ_norm TO SO fTilde fG) ∧
    (∀ fTilde fG,
      IsTwistedBaseChangeTransfer Δ_norm TO SO (thetaSymm θ fTilde) fG ↔
        IsTwistedBaseChangeTransfer Δ_norm TO SO fTilde fG) ∧
    ((∀ f : TGt, θ (θ f) = f) → ∀ fTilde : TGt, θ (thetaSymm θ fTilde) = thetaSymm θ fTilde) ∧
    (∀ {fTilde : TGt} {fG : TG}, θ fTilde = -fTilde →
      IsTwistedBaseChangeTransfer Δ_norm TO SO fTilde fG →
      fG ∈ stableOrbitalKernel SO) ∧
    (∀ (ι : TGt →ₗ[R] TGt) (ιG : TG →ₗ[R] TG),
      (∀ fTilde fG, IsTwistedBaseChangeTransfer Δ_norm TO SO fTilde fG →
        IsTwistedBaseChangeTransfer Δ_norm TO SO (ι fTilde) (ιG fG)) →
      ∀ {fTilde : TGt} {fG : TG}, IsTwistedBaseChangeTransfer Δ_norm TO SO fTilde fG →
      IsTwistedBaseChangeTransfer Δ_norm TO SO (ι (θ fTilde)) (ιG fG)) ∧
    (∀ (N : Γt → ΓG) (γ : ΓG), (∀ δ ∈ (ΔBC γ).support, N δ = γ) →
      (∀ δ ∈ (Δ_norm γ).support, N δ = γ) ∧
      ∀ (TO₂ : Γt → (TGt →ₗ[R] R)) (fTilde : TGt),
        (∀ δ : Γt, N δ = γ → TO δ fTilde = TO₂ δ fTilde) →
        transferredOrbitalIntegral Δ_norm TO γ fTilde =
          transferredOrbitalIntegral Δ_norm TO₂ γ fTilde) := by
  intro Δ_norm
  refine ⟨fun fTilde fG ↦ isTwistedBaseChangeTransfer_theta_iff hθ fTilde fG,
    fun fTilde fG ↦ isTwistedBaseChangeTransfer_thetaSymm_iff hθ fTilde fG,
    fun hinv fTilde ↦ theta_thetaSymm hinv fTilde,
    fun hanti hT ↦ thetaAntiInvariant_transfer_mem_stableOrbitalKernel hθ hanti hT,
    ?_, fun N γ hsupp ↦ ?_⟩
  · intro ι ιG hcompat fTilde fG hT
    exact isTwistedBaseChangeTransfer_swapContragredient hθ hcompat hT
  · have hsupp_norm : ∀ δ ∈ (Δ_norm γ).support, N δ = γ := fun δ hδ ↦ by
      rw [support_normalizedTransferFactor] at hδ
      exact hsupp δ hδ
    exact ⟨hsupp_norm, fun TO₂ fTilde hagree ↦
      transferredOrbitalIntegral_congr_normFiber N hsupp_norm fTilde hagree⟩

end SpectralTransferNormalization

/-! ## Section 3: Global Transfer Factor Normalization and Artin–Kottwitz Product Formula -/

section GlobalTransferFactorNorm

variable {R : Type*} [CommRing R]
variable {Place : Type*} [DecidableEq Place]
variable {ΓG ΓH TG TH : Place → Type*}
variable [∀ v, AddCommGroup (TG v)] [∀ v, Module R (TG v)]
variable [∀ v, AddCommGroup (TH v)] [∀ v, Module R (TH v)]

/-- Global scaling of `globalTransferredOrbitalSum` under local unit cocycle rescalings
`u : Place → Rˣ` across a finite place set `S`. -/
theorem globalTransferredOrbitalSum_unitRescale [∀ v, Finite (ΓH v)]
    (S : Finset Place) (u : Place → Rˣ)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) :
    globalTransferredOrbitalSum S (fun v ↦ unitRescaleTransferFactor (u v) (Δ v)) O γH f =
      (∏ v ∈ S, (u v : R)) * globalTransferredOrbitalSum S Δ O γH f := by
  rw [globalTransferredOrbitalSum_eq_prod, globalTransferredOrbitalSum_eq_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦
    transferredOrbitalIntegral_unitRescale (u v) (Δ v) (O v) (γH v) (f v)

/-- Global scaling of `globalTransferredOrbitalSum` under combined local Kottwitz-sign and
unit-cocycle normalizations `(e v, u v)` across a finite place set `S`. -/
theorem globalTransferredOrbitalSum_normalizedTransferFactor [∀ v, Finite (ΓH v)]
    (S : Finset Place) (e : Place → ℤˣ) (u : Place → Rˣ)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) :
    globalTransferredOrbitalSum S
        (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O γH f =
      (((∏ v ∈ S, e v : ℤˣ) : ℤ) : R) * (∏ v ∈ S, (u v : R)) *
        globalTransferredOrbitalSum S Δ O γH f := by
  rw [show (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) =
      fun v ↦ unitRescaleTransferFactor (u v) (kottwitzRescaleTransferFactor (e v) (Δ v)) from rfl,
    globalTransferredOrbitalSum_unitRescale, globalTransferredOrbitalSum_kottwitzRescale,
    kottwitzRescale_eq_intCast_mul_local]
  ring

/-- **Global Kottwitz–Shelstad Transfer Factor Product Cancellation and Unramified Extension**:
whenever local Kottwitz signs satisfy the Artin–Kottwitz product formula `∏ v ∈ S, e v = 1` AND
local splitting-data / cocycle units satisfy the global product formula `∏ v ∈ S, u v = 1`:
1. local smooth orbital matching at every `v ∈ S` yields exact global matching for the normalized
   transfer factors `normalizedTransferFactor (e v) (u v) (Δ v)` with net global factor `1`;
2. extending `S` to any larger finite set `S' ⊇ S` by unramified places `v ∈ S' \ S` where
   `SO v = 1`, `transferredOrbitalIntegral (Δ v) = 1`, `e v = 1`, and `u v = 1` preserves exact
   global matching for the normalized transfer factors. -/
theorem global_transferFactor_product_cancellation [∀ v, Finite (ΓH v)]
    (S : Finset Place) (e : Place → ℤˣ) (u : Place → Rˣ)
    (he : ∏ v ∈ S, e v = 1) (hu : ∏ v ∈ S, u v = 1)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (SO : (v : Place) → ΓH v → (TH v →ₗ[R] R))
    (f : (v : Place) → TG v) (fH : (v : Place) → TH v)
    (hloc : ∀ v ∈ S, IsSmoothOrbitalTransfer (Δ v) (O v) (SO v) (f v) (fH v))
    (γH : (v : Place) → ΓH v) :
    globalStableOrbitalProd S SO γH fH =
      globalTransferredOrbitalSum S
        (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O γH f ∧
    ∀ {S' : Finset Place}, S ⊆ S' →
      (∀ v ∈ S', v ∉ S → SO v (γH v) (fH v) = 1) →
      (∀ v ∈ S', v ∉ S → transferredOrbitalIntegral (Δ v) (O v) (γH v) (f v) = 1) →
      (∀ v ∈ S', v ∉ S → e v = 1) →
      (∀ v ∈ S', v ∉ S → u v = 1) →
      globalStableOrbitalProd S' SO γH fH =
        globalTransferredOrbitalSum S'
          (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O γH f := by
  have huR : ∏ v ∈ S, (u v : R) = 1 := by
    rw [← Units.coe_prod, hu, Units.val_one]
  have hmatch : globalStableOrbitalProd S SO γH fH =
      globalTransferredOrbitalSum S
        (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O γH f := by
    rw [globalTransferredOrbitalSum_normalizedTransferFactor, he, huR, Units.val_one, Int.cast_one,
      one_mul, one_mul]
    exact global_smoothOrbitalTransfer_of_local S Δ O SO f fH hloc γH
  refine ⟨hmatch, fun {S'} hsub hSO hTr he' hu' ↦ ?_⟩
  refine global_smoothOrbitalTransfer_extend_unramified hsub
    (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O SO γH f fH hmatch hSO ?_
  intro v hvS' hvS
  rw [transferredOrbitalIntegral_normalizedTransferFactor, he' v hvS' hvS, hu' v hvS' hvS,
    hTr v hvS' hvS]
  simp

/-- **Global Unitary and Elliptic Endoscopic Transfer-Factor Product Normalization**:
for `GlobalUnitaryInvariants V W` over archimedean places `V` and finite places `W` with global
unit cocycles `(uInf, uFin)` satisfying `(∏ v : V, uInf v) * (∏ w ∈ T, uFin w) = 1`:
1. for a single global unitary group `G` satisfying `globalKottwitzSignProd G = 1` with
   `G.nonQuasiSplit ⊆ T`, local quasi-split orbital matching implies exact global matching for the
   simultaneously Kottwitz-sign- and cocycle-normalized transfer factors across `V` and `T`;
2. for an elliptic endoscopic triple `(G, H₁, H₂)` all satisfying `globalKottwitzSignProd = 1` with
   `nonQuasiSplit ⊆ T`, local quasi-split orbital matching implies exact global matching for the
   simultaneously endoscopic-sign-ratio- and cocycle-normalized transfer factors across `V` and `T`.
-/
theorem global_unitary_endoscopic_kottwitz_product_normalization
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {ΓGInf ΓHInf TGInf THInf : V → Type*}
    [∀ v, Finite (ΓHInf v)]
    [∀ v, AddCommGroup (TGInf v)] [∀ v, Module R (TGInf v)]
    [∀ v, AddCommGroup (THInf v)] [∀ v, Module R (THInf v)]
    {ΓGFin ΓHFin TGFin THFin : W → Type*}
    [∀ w, Finite (ΓHFin w)]
    [∀ w, AddCommGroup (TGFin w)] [∀ w, Module R (TGFin w)]
    [∀ w, AddCommGroup (THFin w)] [∀ w, Module R (THFin w)]
    {T : Finset W}
    (uInf : V → Rˣ) (uFin : W → Rˣ)
    (hu : (∏ v : V, uInf v) * (∏ w ∈ T, uFin w) = 1)
    (ΔInf : (v : V) → ΓHInf v → ΓGInf v →₀ R)
    (OInf : (v : V) → ΓGInf v → (TGInf v →ₗ[R] R))
    (SOInf : (v : V) → ΓHInf v → (THInf v →ₗ[R] R))
    (fInf : (v : V) → TGInf v) (fHInf : (v : V) → THInf v)
    (hlocInf : ∀ v : V, IsSmoothOrbitalTransfer (ΔInf v) (OInf v) (SOInf v) (fInf v) (fHInf v))
    (ΔFin : (w : W) → ΓHFin w → ΓGFin w →₀ R)
    (OFin : (w : W) → ΓGFin w → (TGFin w →ₗ[R] R))
    (SOFin : (w : W) → ΓHFin w → (THFin w →ₗ[R] R))
    (fFin : (w : W) → TGFin w) (fHFin : (w : W) → THFin w)
    (hlocFin : ∀ w ∈ T, IsSmoothOrbitalTransfer (ΔFin w) (OFin w) (SOFin w) (fFin w) (fHFin w))
    (γHInf : (v : V) → ΓHInf v) (γHFin : (w : W) → ΓHFin w) :
    (∀ (G : GlobalUnitaryInvariants V W),
      G.nonQuasiSplit ⊆ T → globalKottwitzSignProd G = 1 →
      globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
          globalStableOrbitalProd T SOFin γHFin fHFin =
        globalTransferredOrbitalSum Finset.univ
            (fun v ↦ normalizedTransferFactor
              (kottwitzSignArch (G.archPos v) (G.archNeg v)) (uInf v) (ΔInf v))
            OInf γHInf fInf *
          globalTransferredOrbitalSum T
            (fun w ↦ normalizedTransferFactor (finiteKottwitzSignAt G w) (uFin w) (ΔFin w))
            OFin γHFin fFin) ∧
    (∀ (G H₁ H₂ : GlobalUnitaryInvariants V W),
      G.nonQuasiSplit ⊆ T → H₁.nonQuasiSplit ⊆ T → H₂.nonQuasiSplit ⊆ T →
      globalKottwitzSignProd G = 1 → globalKottwitzSignProd H₁ = 1 →
      globalKottwitzSignProd H₂ = 1 →
      globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
          globalStableOrbitalProd T SOFin γHFin fHFin =
        globalTransferredOrbitalSum Finset.univ
            (fun v ↦ normalizedTransferFactor
              (kottwitzSignArch (G.archPos v) (G.archNeg v) /
                (kottwitzSignArch (H₁.archPos v) (H₁.archNeg v) *
                  kottwitzSignArch (H₂.archPos v) (H₂.archNeg v)))
              (uInf v) (ΔInf v))
            OInf γHInf fInf *
          globalTransferredOrbitalSum T
            (fun w ↦ normalizedTransferFactor
              (finiteKottwitzSignAt G w /
                (finiteKottwitzSignAt H₁ w * finiteKottwitzSignAt H₂ w))
              (uFin w) (ΔFin w))
            OFin γHFin fFin) := by
  have huR : (∏ v : V, (uInf v : R)) * (∏ w ∈ T, (uFin w : R)) = 1 := by
    rw [← Units.coe_prod, ← Units.coe_prod, ← Units.val_mul, hu, Units.val_one]
  refine ⟨fun G hsub hprod ↦ ?_, fun G H₁ H₂ hG hH₁ hH₂ hpG hp₁ hp₂ ↦ ?_⟩
  · have hbase := global_unitary_smoothOrbitalTransfer_of_kottwitzProduct_one G hsub hprod
      ΔInf OInf SOInf fInf fHInf hlocInf ΔFin OFin SOFin fFin fHFin hlocFin γHInf γHFin
    change _ = globalTransferredOrbitalSum Finset.univ
        (fun v ↦ unitRescaleTransferFactor (uInf v)
          (kottwitzRescaleTransferFactor (kottwitzSignArch (G.archPos v) (G.archNeg v)) (ΔInf v)))
        OInf γHInf fInf *
      globalTransferredOrbitalSum T
        (fun w ↦ unitRescaleTransferFactor (uFin w)
          (kottwitzRescaleTransferFactor (finiteKottwitzSignAt G w) (ΔFin w)))
        OFin γHFin fFin
    rw [globalTransferredOrbitalSum_unitRescale, globalTransferredOrbitalSum_unitRescale]
    calc globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
          globalStableOrbitalProd T SOFin γHFin fHFin
        = 1 * (globalTransferredOrbitalSum Finset.univ
            (fun v ↦ kottwitzRescaleTransferFactor
              (kottwitzSignArch (G.archPos v) (G.archNeg v)) (ΔInf v)) OInf γHInf fInf *
          globalTransferredOrbitalSum T
            (fun w ↦ kottwitzRescaleTransferFactor (finiteKottwitzSignAt G w) (ΔFin w))
            OFin γHFin fFin) := by rw [one_mul, hbase]
      _ = ((∏ v : V, (uInf v : R)) * (∏ w ∈ T, (uFin w : R))) * _ := by rw [huR]
      _ = _ := by ring
  · let eInf : V → ℤˣ := fun v ↦ kottwitzSignArch (G.archPos v) (G.archNeg v) /
      (kottwitzSignArch (H₁.archPos v) (H₁.archNeg v) *
        kottwitzSignArch (H₂.archPos v) (H₂.archNeg v))
    let eFin : W → ℤˣ := fun w ↦ finiteKottwitzSignAt G w /
      (finiteKottwitzSignAt H₁ w * finiteKottwitzSignAt H₂ w)
    have hratio := global_endoscopic_unitary_transfer_signRatio_one (R := R) G H₁ H₂ hG hH₁ hH₂
      hpG hp₁ hp₂
      (fun v ↦ transferredOrbitalIntegral (ΔInf v) (OInf v) (γHInf v) (fInf v))
      (fun w ↦ transferredOrbitalIntegral (ΔFin w) (OFin w) (γHFin w) (fFin w))
    have hinf_eq : globalTransferredOrbitalSum Finset.univ
        (fun v ↦ kottwitzRescaleTransferFactor (eInf v) (ΔInf v)) OInf γHInf fInf =
        ∏ v : V, kottwitzRescale (eInf v)
          (transferredOrbitalIntegral (ΔInf v) (OInf v) (γHInf v) (fInf v)) := by
      rw [globalTransferredOrbitalSum_eq_prod]
      exact Finset.prod_congr rfl fun v _ ↦
        transferredOrbitalIntegral_kottwitzRescale (eInf v) (ΔInf v) (OInf v) (γHInf v) (fInf v)
    have hfin_eq : globalTransferredOrbitalSum T
        (fun w ↦ kottwitzRescaleTransferFactor (eFin w) (ΔFin w)) OFin γHFin fFin =
        ∏ w ∈ T, kottwitzRescale (eFin w)
          (transferredOrbitalIntegral (ΔFin w) (OFin w) (γHFin w) (fFin w)) := by
      rw [globalTransferredOrbitalSum_eq_prod]
      exact Finset.prod_congr rfl fun w _ ↦
        transferredOrbitalIntegral_kottwitzRescale (eFin w) (ΔFin w) (OFin w) (γHFin w) (fFin w)
    have hbase : globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
        globalStableOrbitalProd T SOFin γHFin fHFin =
        globalTransferredOrbitalSum Finset.univ
          (fun v ↦ kottwitzRescaleTransferFactor (eInf v) (ΔInf v)) OInf γHInf fInf *
        globalTransferredOrbitalSum T
          (fun w ↦ kottwitzRescaleTransferFactor (eFin w) (ΔFin w)) OFin γHFin fFin := by
      rw [hinf_eq, hfin_eq, hratio, ← globalTransferredOrbitalSum_eq_prod,
        ← globalTransferredOrbitalSum_eq_prod,
        ← global_smoothOrbitalTransfer_of_local Finset.univ ΔInf OInf SOInf fInf fHInf
          (fun v _ ↦ hlocInf v) γHInf,
        ← global_smoothOrbitalTransfer_of_local T ΔFin OFin SOFin fFin fHFin hlocFin γHFin]
    change _ = globalTransferredOrbitalSum Finset.univ
        (fun v ↦ unitRescaleTransferFactor (uInf v)
          (kottwitzRescaleTransferFactor (eInf v) (ΔInf v))) OInf γHInf fInf *
      globalTransferredOrbitalSum T
        (fun w ↦ unitRescaleTransferFactor (uFin w)
          (kottwitzRescaleTransferFactor (eFin w) (ΔFin w))) OFin γHFin fFin
    rw [globalTransferredOrbitalSum_unitRescale, globalTransferredOrbitalSum_unitRescale]
    calc globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
          globalStableOrbitalProd T SOFin γHFin fHFin
        = 1 * (globalTransferredOrbitalSum Finset.univ
            (fun v ↦ kottwitzRescaleTransferFactor (eInf v) (ΔInf v)) OInf γHInf fInf *
          globalTransferredOrbitalSum T
            (fun w ↦ kottwitzRescaleTransferFactor (eFin w) (ΔFin w)) OFin γHFin fFin) := by
          rw [one_mul, hbase]
      _ = ((∏ v : V, (uInf v : R)) * (∏ w ∈ T, (uFin w : R))) * _ := by rw [huR]
      _ = _ := by ring

end GlobalTransferFactorNorm

/-! ## Section 4: Explicit Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity

/-- **Rank-2 Definite `U(2)` Combined Kottwitz-Sign and Cocycle-Shift Witness over `ℂ`**:
verifies on `u2TransferFactorQS` that applying `kottwitzSignDefinite 2 = -1` together with unit
cocycle `u = 2 : ℂˣ` rescales the transferred orbital integral of `f = ![1, 0]` from `1` to `-2`
and matches `(f, -2)`. -/
private example :
    let u : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
    let O : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) := fun i ↦ LinearMap.proj i
    let SO : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ ↦ LinearMap.id
    let f : Fin 2 → ℂ := ![1, 0]
    transferredOrbitalIntegral
        (normalizedTransferFactor (kottwitzSignDefinite 2) u u2TransferFactorQS) O () f = -2 ∧
      IsSmoothOrbitalTransfer
        (normalizedTransferFactor (kottwitzSignDefinite 2) u u2TransferFactorQS) O SO f (-2) := by
  intro u O SO f
  have hqs_tr : transferredOrbitalIntegral u2TransferFactorQS O () f = 1 := by
    rw [(u2_transferredOrbitalIntegral_qs_and_def O f).1]
    simp [O, f]
  have hqs : IsSmoothOrbitalTransfer u2TransferFactorQS O SO f (1 : ℂ) :=
    sharpness_kottwitzSign_u2_necessary.1
  have hnorm_tr : transferredOrbitalIntegral
      (normalizedTransferFactor (kottwitzSignDefinite 2) u u2TransferFactorQS) O () f = -2 := by
    rw [transferredOrbitalIntegral_normalizedTransferFactor, kottwitzSignDefinite_two, hqs_tr]
    simp [u]
  refine ⟨hnorm_tr, ?_⟩
  have hmatch := (definiteUnitary_endoscopic_transferFactor_parity_laws u u2TransferFactorQS O SO
    f (1 : ℂ)).2.2.2.1 (n := 2) (by norm_num)
  have hsmul : -((u : ℂ) • (1 : ℂ)) = -2 := by simp [u]
  rw [← hsmul]
  exact hmatch.mpr hqs

/-- **Two-Place Global Product Cancellation Witness over `ℚ`**:
on `S = Finset.univ : Finset (Fin 2)` with nontrivial local Kottwitz signs `e = ![-1, -1]`
(`∏ e = 1`) and nontrivial local cocycle shifts `u = ![2, 2⁻¹]` (`∏ u = 1`), verifies exact global
matching with net global normalization factor `1`. -/
private example :
    let u₀ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let e : Fin 2 → ℤˣ := ![-1, -1]
    let u : Fin 2 → ℚˣ := ![u₀, u₀⁻¹]
    let Δ : Fin 2 → Unit → Unit →₀ ℚ := fun _ _ ↦ Finsupp.single () 1
    let O : (v : Fin 2) → Unit → (ℚ →ₗ[ℚ] ℚ) := fun _ _ ↦ LinearMap.id
    let SO : (v : Fin 2) → Unit → (ℚ →ₗ[ℚ] ℚ) := fun _ _ ↦ LinearMap.id
    let f : Fin 2 → ℚ := ![3, 5]
    (∏ v : Fin 2, e v = 1) ∧
    (∏ v : Fin 2, u v = 1) ∧
    globalStableOrbitalProd Finset.univ SO (fun _ ↦ ()) f =
      globalTransferredOrbitalSum Finset.univ
        (fun v ↦ normalizedTransferFactor (e v) (u v) (Δ v)) O (fun _ ↦ ()) f := by
  intro u₀ e u Δ O SO f
  have he : ∏ v : Fin 2, e v = 1 := by
    rw [Fin.prod_univ_two]; simp [e]
  have hu : ∏ v : Fin 2, u v = 1 := by
    rw [Fin.prod_univ_two]; simp [u]
  have hloc : ∀ v ∈ (Finset.univ : Finset (Fin 2)),
      IsSmoothOrbitalTransfer (Δ v) (O v) (SO v) (f v) (f v) := fun v _ ↦ by
    have hdual : ∀ a b : Unit, SO v b ((fun _ : Unit ↦ (1 : ℚ)) a) = if b = a then 1 else 0 := by
      intro a b; cases a; cases b; simp [SO]
    have h := exists_smoothOrbitalTransfer_of_dualFamily (Δ v) (O v) (SO v) (fun _ ↦ (1 : ℚ))
      hdual (f v) {()} (fun a ha ↦ by cases a; simp at ha)
    simpa [transferredOrbitalIntegral_apply, Δ, O] using h
  exact ⟨he, hu,
    (global_transferFactor_product_cancellation Finset.univ e u he hu Δ O SO f f hloc
      (fun _ ↦ ())).1⟩

end NonVacuity

end PaperLib.TraceFormula.TransferFactor

end
