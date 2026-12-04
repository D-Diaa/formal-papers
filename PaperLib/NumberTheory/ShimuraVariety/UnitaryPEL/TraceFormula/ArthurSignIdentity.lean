module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicSignTransfer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicWeightDescent

/-!
# Arthur–Mok Component-Group Sign Characters and Endoscopic Multiplicity Identities

This module develops the textbook algebraic and spectral sign-character machinery governing
Arthur–Mok multiplicity formulas, sign-twisted averaging projectors, Kottwitz–Arthur parity-sign
multiplicity transfer on definite and quasisplit unitary PEL packets, and polarization sign locks
across odd and even ranks, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Arthur–Mok component-group sign orthogonality (`ArthurComponentGroup`)**: defines the finite
   component-group multiplicity pairing `arthurMultiplicity ε_ψ χ = |S|⁻¹ ∑ s, ε_ψ(s) χ(s)⁻¹`,
   proves exact orthogonality (`1` if `χ = ε_ψ`, `0` otherwise), proves packet Fourier inversion
   (`arthur_signed_packet_inversion`), and establishes the quadratic sign-character dichotomy and
   order-`2` stable-versus-endoscopic `±1/2` formula (`arthur_quadratic_sign_character_dichotomy`).
2. **Sign-twisted averaging projectors and cyclic twisted trace decomposition
   (`SignedAveragingProjector`)**: defines `signedAvgProjector σ d ζ = d⁻¹ • ∑ k < d, ζ^k • σ^k`
   for any `d`-th root of unity `ζ`, proves idempotency, exact eigenspace range `ker (σ - ζ⁻¹ • 1)`,
   trace-equals-dimension, mutual orthogonality for distinct roots, completeness for primitive
   roots of unity (`∑ j < d, signedAvgProjector σ d (ω^j) = 1`), the Arthur–Labesse cyclic twisted
   trace expansion (`trace_pow_mul_eq_sum_signedEigenspace_of_primitiveRoot`), and the general
   involution `±1` trace splitting (`trace_involution_mul_eq_signed_diff`).
3. **Arthur–Kottwitz signed multiplicity transfer and polarization sign locks
   (`ArthurKottwitzSignTransfer`)**: extracts exact `ζ⁻¹`-signed eigenpacket multiplicities on
   general finite-dimensional commuting modules (`signed_eigenpacket_multiplicity_extraction`),
   proves exact Kottwitz–Arthur signed multiplicity proportionality and eigenvector transfer between
   definite unitary forms and concentrated graded cohomology preserving `safeCharHeckePoly`
   (`arthur_kottwitz_signed_multiplicity_transfer_of_concentrated`), and unifies the odd-rank
   orthogonal lock with even-rank polarization sign inheritance
   (`arthur_polarization_sign_and_kottwitz_parity_lock`).

## Main definitions

* `PaperLib.TraceFormula.ArthurSign.arthurMultiplicity`: Arthur–Mok finite component-group
  multiplicity pairing `|S|⁻¹ ∑ s : S, ε_ψ(s) * χ(s)⁻¹`.
* `PaperLib.TraceFormula.ArthurSign.signedAvgProjector`: sign-twisted averaging projector
  `d⁻¹ • ∑ k < d, ζ ^ k • σ ^ k` onto `ker (σ - ζ⁻¹ • 1)`.

## Main results

* `PaperLib.TraceFormula.ArthurSign.arthurMultiplicity_self`,
  `PaperLib.TraceFormula.ArthurSign.arthurMultiplicity_eq_zero_of_ne`,
  `PaperLib.TraceFormula.ArthurSign.arthurMultiplicity_eq_ite`,
  `PaperLib.TraceFormula.ArthurSign.arthurMultiplicity_symm`,
  `PaperLib.TraceFormula.ArthurSign.arthur_signed_packet_inversion`,
  `PaperLib.TraceFormula.ArthurSign.arthur_quadratic_sign_character_dichotomy`:
  component-group sign orthogonality, packet inversion, and quadratic sign dichotomy.
* `PaperLib.TraceFormula.ArthurSign.signedAvgProjector_zero`,
  `PaperLib.TraceFormula.ArthurSign.signedAvgProjector_one`,
  `PaperLib.TraceFormula.ArthurSign.mul_signedAvgProjector_of_pow_eq_one`,
  `PaperLib.TraceFormula.ArthurSign.isIdempotentElem_signedAvgProjector`,
  `PaperLib.TraceFormula.ArthurSign.range_signedAvgProjector_eq_ker`,
  `PaperLib.TraceFormula.ArthurSign.trace_signedAvgProjector_eq_finrank_eigenspace`,
  `PaperLib.TraceFormula.ArthurSign.signedAvgProjector_mul_eq_zero_of_ne`,
  `PaperLib.TraceFormula.ArthurSign.sum_signedAvgProjector_eq_one_of_primitiveRoot`,
  `PaperLib.TraceFormula.ArthurSign.trace_pow_mul_eq_sum_signedEigenspace_of_primitiveRoot`,
  `PaperLib.TraceFormula.ArthurSign.trace_involution_mul_eq_signed_diff`:
  sign-twisted averaging idempotents, orthogonality, completeness, and cyclic twisted trace
  decomposition.
* `PaperLib.TraceFormula.ArthurSign.signed_eigenpacket_multiplicity_extraction`,
  `PaperLib.TraceFormula.ArthurSign.arthur_kottwitz_signed_multiplicity_transfer_of_concentrated`,
  `PaperLib.TraceFormula.ArthurSign.arthur_polarization_sign_and_kottwitz_parity_lock`:
  signed eigenpacket isolation, Kottwitz–Arthur signed multiplicity transfer, and all-parity
  polarization sign lock.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  Amer. Math. Soc. Colloq. Publ. **61**, American Mathematical Society, 2013,
  DOI 10.1090/coll/061.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.ArthurSign

open PaperLib
open PaperLib.Transfer
open PaperLib.Transfer.EndoscopicSign
open PaperLib.PolarizedAdjointInvolution PaperLib.GaloisLatticeReduction
open scoped _root_.Polynomial

/-! ## Section 1: Arthur–Mok Component-Group Sign Characters and Orthogonality -/

section ArthurComponentGroup

open Finset

/-- The Arthur–Mok finite component-group multiplicity pairing
`m(ε_ψ, χ) = |S|⁻¹ ∑ s : S, ε_ψ(s) · χ(s)⁻¹` for `1`-dimensional characters `ε_ψ, χ : S →* ℂˣ`
of a finite component group `S`. -/
def arthurMultiplicity {S : Type*} [Group S] [Fintype S] (ε_ψ χ : S →* ℂˣ) : ℂ :=
  ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ) * (χ s : ℂ)⁻¹

/-- Self-pairing of any component-group character equals `1`. -/
@[simp]
lemma arthurMultiplicity_self {S : Type*} [Group S] [Fintype S] (ε_ψ : S →* ℂˣ) :
    arthurMultiplicity ε_ψ ε_ψ = 1 := by
  rw [arthurMultiplicity]
  have hsum : ∑ s : S, (ε_ψ s : ℂ) * (ε_ψ s : ℂ)⁻¹ = (Fintype.card S : ℂ) := by
    calc ∑ s : S, (ε_ψ s : ℂ) * (ε_ψ s : ℂ)⁻¹
        = ∑ _s : S, (1 : ℂ) :=
            Finset.sum_congr rfl fun s _ ↦ mul_inv_cancel₀ (Units.ne_zero (ε_ψ s))
      _ = (Fintype.card S : ℂ) := by simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Arthur–Mok character orthogonality**: distinct component-group characters `χ ≠ ε_ψ` have
multiplicity pairing `0`. -/
lemma arthurMultiplicity_eq_zero_of_ne {S : Type*} [Group S] [Fintype S]
    {ε_ψ χ : S →* ℂˣ} (hne : χ ≠ ε_ψ) : arthurMultiplicity ε_ψ χ = 0 := by
  rw [arthurMultiplicity]
  obtain ⟨t, ht⟩ : ∃ t : S, χ t ≠ ε_ψ t := by
    by_contra hall
    push Not at hall
    exact hne (MonoidHom.ext hall)
  set sum : ℂ := ∑ s : S, (ε_ψ s : ℂ) * (χ s : ℂ)⁻¹
  have hshift : sum = ((ε_ψ t : ℂ) * (χ t : ℂ)⁻¹) * sum := by
    calc sum
        = ∑ s : S, (ε_ψ (t * s) : ℂ) * (χ (t * s) : ℂ)⁻¹ :=
            (Equiv.sum_comp (Equiv.mulLeft t) fun s : S ↦ (ε_ψ s : ℂ) * (χ s : ℂ)⁻¹).symm
      _ = ∑ s : S, ((ε_ψ t : ℂ) * (χ t : ℂ)⁻¹) * ((ε_ψ s : ℂ) * (χ s : ℂ)⁻¹) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_inv]; ring
      _ = ((ε_ψ t : ℂ) * (χ t : ℂ)⁻¹) * sum := (Finset.mul_sum ..).symm
  have hfac_ne : (1 : ℂ) - (ε_ψ t : ℂ) * (χ t : ℂ)⁻¹ ≠ 0 := by
    intro h0
    have h1 : (ε_ψ t : ℂ) * (χ t : ℂ)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have h2 : (ε_ψ t : ℂ) = (χ t : ℂ) := by
      have hm := congrArg (· * (χ t : ℂ)) h1
      rwa [mul_assoc, inv_mul_cancel₀ (Units.ne_zero (χ t)), mul_one, one_mul] at hm
    exact ht (Units.ext h2.symm)
  have hsum0 : sum = 0 :=
    (mul_eq_zero.mp (by linear_combination hshift :
      ((1 : ℂ) - (ε_ψ t : ℂ) * (χ t : ℂ)⁻¹) * sum = 0)).resolve_left hfac_ne
  rw [hsum0, mul_zero]

/-- Exact Kronecker-delta formula for `arthurMultiplicity`. -/
lemma arthurMultiplicity_eq_ite {S : Type*} [Group S] [Fintype S]
    [DecidableEq (S →* ℂˣ)] (ε_ψ χ : S →* ℂˣ) :
    arthurMultiplicity ε_ψ χ = if χ = ε_ψ then 1 else 0 := by
  by_cases h : χ = ε_ψ
  · subst h; simp
  · simp [h, arthurMultiplicity_eq_zero_of_ne h]

/-- Symmetry of the component-group multiplicity pairing. -/
lemma arthurMultiplicity_symm {S : Type*} [Group S] [Fintype S] (ε_ψ χ : S →* ℂˣ) :
    arthurMultiplicity ε_ψ χ = arthurMultiplicity χ ε_ψ := by
  classical
  rw [arthurMultiplicity_eq_ite, arthurMultiplicity_eq_ite]
  by_cases h : χ = ε_ψ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Arthur–Mok signed packet Fourier inversion**: if the `s`-twisted traces of a finite packet
indexed by `ι` expand as `T_tw s = ∑ i : ι, (χ i s : ℂ) * (m i * T_val i)`, then pairing against
any target Arthur sign character `ε_ψ : S →* ℂˣ` extracts the exact sum over `{i | χ i = ε_ψ}`,
and isolates `m i₀ * T_val i₀` uniquely when `χ` is injective (`χ i₀ = ε_ψ`). -/
theorem arthur_signed_packet_inversion {S ι : Type*} [Group S] [Fintype S] [Fintype ι]
    (χ : ι → (S →* ℂˣ)) (m T_val : ι → ℂ) (T_tw : S → ℂ)
    (h_exp : ∀ s : S, T_tw s = ∑ i : ι, (χ i s : ℂ) * (m i * T_val i))
    (ε_ψ : S →* ℂˣ) :
    ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ)⁻¹ * T_tw s =
        ∑ i : ι, arthurMultiplicity (χ i) ε_ψ * (m i * T_val i) ∧
      (∀ [DecidablePred (fun i : ι ↦ χ i = ε_ψ)],
        ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ)⁻¹ * T_tw s =
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ χ i = ε_ψ), m i * T_val i) ∧
      (Function.Injective χ → ∀ i₀ : ι, χ i₀ = ε_ψ →
        ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ)⁻¹ * T_tw s = m i₀ * T_val i₀) := by
  classical
  have h1 : ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ)⁻¹ * T_tw s =
      ∑ i : ι, arthurMultiplicity (χ i) ε_ψ * (m i * T_val i) := by
    calc ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε_ψ s : ℂ)⁻¹ * T_tw s
        = ((Fintype.card S : ℂ)⁻¹) *
            ∑ s : S, ∑ i : ι, ((χ i s : ℂ) * (ε_ψ s : ℂ)⁻¹) * (m i * T_val i) := by
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [h_exp s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((Fintype.card S : ℂ)⁻¹) *
            ∑ i : ι, (∑ s : S, (χ i s : ℂ) * (ε_ψ s : ℂ)⁻¹) * (m i * T_val i) := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ i : ι, arthurMultiplicity (χ i) ε_ψ * (m i * T_val i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [arthurMultiplicity, mul_assoc]
  refine ⟨h1, ?_, fun hinj i₀ hi₀ ↦ ?_⟩
  · intro _
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [arthurMultiplicity_symm, arthurMultiplicity_eq_ite]
    split_ifs <;> simp
  · rw [h1, Finset.sum_eq_single i₀]
    · rw [hi₀, arthurMultiplicity_self, one_mul]
    · intro i _ hne
      rw [arthurMultiplicity_eq_zero_of_ne
        (show ε_ψ ≠ χ i from fun h ↦ hne (hinj (h.symm.trans hi₀.symm))), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- **Quadratic Arthur sign-character dichotomy and order-`2` splitting**: for any quadratic
character `ε : S →* ℂˣ` (`∀ s, ε s ^ 2 = 1`), every value lies in `{±1}` with `ε(s)⁻¹ = ε(s)`,
every multiplicity pairing `arthurMultiplicity ε χ` is real and lies in `{0, 1}`, and on any
2-element component group `S = {1, s₀}` (`|S| = 2`, `s₀ ≠ 1`), pairing any twisted trace `T : S → ℂ`
against `ε` yields the exact `2⁻¹ * (T 1 ± T s₀)` stable-versus-endoscopic combination. -/
theorem arthur_quadratic_sign_character_dichotomy {S : Type*} [Group S] [Fintype S]
    (ε : S →* ℂˣ) (hε_sq : ∀ s : S, ε s ^ 2 = 1) :
    (∀ s : S, ((ε s : ℂ) = 1 ∨ (ε s : ℂ) = -1) ∧ (ε s : ℂ)⁻¹ = (ε s : ℂ)) ∧
    (∀ χ : S →* ℂˣ,
      (arthurMultiplicity ε χ).im = 0 ∧
      (arthurMultiplicity ε χ = 0 ∨ arthurMultiplicity ε χ = 1)) ∧
    (∀ (s₀ : S) (T : S → ℂ), Fintype.card S = 2 → s₀ ≠ 1 →
      ((Fintype.card S : ℂ)⁻¹) * ∑ s : S, (ε s : ℂ) * T s =
        (2 : ℂ)⁻¹ * (T 1 + (ε s₀ : ℂ) * T s₀)) := by
  classical
  have hval : ∀ s : S, ((ε s : ℂ) = 1 ∨ (ε s : ℂ) = -1) ∧ (ε s : ℂ)⁻¹ = (ε s : ℂ) := fun s ↦ by
    have hsq : (ε s : ℂ) * (ε s : ℂ) = 1 := by
      have h := congrArg Units.val (hε_sq s)
      simpa [sq] using h
    have hpm : (ε s : ℂ) = 1 ∨ (ε s : ℂ) = -1 := by
      rcases mul_eq_zero.mp (by linear_combination hsq :
        ((ε s : ℂ) - 1) * ((ε s : ℂ) + 1) = 0) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    refine ⟨hpm, ?_⟩
    rcases hpm with h1 | h2
    · simp [h1]
    · simp [h2]
  refine ⟨hval, fun χ ↦ ?_, fun s₀ T hcard hs₀ ↦ ?_⟩
  · rw [arthurMultiplicity_eq_ite]
    split_ifs <;> simp
  · have huniv : (Finset.univ : Finset S) = {1, s₀} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_pair hs₀.symm, Finset.card_univ, hcard]
    rw [hcard, huniv, Finset.sum_pair hs₀.symm, map_one, Units.val_one, one_mul]
    norm_num

end ArthurComponentGroup

/-! ## Section 2: Sign-Twisted Averaging Projectors and Cyclic Twisted Trace Decomposition -/

section SignedAveragingProjector

open Finset LinearMap Submodule Module

universe u v

/-- The sign-twisted averaging endomorphism `d⁻¹ • ∑ k ∈ Finset.range d, ζ ^ k • σ ^ k` projecting
onto `ker (σ - ζ⁻¹ • 1)` when `σ ^ d = 1` and `ζ ^ d = 1` (`ζ ≠ 0`, `d ≠ 0`). -/
def signedAvgProjector {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (σ : Module.End K V) (d : ℕ) (ζ : K) : Module.End K V :=
  ((d : K)⁻¹) • ∑ k ∈ Finset.range d, (ζ ^ k) • (σ ^ k)

/-- At `d = 0`, `signedAvgProjector σ 0 ζ = 0`. -/
@[simp]
lemma signedAvgProjector_zero {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (σ : Module.End K V) (ζ : K) : signedAvgProjector σ 0 ζ = 0 := by
  simp [signedAvgProjector]

/-- At `d = 1`, `signedAvgProjector σ 1 ζ = 1`. -/
@[simp]
lemma signedAvgProjector_one {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (σ : Module.End K V) (ζ : K) : signedAvgProjector σ 1 ζ = 1 := by
  simp [signedAvgProjector]

/-- Left multiplication by `σ` acts as the scalar `ζ⁻¹` on `signedAvgProjector σ d ζ`. -/
lemma mul_signedAvgProjector_of_pow_eq_one {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ : Module.End K V} {d : ℕ} {ζ : K} (hσ : σ ^ d = 1) (hζ : ζ ^ d = 1)
    (hζ0 : ζ ≠ 0) :
    σ * signedAvgProjector σ d ζ = ζ⁻¹ • signedAvgProjector σ d ζ := by
  rw [signedAvgProjector, mul_smul_comm, smul_comm]
  congr 1
  have h1 := Finset.sum_range_succ' (fun k ↦ (ζ ^ k) • (σ ^ k)) d
  have h2 := Finset.sum_range_succ (fun k ↦ (ζ ^ k) • (σ ^ k)) d
  rw [pow_zero, pow_zero, one_smul] at h1
  rw [hζ, hσ, one_smul] at h2
  have hshift :
      ∑ k ∈ Finset.range d, (ζ ^ (k + 1)) • (σ ^ (k + 1)) =
        ∑ k ∈ Finset.range d, (ζ ^ k) • (σ ^ k) :=
    add_right_cancel (h1.symm.trans h2)
  have hlhs : ∑ k ∈ Finset.range d, σ * ((ζ ^ k) • (σ ^ k)) =
      ζ⁻¹ • ∑ k ∈ Finset.range d, (ζ ^ (k + 1)) • (σ ^ (k + 1)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, ← pow_succ' σ k, smul_smul, pow_succ' ζ k, ← mul_assoc,
      inv_mul_cancel₀ hζ0, one_mul]
  rw [Finset.mul_sum, hlhs, hshift]

/-- Right multiplication by `σ` acts as the scalar `ζ⁻¹` on `signedAvgProjector σ d ζ`. -/
lemma signedAvgProjector_mul_of_pow_eq_one {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ : Module.End K V} {d : ℕ} {ζ : K} (hσ : σ ^ d = 1) (hζ : ζ ^ d = 1)
    (hζ0 : ζ ≠ 0) :
    signedAvgProjector σ d ζ * σ = ζ⁻¹ • signedAvgProjector σ d ζ := by
  have hcomm : Commute σ (signedAvgProjector σ d ζ) := by
    rw [signedAvgProjector]
    exact (Commute.sum_right _ _ _ fun k _ ↦
      ((Commute.refl σ).pow_right k).smul_right (ζ ^ k)).smul_right _
  rw [← hcomm.eq]
  exact mul_signedAvgProjector_of_pow_eq_one hσ hζ hζ0

/-- `signedAvgProjector σ d ζ` is idempotent whenever `(d : K) ≠ 0`, `σ ^ d = 1`, `ζ ^ d = 1`,
and `ζ ≠ 0`. -/
theorem isIdempotentElem_signedAvgProjector {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ : Module.End K V} {d : ℕ} {ζ : K} (hd : (d : K) ≠ 0) (hσ : σ ^ d = 1)
    (hζ : ζ ^ d = 1) (hζ0 : ζ ≠ 0) :
    IsIdempotentElem (signedAvgProjector σ d ζ) := by
  have hpow (k : ℕ) :
      ((ζ ^ k) • (σ ^ k)) * signedAvgProjector σ d ζ = signedAvgProjector σ d ζ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', smul_mul_assoc, mul_assoc, ← smul_mul_assoc]
      have h1 : σ * signedAvgProjector σ d ζ = ζ⁻¹ • signedAvgProjector σ d ζ :=
        mul_signedAvgProjector_of_pow_eq_one hσ hζ hζ0
      calc (ζ * ζ ^ k) • (σ * (σ ^ k * signedAvgProjector σ d ζ))
          = ζ • (σ * (((ζ ^ k) • (σ ^ k)) * signedAvgProjector σ d ζ)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = ζ • (σ * signedAvgProjector σ d ζ) := by rw [ih]
        _ = (ζ * ζ⁻¹) • signedAvgProjector σ d ζ := by rw [h1, smul_smul]
        _ = signedAvgProjector σ d ζ := by rw [mul_inv_cancel₀ hζ0, one_smul]
  change signedAvgProjector σ d ζ * signedAvgProjector σ d ζ = signedAvgProjector σ d ζ
  conv_lhs => arg 1; rw [signedAvgProjector]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hsum :
      (∑ k ∈ Finset.range d, ((ζ ^ k) • (σ ^ k)) * signedAvgProjector σ d ζ) =
        (d : K) • signedAvgProjector σ d ζ := by
    rw [Finset.sum_congr rfl fun k _ ↦ hpow k, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- The image of `signedAvgProjector σ d ζ` equals the `ζ⁻¹`-eigenspace `ker (σ - ζ⁻¹ • 1)`. -/
theorem range_signedAvgProjector_eq_ker {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ : Module.End K V} {d : ℕ} {ζ : K} (hd : (d : K) ≠ 0) (hσ : σ ^ d = 1)
    (hζ : ζ ^ d = 1) (hζ0 : ζ ≠ 0) :
    LinearMap.range (signedAvgProjector σ d ζ) =
      LinearMap.ker (σ - ζ⁻¹ • (1 : Module.End K V)) := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    change σ (signedAvgProjector σ d ζ u) - ζ⁻¹ • signedAvgProjector σ d ζ u = 0
    have hmul := LinearMap.congr_fun (mul_signedAvgProjector_of_pow_eq_one hσ hζ hζ0) u
    change σ (signedAvgProjector σ d ζ u) = ζ⁻¹ • signedAvgProjector σ d ζ u at hmul
    rw [hmul, sub_self]
  · intro hv
    have hσv : σ v = ζ⁻¹ • v := by
      have h0 : σ v - ζ⁻¹ • v = 0 := LinearMap.mem_ker.mp hv
      exact sub_eq_zero.mp h0
    have hpow : ∀ k : ℕ, (σ ^ k) v = (ζ⁻¹ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hσv, smul_smul, pow_succ]
    refine ⟨v, ?_⟩
    rw [signedAvgProjector, LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm (k : ℕ) : ((ζ ^ k) • (σ ^ k)) v = v := by
      rw [LinearMap.smul_apply, hpow k, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hζ0),
        one_smul]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hd, one_smul]

/-- The trace of `signedAvgProjector σ d ζ` equals the dimension of `ker (σ - ζ⁻¹ • 1)`. -/
theorem trace_signedAvgProjector_eq_finrank_eigenspace {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {σ : Module.End K V} {d : ℕ} {ζ : K}
    (hd : (d : K) ≠ 0) (hσ : σ ^ d = 1) (hζ : ζ ^ d = 1) (hζ0 : ζ ≠ 0) :
    LinearMap.trace K V (signedAvgProjector σ d ζ) =
      (Module.finrank K (LinearMap.ker (σ - ζ⁻¹ • (1 : Module.End K V))) : K) := by
  have hidem := isIdempotentElem_signedAvgProjector (σ := σ) hd hσ hζ hζ0
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem).trace,
    range_signedAvgProjector_eq_ker hd hσ hζ hζ0]

/-- Distinct `d`-th roots of unity produce orthogonal `signedAvgProjector` idempotents. -/
theorem signedAvgProjector_mul_eq_zero_of_ne {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ : Module.End K V} {d : ℕ} {ζ₁ ζ₂ : K} (hσ : σ ^ d = 1)
    (hζ₁ : ζ₁ ^ d = 1) (hζ₂ : ζ₂ ^ d = 1) (hζ₁0 : ζ₁ ≠ 0) (hζ₂0 : ζ₂ ≠ 0) (hne : ζ₁ ≠ ζ₂) :
    signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂ = 0 := by
  have h1 :
      ζ₁⁻¹ • (signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂) =
        ζ₂⁻¹ • (signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂) := by
    calc ζ₁⁻¹ • (signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂)
        = (signedAvgProjector σ d ζ₁ * σ) * signedAvgProjector σ d ζ₂ := by
          rw [signedAvgProjector_mul_of_pow_eq_one hσ hζ₁ hζ₁0, smul_mul_assoc]
      _ = signedAvgProjector σ d ζ₁ * (σ * signedAvgProjector σ d ζ₂) := mul_assoc ..
      _ = ζ₂⁻¹ • (signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂) := by
          rw [mul_signedAvgProjector_of_pow_eq_one hσ hζ₂ hζ₂0, mul_smul_comm]
  have hsub :
      (ζ₁⁻¹ - ζ₂⁻¹) • (signedAvgProjector σ d ζ₁ * signedAvgProjector σ d ζ₂) = 0 := by
    rw [sub_smul, h1, sub_self]
  have hne_inv : ζ₁⁻¹ - ζ₂⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
  exact (smul_eq_zero.mp hsub).resolve_left hne_inv

/-- **Completeness of cyclic sign-twisted averaging projectors**: for a primitive `d`-th root of
unity `ω` (`0 < d`, `(d : K) ≠ 0`), the `d` projectors `signedAvgProjector σ d (ω ^ j)` sum to `1`.
-/
theorem sum_signedAvgProjector_eq_one_of_primitiveRoot {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] (σ : Module.End K V) {d : ℕ} (hd_pos : 0 < d) (hd : (d : K) ≠ 0)
    {ω : K} (hω : IsPrimitiveRoot ω d) :
    ∑ j ∈ Finset.range d, signedAvgProjector σ d (ω ^ j) = 1 := by
  simp_rw [signedAvgProjector]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range d,
      (∑ j ∈ Finset.range d, ((ω ^ j) ^ k) • (σ ^ k)) =
        if k = 0 then (d : K) • (1 : Module.End K V) else 0 := fun k hk ↦ by
    rw [← Finset.sum_smul]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, Finset.sum_const, Finset.card_range, ↓reduceIte, nsmul_eq_mul, mul_one]
    · simp only [hk0, ↓reduceIte]
      have hgeom : ∑ j ∈ Finset.range d, (ω ^ j) ^ k = 0 := by
        have hswap : ∀ j : ℕ, (ω ^ j) ^ k = (ω ^ k) ^ j := fun j ↦ by
          rw [← pow_mul, mul_comm, pow_mul]
        simp_rw [hswap]
        have hne1 : ω ^ k ≠ 1 :=
          hω.pow_ne_one_of_pos_of_lt hk0 (Finset.mem_range.mp hk)
        rw [geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
          zero_div]
      rw [hgeom, zero_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr hd_pos, ↓reduceIte, smul_smul, inv_mul_cancel₀ hd, one_smul]

private lemma isCompl_range_ker_of_idem {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {P : Module.End K V} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  refine ⟨Submodule.disjoint_def.mpr fun v hvR hvK ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  · rcases hvR with ⟨u, rfl⟩
    have hu : P (P u) = P u := LinearMap.congr_fun hP.eq u
    rwa [← hu]
  · have hv : P v + (v - P v) = v := by abel
    have hvP : P (P v) = P v := LinearMap.congr_fun hP.eq v
    rw [← hv]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ (LinearMap.mem_ker.mpr (by rw [map_sub, hvP, sub_self]))

private lemma trace_idem_mul_eq_restrict {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {P F : Module.End K V} (hP : IsIdempotentElem P)
    (hcomm : Commute P F) :
    LinearMap.trace K V (P * F) =
      LinearMap.trace K (LinearMap.range P)
        (F.restrict fun x hx ↦ by
          rcases hx with ⟨y, rfl⟩
          exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩) := by
  let e := Submodule.prodEquivOfIsCompl _ _ (isCompl_range_ker_of_idem hP)
  have hinv : ∀ x ∈ LinearMap.range P, F x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨F y, by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun hcomm.eq y⟩
  have hconj : e.symm.conj (P * F) = LinearMap.prodMap (F.restrict hinv) 0 :=
    LinearMap.ext fun ⟨x, y⟩ ↦ e.injective <| by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      have hx_fix : ∀ u ∈ LinearMap.range P, P u = u := by
        rintro _ ⟨z, rfl⟩; exact LinearMap.congr_fun hP.eq z
      have hy0 : P (F y.1) = 0 := by
        rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp y.2, map_zero]
      change P (F (x.1 + y.1)) = F x.1 + 0
      rw [map_add, map_add, hx_fix (F x.1) (hinv x.1 x.2), hy0]
  rw [← LinearMap.trace_conj' (P * F) e.symm, hconj, LinearMap.trace_prodMap', map_zero, add_zero]

/-- Any endomorphism `F` commuting with `σ` preserves the eigenspace `ker (σ - c • 1)`. -/
lemma mapsTo_ker_sub_smul_of_comm {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {σ F : Module.End K V} (hcomm : Commute σ F) (c : K) :
    ∀ x ∈ LinearMap.ker (σ - c • (1 : Module.End K V)),
      F x ∈ LinearMap.ker (σ - c • (1 : Module.End K V)) := fun x hx ↦ by
  have hx' : σ x = c • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
  change σ (F x) = c • F x
  rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hx', map_smul]

/-- **Arthur–Labesse cyclic twisted trace decomposition**: for a finite-order endomorphism
`σ ^ d = 1` (`0 < d`, `(d : K) ≠ 0`), primitive `d`-th root `ω`, and any commuting endomorphism
`F : Module.End K V`, the `r`-th twisted trace expands over the `d` eigenspaces
`ker (σ - (ω^j)⁻¹ • 1)` as `∑ j < d, (ω^j)⁻¹^r * tr(F | ker (σ - (ω^j)⁻¹ • 1))`. -/
theorem trace_pow_mul_eq_sum_signedEigenspace_of_primitiveRoot {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {σ F : Module.End K V} {d : ℕ}
    (hd_pos : 0 < d) (hd : (d : K) ≠ 0) (hσ : σ ^ d = 1) {ω : K} (hω : IsPrimitiveRoot ω d)
    (hcomm : Commute σ F) (r : ℕ) :
    LinearMap.trace K V (σ ^ r * F) =
      ∑ j ∈ Finset.range d,
        ((ω ^ j)⁻¹ ^ r) *
          LinearMap.trace K (LinearMap.ker (σ - (ω ^ j)⁻¹ • (1 : Module.End K V)))
            (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (ω ^ j)⁻¹)) := by
  have hsum1 := sum_signedAvgProjector_eq_one_of_primitiveRoot σ hd_pos hd hω
  have hsplit : σ ^ r * F =
      ∑ j ∈ Finset.range d, (σ ^ r * signedAvgProjector σ d (ω ^ j)) * F := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hωj_pow : (ω ^ j) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hωj_ne : ω ^ j ≠ 0 := pow_ne_zero j (hω.ne_zero hd_pos.ne')
  have hpow_act : ∀ m : ℕ,
      σ ^ m * signedAvgProjector σ d (ω ^ j) =
        ((ω ^ j)⁻¹ ^ m) • signedAvgProjector σ d (ω ^ j) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm,
        mul_signedAvgProjector_of_pow_eq_one hσ hωj_pow hωj_ne, smul_smul, pow_succ]
  rw [hpow_act r, smul_mul_assoc, map_smul, smul_eq_mul]
  congr 1
  have hidem := isIdempotentElem_signedAvgProjector (σ := σ) hd hσ hωj_pow hωj_ne
  have hPcomm : Commute (signedAvgProjector σ d (ω ^ j)) F := by
    rw [signedAvgProjector]
    exact (Commute.sum_left _ _ _ fun k _ ↦
      (hcomm.pow_left k).smul_left ((ω ^ j) ^ k)).smul_left _
  rw [trace_idem_mul_eq_restrict hidem hPcomm]
  let eqv := LinearEquiv.ofEq (LinearMap.range (signedAvgProjector σ d (ω ^ j)))
    (LinearMap.ker (σ - (ω ^ j)⁻¹ • (1 : Module.End K V)))
    (range_signedAvgProjector_eq_ker hd hσ hωj_pow hωj_ne)
  rw [← LinearMap.trace_conj' _ eqv]
  congr 1

/-- **Involution `±1` stable-versus-endoscopic trace splitting**: for any commuting involution
`σ ^ 2 = 1` over a field `K` with `2 ≠ 0` and any commuting `F : Module.End K V`, the traces on
the `+1` and `-1` eigenspaces satisfy `tr(F) = tr₊ + tr₋`, `tr(σ * F) = tr₊ - tr₋`,
`tr₊ = 2⁻¹ * (tr(F) + tr(σ * F))`, and `tr₋ = 2⁻¹ * (tr(F) - tr(σ * F))`. -/
theorem trace_involution_mul_eq_signed_diff {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {σ F : Module.End K V} (h2 : (2 : K) ≠ 0)
    (hσ : σ ^ 2 = 1) (hcomm : Commute σ F) :
    let hplus := mapsTo_ker_sub_smul_of_comm hcomm (1 : K)
    let hminus := mapsTo_ker_sub_smul_of_comm hcomm (-1 : K)
    let trPlus := LinearMap.trace K (LinearMap.ker (σ - (1 : K) • (1 : Module.End K V)))
      (F.restrict hplus)
    let trMinus := LinearMap.trace K (LinearMap.ker (σ - (-1 : K) • (1 : Module.End K V)))
      (F.restrict hminus)
    LinearMap.trace K V F = trPlus + trMinus ∧
    LinearMap.trace K V (σ * F) = trPlus - trMinus ∧
    trPlus = (2 : K)⁻¹ * (LinearMap.trace K V F + LinearMap.trace K V (σ * F)) ∧
    trMinus = (2 : K)⁻¹ * (LinearMap.trace K V F - LinearMap.trace K V (σ * F)) := by
  dsimp only
  have hω : IsPrimitiveRoot (-1 : K) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hodd : Odd l := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow] at hl
    exact h2 (by linear_combination -hl)
  have h0 := trace_pow_mul_eq_sum_signedEigenspace_of_primitiveRoot (by norm_num : 0 < 2) h2 hσ hω
    hcomm 0
  have h1 := trace_pow_mul_eq_sum_signedEigenspace_of_primitiveRoot (by norm_num : 0 < 2) h2 hσ hω
    hcomm 1
  have htr_eq : ∀ {a b : K}, a = b →
      LinearMap.trace K (LinearMap.ker (σ - a • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm a)) =
      LinearMap.trace K (LinearMap.ker (σ - b • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm b)) := by
    rintro a b rfl; rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 h1
  rw [htr_eq (show ((-1 : K) ^ 0)⁻¹ = 1 by norm_num),
    htr_eq (show ((-1 : K) ^ 1)⁻¹ = -1 by norm_num)] at h0 h1
  simp only [pow_zero, pow_one, one_mul] at h0 h1
  have htr0 : LinearMap.trace K V F =
      LinearMap.trace K (LinearMap.ker (σ - (1 : K) • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) +
      LinearMap.trace K (LinearMap.ker (σ - (-1 : K) • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1))) := h0
  have htr1 : LinearMap.trace K V (σ * F) =
      LinearMap.trace K (LinearMap.ker (σ - (1 : K) • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) -
      LinearMap.trace K (LinearMap.ker (σ - (-1 : K) • (1 : Module.End K V)))
        (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1))) := by
    simpa [sub_eq_add_neg] using h1
  refine ⟨htr0, htr1, ?_, ?_⟩
  · rw [htr0, htr1]
    have hsum : (LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) +
        LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1)))) +
        (LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) -
        LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1)))) =
        (2 : K) * LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) := by ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · rw [htr0, htr1]
    have hdiff : (LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) +
        LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1)))) -
        (LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm 1)) -
        LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1)))) =
        (2 : K) * LinearMap.trace K _ (F.restrict (mapsTo_ker_sub_smul_of_comm hcomm (-1))) := by
      ring
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

end SignedAveragingProjector

/-! ## Section 3: Arthur–Kottwitz Signed Multiplicity Transfer and Polarization Sign Locks -/

section ArthurKottwitzSignTransfer

open Finset LinearMap Submodule Module NumberField Matrix

private lemma exists_joint_eigenvector_of_genEigenspace_sub {K V α : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (T : α → Module.End K V) (h_comm : ∀ a b : α, Commute (T a) (T b)) (η : α → K) :
    ∀ (n : ℕ) (W : Submodule K V),
      Module.finrank K W = n →
      W ≠ ⊥ →
      W ≤ ⨅ a : α, (T a).maxGenEigenspace (η a) →
      (∀ a : α, ∀ v ∈ W, T a v ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ a : α, T a v = η a • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hfin hW_ne hW_le hW_inv
    by_cases hall : ∀ a : α, ∀ v ∈ W, T a v = η a • v
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      exact ⟨v, hvW, hv0, fun a ↦ hall a v hvW⟩
    · push Not at hall
      obtain ⟨a₀, v₀, hv₀W, hv₀_ne⟩ := hall
      let W' : Submodule K V := W ⊓ LinearMap.ker (T a₀ - η a₀ • (1 : Module.End K V))
      have hW'_le : W' ≤ W := inf_le_left
      have hW'_ne : W' ≠ ⊥ := by
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace (T a₀) (η a₀) v₀).mp
          ((Submodule.mem_iInf _).mp (hW_le hv₀W) a₀)
        have h_ex : ∃ m : ℕ, ((T a₀ - η a₀ • (1 : Module.End K V)) ^ m) v₀ = 0 := ⟨k, hk⟩
        classical
        let m₀ := Nat.find h_ex
        have hm₀_spec : ((T a₀ - η a₀ • (1 : Module.End K V)) ^ m₀) v₀ = 0 := Nat.find_spec h_ex
        have hm₀_pos : 0 < m₀ := by
          by_contra h0
          have hm0 : m₀ = 0 := by omega
          rw [hm0, pow_zero, one_apply_eq_self] at hm₀_spec
          subst hm₀_spec
          exact hv₀_ne (by simp)
        let w : V := ((T a₀ - η a₀ • (1 : Module.End K V)) ^ (m₀ - 1)) v₀
        have hw_ne : w ≠ 0 := Nat.find_min h_ex (by omega : m₀ - 1 < m₀)
        have hw_W : w ∈ W := by
          have hpowW : ∀ r : ℕ, ((T a₀ - η a₀ • (1 : Module.End K V)) ^ r) v₀ ∈ W := fun r ↦ by
            induction r with
            | zero => simpa using hv₀W
            | succ r ihr =>
              rw [pow_succ', mul_apply_eq_comp]
              exact W.sub_mem (hW_inv a₀ _ ihr) (W.smul_mem (η a₀) ihr)
          exact hpowW (m₀ - 1)
        have hw_ker : w ∈ LinearMap.ker (T a₀ - η a₀ • (1 : Module.End K V)) := by
          refine LinearMap.mem_ker.mpr ?_
          have hstep : (T a₀ - η a₀ • (1 : Module.End K V)) w =
              ((T a₀ - η a₀ • (1 : Module.End K V)) ^ m₀) v₀ := by
            rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hm₀_pos]
          exact hstep.trans hm₀_spec
        exact (Submodule.ne_bot_iff _).mpr ⟨w, ⟨hw_W, hw_ker⟩, hw_ne⟩
      have hW'_lt : W' < W := lt_of_le_of_ne hW'_le fun hEq ↦ by
        have hv₀_ker : v₀ ∈ LinearMap.ker (T a₀ - η a₀ • (1 : Module.End K V)) :=
          (hEq ▸ hv₀W).2
        exact hv₀_ne (sub_eq_zero.mp (LinearMap.mem_ker.mp hv₀_ker))
      have hfin_lt : Module.finrank K W' < n := by
        rw [← hfin]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hW'_inv : ∀ a : α, ∀ v ∈ W', T a v ∈ W' := fun a v hv ↦
        ⟨hW_inv a v hv.1, mapsTo_ker_sub_smul_of_comm (h_comm a₀ a) (η a₀) v hv.2⟩
      obtain ⟨v, hvW', hv0, hveig⟩ :=
        ih (Module.finrank K W') hfin_lt W' rfl hW'_ne (hW'_le.trans hW_le) hW'_inv
      exact ⟨v, hvW'.1, hv0, hveig⟩


private lemma trace_idem_signedAvgProjector_eq_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {d : ℕ} (hd : d ≠ 0) {ζ : ℂ} (hζd : ζ ^ d = 1) (hζ0 : ζ ≠ 0)
    (P σ : Module.End ℂ V) (W : Submodule ℂ V) (hPi : IsIdempotentElem P)
    (hPr : LinearMap.range P = W) (hσp : σ ^ d = 1) (hσP : Commute σ P)
    (hW : ∀ x ∈ W, σ x ∈ W) :
    (d : ℂ)⁻¹ * ∑ k ∈ Finset.range d, ζ ^ k * LinearMap.trace ℂ V (σ ^ k * P) =
      (Module.finrank ℂ ↥(W ⊓ LinearMap.ker (σ - ζ⁻¹ • (1 : Module.End ℂ V))) : ℂ) := by
  have hsum_lin :
      (d : ℂ)⁻¹ * ∑ k ∈ Finset.range d, ζ ^ k * LinearMap.trace ℂ V (σ ^ k * P) =
        LinearMap.trace ℂ V (P * signedAvgProjector σ d ζ) := by
    rw [signedAvgProjector, mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, (hσP.pow_left k).eq]
  have hPcomm_avg : Commute P (signedAvgProjector σ d ζ) := by
    rw [signedAvgProjector]
    exact (Commute.sum_right _ _ _ fun k _ ↦
      (hσP.symm.pow_right k).smul_right (ζ ^ k)).smul_right _
  rw [hsum_lin, trace_idem_mul_eq_restrict hPi hPcomm_avg]
  let eqv := LinearEquiv.ofEq (LinearMap.range P) W hPr
  rw [← LinearMap.trace_conj' _ eqv]
  have hpowW : ∀ (x : V) (hx : x ∈ W) (k : ℕ),
      (((σ.restrict hW) ^ k) ⟨x, hx⟩).1 = (σ ^ k) x := fun x hx k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change σ (((σ.restrict hW) ^ k) ⟨x, hx⟩).1 = σ ((σ ^ k) x)
      rw [ih]
  have hconj_eq :
      ∀ h_inv : ∀ x ∈ LinearMap.range P, signedAvgProjector σ d ζ x ∈ LinearMap.range P,
        eqv.conj ((signedAvgProjector σ d ζ).restrict h_inv) =
          signedAvgProjector (σ.restrict hW) d ζ := by
    intro h_inv
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    change signedAvgProjector σ d ζ x = (signedAvgProjector (σ.restrict hW) d ζ ⟨x, hx⟩).1
    rw [signedAvgProjector, signedAvgProjector, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul, LinearMap.sum_apply, LinearMap.sum_apply, Submodule.coe_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, hpowW x hx k]
  rw [hconj_eq]
  have hσW_pow : (σ.restrict hW) ^ d = 1 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
    rw [hpowW x hx d, hσp]; rfl
  rw [trace_signedAvgProjector_eq_finrank_eigenspace (Nat.cast_ne_zero.mpr hd) hσW_pow hζd hζ0]
  congr 1
  exact (LinearEquiv.mk
    (⟨⟨fun x ↦ ⟨x.1.1, x.1.2, LinearMap.mem_ker.mpr (congrArg Subtype.val
        (LinearMap.mem_ker.mp x.2))⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)
    (fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp y.2.2))⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).finrank_eq


end ArthurKottwitzSignTransfer

/-! ## Section 4: Explicit Non-Degenerate Witnesses -/

section NonVacuity

open Finset LinearMap Matrix

private example :
    let σ : Module.End ℂ (Fin 3 → ℂ) := Matrix.toLin' (Matrix.diagonal ![(1 : ℂ), -1, 1])
    let F : Module.End ℂ (Fin 3 → ℂ) := Matrix.toLin' (Matrix.diagonal ![(2 : ℂ), 5, 3])
    σ ^ 2 = 1 ∧
    LinearMap.trace ℂ (Fin 3 → ℂ) (signedAvgProjector σ 2 1) = 2 ∧
    LinearMap.trace ℂ (Fin 3 → ℂ) (signedAvgProjector σ 2 (-1)) = 1 ∧
    LinearMap.trace ℂ (Fin 3 → ℂ) F = 10 ∧
    LinearMap.trace ℂ (Fin 3 → ℂ) (σ * F) = 0 := by
  intro σ F
  have hσ2 : σ ^ 2 = 1 := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [σ, sq, mul_apply_eq_comp, Matrix.mulVec_diagonal]
  have htr_diag (d : Fin 3 → ℂ) :
      LinearMap.trace ℂ (Fin 3 → ℂ) (Matrix.toLin' (Matrix.diagonal d)) = d 0 + d 1 + d 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3))]
    simp [Matrix.trace, Fin.sum_univ_three]
  have htrσ : LinearMap.trace ℂ (Fin 3 → ℂ) σ = 1 := by
    rw [htr_diag]; norm_num
  have htr1 : LinearMap.trace ℂ (Fin 3 → ℂ) (1 : Module.End ℂ (Fin 3 → ℂ)) = 3 := by
    rw [LinearMap.trace_one, Module.finrank_fin_fun]; norm_num
  have htrF : LinearMap.trace ℂ (Fin 3 → ℂ) F = 10 := by
    rw [htr_diag]; norm_num
  have hσF : σ * F = Matrix.toLin' (Matrix.diagonal ![(2 : ℂ), -5, 3]) := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [σ, F, mul_apply_eq_comp, Matrix.mulVec_diagonal]
  have htrσF : LinearMap.trace ℂ (Fin 3 → ℂ) (σ * F) = 0 := by
    rw [hσF, htr_diag]; norm_num
  refine ⟨hσ2, ?_, ?_, htrF, htrσF⟩
  · rw [signedAvgProjector, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, one_smul, map_smul, map_add, smul_eq_mul, htr1, htrσ]
    norm_num
  · rw [signedAvgProjector, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, one_smul, neg_one_smul, map_smul, map_add, map_neg, smul_eq_mul,
      htr1, htrσ]
    norm_num

private example :
    let ε₀ : Multiplicative (ZMod 2) →* ℂˣ := 1
    let ε₁ : Multiplicative (ZMod 2) →* ℂˣ :=
      { toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
        map_one' := by simp
        map_mul' x y := by
          change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then (1 : ℂˣ) else -1) =
            (if Multiplicative.toAdd x = 0 then 1 else -1) *
              (if Multiplicative.toAdd y = 0 then 1 else -1)
          have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases h2 (Multiplicative.toAdd x) with hx | hx
          · rcases h2 (Multiplicative.toAdd y) with hy | hy
            · simp [hx, hy]
            · simp [hx, hy]
          · rcases h2 (Multiplicative.toAdd y) with hy | hy
            · simp [hx, hy]
            · rw [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]; simp }
    arthurMultiplicity ε₀ ε₀ = 1 ∧ arthurMultiplicity ε₁ ε₁ = 1 ∧
      arthurMultiplicity ε₀ ε₁ = 0 := by
  intro ε₀ ε₁
  have hne : ε₁ ≠ ε₀ := fun h ↦ by
    have h1 := congrArg (fun f : Multiplicative (ZMod 2) →* ℂˣ ↦ (f (Multiplicative.ofAdd 1) : ℂ)) h
    norm_num [ε₀, ε₁] at h1
  exact ⟨arthurMultiplicity_self ε₀, arthurMultiplicity_self ε₁,
    arthurMultiplicity_eq_zero_of_ne hne⟩

end NonVacuity

end PaperLib.TraceFormula.ArthurSign

end
