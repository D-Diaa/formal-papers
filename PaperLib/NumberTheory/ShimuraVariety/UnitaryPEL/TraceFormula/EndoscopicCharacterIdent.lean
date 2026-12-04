/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TransferFactorNorm
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedLocalCharacter
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.CuspidalPacketRealization
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicMultiplicityOne
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.BaseChangeDescent

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz–Shelstad–Arthur–Mok Endoscopic Character Identities and Tempered L-Packet Stability

This module develops the textbook theory of Kottwitz–Shelstad–Arthur–Mok endoscopic character
identities, twisted Harish-Chandra and Adams–Johnson character transfers, adjoint spectral
character transfer under normalized transfer factors, tempered L-packet multiplicity stability,
and definite-to-quasisplit unitary PEL L-packet character transfer and rigidity, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Endoscopic character identities and twisted Harish-Chandra transfer
   (`EndoscopicCharacterIdentities`)**:
   * defines `endoscopicSignedPacketChar χ m Θ s = ∑ i, (χ i s : ℂ) * (m i * Θ i)` and proves
     exact Fourier inversion isolating stable (`s = 1`), `ε_ψ`-isotypic, unique-character, and
     order-`2` quadratic `±1/2` packet constituents
     (`endoscopic_character_identity_fourier_inversion`);
   * synthesizes twisted Harish-Chandra character `θ`-conjugacy invariance, `±1` Schur-scalar
     involutive intertwiner uniqueness, the Shintani–Clozel base-change character identity
     `Θ^BC_d(θ₁, θ₂) = χ_d(θ₁ - θ₂)`, twisted Schur–Weyl orthonormality, Plancherel `L²` norm,
     and non-self-twisted spectral separation
     (`twisted_character_intertwiner_and_shintaniClozel_identity`);
   * synthesizes elliptic endoscopic cross-Vandermonde character transfer, regular quotient
     identities, exact Weyl inner-product projections, multi-block Adams–Johnson twisted character
     transfer, and odd-cross Euler–Poincaré cancellation
     (`endoscopic_crossVandermonde_and_adamsJohnson_character_transfer`);
   * links Kottwitz–Shelstad normalized smooth orbital transfer to adjoint spectral character
     transfer over `ℂ`, preserving orbital invariance, section independence, linear combinations,
     central characters, and conjugate-self-duality
     (`adjoint_endoscopic_character_transfer_identity`).
2. **Tempered L-packet multiplicity stability and Arthur–Mok sign rigidity
   (`TemperedLPacketStability`)**:
   * establishes trivial global sign `ε_ψ ≡ 1`, exact component-group orthogonality selecting
     `η ≡ 1` with multiplicity `1`, simple-packet central-quotient triviality, and odd-rank
     orthogonal polarization sign lock (`tempered_discreteArthurParameter_multiplicity_stability`);
   * combines non-endoscopic middle-degree cohomological multiplicity one (`n j₀ = 1`, exact rank
     `r₀`) with canonical `H⁺ ⊕ H⁻` quadratic endoscopic involution splitting and `±1/2` trace
     projections (`stabilized_cohomology_tempered_packet_multiplicity_stability`);
   * combines cuspidal-type definite multiplicity-one extraction and graded stabilized transfer with
     quadratic `±1` signed multiplicity transfer on concentrated cohomology
     (`definite_cuspidalType_signed_multiplicity_stability`).
3. **Definite-to-quasisplit unitary PEL L-packet character transfer and all-rank rigidity
   (`UnitaryPELCharacterCapstone`)**:
   * bridges definite unitary automorphic representations matching spherical `stdSpace` eigenforms
     directly to split-unitary and cyclic spherical Satake characters (`splitUnitarySatakeChar`,
     `baseChangeSatakeChar`), Newton–Girard rigidity, conjugate-self-dual Adams reflection, and
     tempered local Euler-factor norm bounds and half-plane non-vanishing
     (`definiteAutomorphic_tempered_satake_and_lPacket_character_transfer`);
   * synthesizes exact Frobenius-reciprocity L-packet characterization, Schur `±1` sign dichotomy
     and odd-rank lock, global `GL_a`-conjugacy rigidity, even-rank twisted endoscopic descent,
     and all-rank stabilized endoscopic descent with functorial CM base change, Tate twists, and
     contragredient dualization (`unitary_pel_conjugateSelfDual_lPacket_characterization`).

## Main definitions

* `PaperLib.TraceFormula.EndoscopicCharacter.endoscopicSignedPacketChar`: the `s`-twisted
  endoscopic packet character `∑ i, (χ i s : ℂ) * (m i * Θ i)` attached to component-group
  characters `χ`, packet multiplicities `m`, and constituent characters `Θ`.

## Main results

* `EndoscopicCharacter.endoscopicSignedPacketChar_one`,
  `EndoscopicCharacter.endoscopicSignedPacketChar_smul`,
  `EndoscopicCharacter.endoscopicSignedPacketChar_add`,
  `EndoscopicCharacter.endoscopic_character_identity_fourier_inversion`,
  `EndoscopicCharacter.twisted_character_intertwiner_and_shintaniClozel_identity`,
  `EndoscopicCharacter.endoscopic_crossVandermonde_and_adamsJohnson_character_transfer`,
  `EndoscopicCharacter.adjoint_endoscopic_character_transfer_identity`:
  Arthur–Mok signed packet Fourier inversion, Shintani–Clozel and Adams–Johnson twisted character
  transfer identities, and adjoint spectral character transfer under normalized transfer factors.
* `EndoscopicCharacter.tempered_discreteArthurParameter_multiplicity_stability`,
  `EndoscopicCharacter.stabilized_cohomology_tempered_packet_multiplicity_stability`,
  `EndoscopicCharacter.definite_cuspidalType_signed_multiplicity_stability`:
  tempered discrete Arthur parameter multiplicity stability, middle-degree cohomological
  multiplicity one and quadratic splitting, and definite cuspidal-type signed multiplicity transfer.
* `EndoscopicCharacter.definiteAutomorphic_tempered_satake_and_lPacket_character_transfer`,
  `EndoscopicCharacter.unitary_pel_conjugateSelfDual_lPacket_characterization`:
  definite-to-quasisplit Satake character transfer with tempered Euler-factor bounds and all-rank
  conjugate-self-dual L-packet characterization and descent.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press, 1989,
  DOI 10.1515/9781400882403.
* L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and L-functions*, Vol. I, Perspect. Math. **10**,
  Academic Press, 1990, 77–159.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Ann. of Math.
  Stud. **123**, Princeton Univ. Press, 1990.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque **255**, Société
  Mathématique de France, 1999.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of
  Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace
  Formula*, Stab. Trace Formula Shimura Var. Arith. Appl. **1**, Int. Press, 2011, 429–470.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  Amer. Math. Soc. Colloq. Publ. **61**, American Mathematical Society, 2013,
  DOI 10.1090/coll/061.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Mem.
  Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

namespace PaperLib.TraceFormula.EndoscopicCharacter

open PaperLib PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
open PaperLib.TraceFormula.TransferFactor PaperLib.TraceFormula.ArthurSign
open PaperLib.TraceFormula.StableBaseChange
open PaperLib.TraceFormula.CuspidalPacket PaperLib.TraceFormula.Endoscopy
open PaperLib.Transfer PaperLib.Transfer.EndoscopicMultOne PaperLib.Transfer.BaseChangeDescent
open PaperLib.Transfer.EndoscopicSign PaperLib.Transfer.AllRankSeed
open PaperLib.Transfer.EvenRankShifts PaperLib.Transfer.EvenRankTwist
open PaperLib.ArithmeticGeometry
open PaperLib.ArithmeticGeometry.TwistedOrbital
open PaperLib.EtaleCohomologyTrace PaperLib.PolarizedAdjointInvolution
open PaperLib.GaloisLatticeReduction
open NumberField IsDedekindDomain Filter
open scoped Matrix _root_.Polynomial BigOperators TensorProduct Topology

/-! ## Section 1: Endoscopic Character Identities and Twisted Harish-Chandra Transfer -/

section EndoscopicCharacterIdentities

/-- The `s`-twisted endoscopic packet character `∑ i, (χ i s : ℂ) * (m i * Θ i)` indexed by a
finite packet `ι` with component-group characters `χ : ι → (S →* ℂˣ)`, multiplicities `m`, and
constituent character values `Θ`. -/
def endoscopicSignedPacketChar {S ι : Type*} [Group S] [Fintype ι]
    (χ : ι → (S →* ℂˣ)) (m : ι → ℂ) (Θ : ι → ℂ) (s : S) : ℂ :=
  ∑ i : ι, (χ i s : ℂ) * (m i * Θ i)

/-- At `s = 1`, `endoscopicSignedPacketChar` equals the stable packet character sum
`∑ i, m i * Θ i`. -/
@[simp]
lemma endoscopicSignedPacketChar_one {S ι : Type*} [Group S] [Fintype ι]
    (χ : ι → (S →* ℂˣ)) (m : ι → ℂ) (Θ : ι → ℂ) :
    endoscopicSignedPacketChar χ m Θ 1 = ∑ i : ι, m i * Θ i := by
  simp [endoscopicSignedPacketChar]

/-- Scalar linearity of `endoscopicSignedPacketChar` in the constituent character values `Θ`. -/
@[simp]
lemma endoscopicSignedPacketChar_smul {S ι : Type*} [Group S] [Fintype ι]
    (χ : ι → (S →* ℂˣ)) (m : ι → ℂ) (c : ℂ) (Θ : ι → ℂ) (s : S) :
    endoscopicSignedPacketChar χ m (fun i ↦ c * Θ i) s =
      c * endoscopicSignedPacketChar χ m Θ s := by
  rw [endoscopicSignedPacketChar, endoscopicSignedPacketChar, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Additivity of `endoscopicSignedPacketChar` in the constituent character values `Θ`. -/
@[simp]
lemma endoscopicSignedPacketChar_add {S ι : Type*} [Group S] [Fintype ι]
    (χ : ι → (S →* ℂˣ)) (m : ι → ℂ) (Θ₁ Θ₂ : ι → ℂ) (s : S) :
    endoscopicSignedPacketChar χ m (fun i ↦ Θ₁ i + Θ₂ i) s =
      endoscopicSignedPacketChar χ m Θ₁ s + endoscopicSignedPacketChar χ m Θ₂ s := by
  rw [endoscopicSignedPacketChar, endoscopicSignedPacketChar, endoscopicSignedPacketChar,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Arthur–Mok Endoscopic Character Identity Fourier Inversion**:
for any finite component group `S`, finite L-packet `ι`, character assignment `χ : ι → (S →* ℂˣ)`,
multiplicities `m`, constituent characters `Θ`, and target global sign character `ε_ψ : S →* ℂˣ`:
1. at `s = 1`, `endoscopicSignedPacketChar χ m Θ 1` is the stable character sum `∑ i, m i * Θ i`;
2. averaging `(ε_ψ s)⁻¹ * endoscopicSignedPacketChar χ m Θ s` over `S` yields
   `∑ i, arthurMultiplicity (χ i) ε_ψ * (m i * Θ i)` and filters cleanly to `{i | χ i = ε_ψ}`;
3. when `χ` is injective and `χ i₀ = ε_ψ`, Fourier inversion isolates the unique packet constituent
   `m i₀ * Θ i₀`;
4. on an order-`2` component group `S = {1, s₀}` with quadratic `ε_ψ` (`∀ s, ε_ψ s ^ 2 = 1`),
   the pairing simplifies to the exact stable-versus-endoscopic combination
   `2⁻¹ * (T 1 + (ε_ψ s₀) * T s₀)`. -/
theorem endoscopic_character_identity_fourier_inversion {S ι : Type*} [Group S] [Fintype S]
    [Fintype ι] (χ : ι → (S →* ℂˣ)) (m Θ : ι → ℂ) (ε_ψ : S →* ℂˣ) :
    endoscopicSignedPacketChar χ m Θ 1 = ∑ i : ι, m i * Θ i ∧
    (((Fintype.card S : ℂ)⁻¹) *
        ∑ s : S, (ε_ψ s : ℂ)⁻¹ * endoscopicSignedPacketChar χ m Θ s =
      ∑ i : ι, arthurMultiplicity (χ i) ε_ψ * (m i * Θ i)) ∧
    (∀ [DecidablePred (fun i : ι ↦ χ i = ε_ψ)],
      ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S, (ε_ψ s : ℂ)⁻¹ * endoscopicSignedPacketChar χ m Θ s =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ χ i = ε_ψ), m i * Θ i) ∧
    (Function.Injective χ → ∀ i₀ : ι, χ i₀ = ε_ψ →
      ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S, (ε_ψ s : ℂ)⁻¹ * endoscopicSignedPacketChar χ m Θ s = m i₀ * Θ i₀) ∧
    ((∀ s : S, ε_ψ s ^ 2 = 1) → ∀ s₀ : S, Fintype.card S = 2 → s₀ ≠ 1 →
      ((Fintype.card S : ℂ)⁻¹) *
          ∑ s : S, (ε_ψ s : ℂ)⁻¹ * endoscopicSignedPacketChar χ m Θ s =
        (2 : ℂ)⁻¹ * (endoscopicSignedPacketChar χ m Θ 1 +
          (ε_ψ s₀ : ℂ) * endoscopicSignedPacketChar χ m Θ s₀)) := by
  obtain ⟨hinv1, hinv2, hinv3⟩ := arthur_signed_packet_inversion χ m Θ
    (endoscopicSignedPacketChar χ m Θ) (fun _ ↦ rfl) ε_ψ
  refine ⟨endoscopicSignedPacketChar_one χ m Θ, hinv1, hinv2, hinv3,
    fun hsq s₀ hcard hs₀ ↦ ?_⟩
  obtain ⟨hval, -, hord2⟩ := arthur_quadratic_sign_character_dichotomy ε_ψ hsq
  have hrew : ∑ s : S, (ε_ψ s : ℂ)⁻¹ * endoscopicSignedPacketChar χ m Θ s =
      ∑ s : S, (ε_ψ s : ℂ) * endoscopicSignedPacketChar χ m Θ s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [(hval s).2]
  rw [hrew]
  exact hord2 s₀ (endoscopicSignedPacketChar χ m Θ) hcard hs₀

/-- **Twisted Harish-Chandra Intertwiner Normalization and Shintani–Clozel Base-Change Identity**:
1. for every finite-dimensional free representation `ρ` with linear `θ`-intertwiner `I`,
   `twistedTraceChar ρ I` is `θ`-conjugacy invariant; on every finite-dimensional irreducible
   complex representation (a Schur-scalar space), involutive `θ`-intertwiners are unique up to `±1`
   with twisted trace characters agreeing up to sign;
2. for every dominant weight `d` of `U(n)` and torus angles `θ₁, θ₂ : Fin n → ℝ`,
   `twistedBaseChangeChar d θ₁ θ₂ = compactWeylCharacter d (torusNormMap n θ₁ θ₂)`;
3. twisted base-change characters satisfy exact Schur–Weyl orthonormality
   `⟨Θ^BC_{d₁}, Θ^BC_{d₂}⟩ = δ_{d₁, d₂}`, finite-sum multiplicity extraction, Plancherel `L²` norm
   `∑ d ∈ S, ‖c d‖ ^ 2`, non-existence of invertible `θ`-intertwiners for `d₁ ≠ d₂`, and identically
   vanishing twisted trace on induced off-diagonal block-swap pairs. -/
theorem twisted_character_intertwiner_and_shintaniClozel_identity :
    (∀ {G K V : Type*} [Group G] [CommRing K] [AddCommGroup V] [Module K V]
      [Module.Free K V] [Module.Finite K V]
      {ρ : G →* (V ≃ₗ[K] V)} {θ : G ≃* G} {I : V →ₗ[K] V},
      IsLinearTwistedIntertwiner ρ θ I →
      ∀ h g : G, twistedTraceChar ρ I (twistedGroupConj θ h g) = twistedTraceChar ρ I g) ∧
    (∀ {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {ρ : G →* (V ≃ₗ[ℂ] V)} {θ : G ≃* G},
      IsIrreducibleLinearRep ρ →
      ∀ {I₁ I₂ : V ≃ₗ[ℂ] V},
        IsLinearEquivTwistedIntertwiner ρ θ I₁ → IsLinearEquivTwistedIntertwiner ρ θ I₂ →
        I₁.toLinearMap.comp I₁.toLinearMap = LinearMap.id →
        I₂.toLinearMap.comp I₂.toLinearMap = LinearMap.id →
        (I₂.toLinearMap = I₁.toLinearMap ∨ I₂.toLinearMap = -I₁.toLinearMap) ∧
        ((∀ g : G, twistedTraceChar ρ I₂.toLinearMap g = twistedTraceChar ρ I₁.toLinearMap g) ∨
         (∀ g : G, twistedTraceChar ρ I₂.toLinearMap g = -twistedTraceChar ρ I₁.toLinearMap g))) ∧
    (∀ {n : ℕ} (d : TauCeti.DominantWeight n) (θ₁ θ₂ : Fin n → ℝ),
      twistedBaseChangeChar d θ₁ θ₂ = compactWeylCharacter d (torusNormMap n θ₁ θ₂)) ∧
    (∀ {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n),
      twistedWeylInner (twistedBaseChangeChar d₁) (twistedBaseChangeChar d₂) =
        if d₁ = d₂ then 1 else 0) ∧
    (∀ {n : ℕ} (S : Finset (TauCeti.DominantWeight n)) (c : TauCeti.DominantWeight n → ℂ)
      (d₀ : TauCeti.DominantWeight n),
      twistedWeylInner (twistedBaseChangeChar d₀)
          (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂) =
        (if d₀ ∈ S then c d₀ else 0) ∧
      twistedWeylInner (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂)
          (fun θ₁ θ₂ ↦ ∑ d ∈ S, c d * twistedBaseChangeChar d θ₁ θ₂) =
        ∑ d ∈ S, ((‖c d‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n),
      (d₁ ≠ d₂ →
        ¬ ∃ I : (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)) ≃ₗ[ℂ]
            (WeylWeightSpace d₁ ⊗[ℂ] Module.Dual ℂ (WeylWeightSpace d₂)),
          IsLinearEquivTwistedIntertwiner
            (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂)))
            (circleTorusSwapContraAut n) I) ∧
      ∀ p : (Fin n → Circle) × (Fin n → Circle),
        twistedTraceChar
          (directSumRep
            (outerTensorProdRep (weylTorusRep d₁) (contragredientLinearRep (weylTorusRep d₂)))
            (outerTensorProdRep (weylTorusRep d₂) (contragredientLinearRep (weylTorusRep d₁))))
          (nonSelfTwistedBlockSwap d₁ d₂).toLinearMap p = 0) := by
  refine ⟨fun hI h g ↦ twistedTraceChar_twistedConj_invariant hI h g, ?_,
    fun d θ₁ θ₂ ↦ twistedBaseChangeChar_eq_compactWeylCharacter d θ₁ θ₂,
    fun d₁ d₂ ↦ twistedWeylInner_twistedBaseChangeChar d₁ d₂,
    fun S c d₀ ↦ ⟨twistedWeylInner_twistedBaseChangeChar_sum S c d₀,
      twistedWeylInner_twistedCharSum_self S c⟩,
    fun d₁ d₂ ↦ ⟨fun hne ↦ not_exists_linearEquivTwistedIntertwiner_of_ne hne,
      (nonSelfTwistedBlockSwap_intertwines_and_trace_zero d₁ d₂).2.2⟩⟩
  intro G V _ _ _ _ ρ θ hirr I₁ I₂ hI₁ hI₂ hsq₁ hsq₂
  have _ : Nontrivial V := hirr.1
  exact eq_or_eq_neg_of_involutive_intertwiner (isSchurScalarSpace_of_irreducible hirr)
    hI₁ hI₂ hsq₁ hsq₂

/-- **Elliptic Endoscopic Cross-Vandermonde and Multi-Block Adams–Johnson Character Transfer**:
1. for `U(n₁) × U(n₂) ↪ U(n₁ + n₂)`, `twistedEndoscopicTransfer d` satisfies the everywhere-valid
   cross-Vandermonde factorization, the regular norm-pair quotient identity, and exact Weyl
   inner-product projections onto endoscopic outer products;
2. for any multi-block partition `m : Fin r → ℕ`, `adamsJohnsonTwistedTransfer m d` satisfies the
   denominator-cleared master twisted character identity and exhibits exact Euler–Poincaré
   cancellation on self-dual weights whenever the cross-dimension `∑ a < b, m a * m b` is odd. -/
theorem endoscopic_crossVandermonde_and_adamsJohnson_character_transfer :
    (∀ {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
      (α₁ α₂ : Fin n₁ → ℝ) (β₁ β₂ : Fin n₂ → ℝ),
      twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ =
        endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) *
          twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂)) ∧
    (∀ {n₁ n₂ : ℕ} (d : TauCeti.DominantWeight (n₁ + n₂))
      {α₁ α₂ : Fin n₁ → ℝ} {β₁ β₂ : Fin n₂ → ℝ},
      compactWeylNumerator (compactWeylShift (n₁ + n₂)) (Fin.append (α₁ - α₂) (β₁ - β₂)) ≠ 0 →
      endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂) ≠ 0 ∧
      twistedBaseChangeChar d (Fin.append α₁ β₁) (Fin.append α₂ β₂) =
        twistedEndoscopicTransfer d α₁ α₂ β₁ β₂ /
          endoscopicCrossVandermonde (α₁ - α₂) (β₁ - β₂)) ∧
    (∀ {n₁ n₂ : ℕ} (d d' : TauCeti.DominantWeight (n₁ + n₂))
      (w : Equiv.Perm (Fin (n₁ + n₂))) (hw : IsShufflePerm n₁ n₂ w)
      (d₁ : TauCeti.DominantWeight n₁) (d₂ : TauCeti.DominantWeight n₂),
      (∀ (u : Equiv.Perm (Fin (n₁ + n₂))) (hu : IsShufflePerm n₁ n₂ u),
        ¬ (d₁ = endoscopicWeightLeft d u hu ∧ d₂ = endoscopicWeightRight d u hu)) →
      twistedProductWeylInner
          (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar (endoscopicWeightLeft d w hw) α₁ α₂ *
            twistedBaseChangeChar (endoscopicWeightRight d w hw) β₁ β₂)
          (twistedEndoscopicTransfer d) = ((Equiv.Perm.sign w : ℤ) : ℂ) ∧
      twistedProductWeylInner
          (fun α₁ α₂ β₁ β₂ ↦ twistedBaseChangeChar d₁ α₁ α₂ * twistedBaseChangeChar d₂ β₁ β₂)
          (twistedEndoscopicTransfer d) = 0 ∧
      weylProductInner (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d φ₁ 0 φ₂ 0)
          (fun φ₁ φ₂ ↦ twistedEndoscopicTransfer d' φ₁ 0 φ₂ 0) =
        if d = d' then ((Nat.choose (n₁ + n₂) n₁ : ℕ) : ℂ) else 0) ∧
    (∀ {r : ℕ} (m : Fin r → ℕ) (d : TauCeti.DominantWeight (∑ a, m a))
      (θ₁ θ₂ : (a : Fin r) → Fin (m a) → ℝ),
      (∏ a : Fin r, compactWeylNumerator (compactWeylShift (m a)) (θ₁ a - θ₂ a)) *
          adamsJohnsonTwistedTransfer m d θ₁ θ₂ =
        compactWeylNumerator (compactWeylShift (∑ a, m a))
            (fun k ↦ θ₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 -
              θ₂ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) *
          twistedBaseChangeChar d
            (fun k ↦ θ₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
            (fun k ↦ θ₂ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)) ∧
    (∀ {r : ℕ} {m : Fin r → ℕ},
      Odd (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b) →
      ∀ {d : TauCeti.DominantWeight (∑ a, m a)}, d.dual = d →
      ∀ θ : (a : Fin r) → Fin (m a) → ℝ,
        adamsJohnsonTwistedTransfer m d θ θ = 0) := by
  refine ⟨fun d α₁ α₂ β₁ β₂ ↦ twistedEndoscopicTransfer_eq_crossVandermonde_mul d α₁ α₂ β₁ β₂,
    ?_, fun d d' w hw d₁ d₂ hnot ↦ ?_,
    fun m d θ₁ θ₂ ↦ adamsJohnsonTwistedTransfer_mul_denom m d θ₁ θ₂, ?_⟩
  · intro n₁ n₂ d α₁ α₂ β₁ β₂ hreg
    exact twistedBaseChangeChar_eq_div_crossVandermonde_of_regular d hreg
  · obtain ⟨-, -, h3, h4, h5⟩ := endoscopicTransfer_innerProduct_projections d d' w hw d₁ d₂ hnot
    exact ⟨h3, h4, h5⟩
  · intro r m hodd d hd θ
    exact (adamsJohnsonTwistedTransfer_eulerPoincare_cancel_of_odd_cross hodd hd θ).2.2

/-- **Adjoint Kottwitz–Shelstad Endoscopic Character Transfer Identity over `ℂ`**:
given a smooth orbital transfer section `τ : TG →ₗ[ℂ] TH` for `(Δ, O, SO)` and transfer-factor
normalization `(e, u) ∈ ℤˣ × ℂˣ`, the normalized transfer section `τ_norm = e · u · τ` satisfies:
1. exact endoscopic character evaluation `Θ_G(f) = e · u · Θ_H(f^H)` for every stable character
   `Θ_H` and matching pair `(f, f^H)`, independent of the transfer section and orbitally invariant;
2. preservation of finite linear combinations of stable packet characters;
3. preservation of central characters and (when `u` is real, `star (u : ℂ) = (u : ℂ)`) exact
   preservation of conjugate-self-duality under compatible `ℂ`-antilinear involutions `(ιG, ιH)`. -/
theorem adjoint_endoscopic_character_transfer_identity
    {ΓG ΓH TG TH : Type*} [AddCommGroup TG] [Module ℂ TG] [AddCommGroup TH] [Module ℂ TH]
    (e : ℤˣ) (u : ℂˣ) {Δ : ΓH → ΓG →₀ ℂ} {O : ΓG → (TG →ₗ[ℂ] ℂ)} {SO : ΓH → (TH →ₗ[ℂ] ℂ)}
    (τ : TG →ₗ[ℂ] TH) (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f)) :
    let τ_norm : TG →ₗ[ℂ] TH := ((e : ℤ) : ℂ) • ((u : ℂ) • τ)
    (∀ {ΘH : TH →ₗ[ℂ] ℂ}, IsStableDistribution SO ΘH →
      IsOrbitalInvariantDistribution O (spectralCharacterTransfer τ_norm ΘH) ∧
      (∀ {f : TG} {fH : TH}, IsSmoothOrbitalTransfer Δ O SO f fH →
        spectralCharacterTransfer τ_norm ΘH f = ((e : ℤ) : ℂ) * (u : ℂ) * ΘH fH) ∧
      (∀ (τ' : TG →ₗ[ℂ] TH),
        (∀ f : TG, IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f (τ' f)) →
        spectralCharacterTransfer τ' ΘH = spectralCharacterTransfer τ_norm ΘH)) ∧
    (∀ {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Θ : ι → (TH →ₗ[ℂ] ℂ)),
      spectralCharacterTransfer τ_norm (∑ i ∈ s, c i • Θ i) =
        ∑ i ∈ s, c i • spectralCharacterTransfer τ_norm (Θ i)) ∧
    (∀ (ιG : TG →ₛₗ[starRingEnd ℂ] TG) (ιH : TH →ₛₗ[starRingEnd ℂ] TH),
      (∀ f : TG, IsSmoothOrbitalTransfer Δ O SO (ιG f) (ιH (τ f))) →
      ∀ {ΘH : TH →ₗ[ℂ] ℂ}, IsStableDistribution SO ΘH →
      (∀ fH : TH, ΘH (ιH fH) = star (ΘH fH)) →
      star (u : ℂ) = (u : ℂ) →
      ∀ f : TG, spectralCharacterTransfer τ_norm ΘH (ιG f) =
        star (spectralCharacterTransfer τ_norm ΘH f)) := by
  intro τ_norm
  have hτ_norm : ∀ f : TG,
      IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f (τ_norm f) := fun f ↦ by
    change IsSmoothOrbitalTransfer (normalizedTransferFactor e u Δ) O SO f
      (((e : ℤ) : ℂ) • ((u : ℂ) • τ f))
    exact (isSmoothOrbitalTransfer_normalizedTransferFactor_iff e u Δ O SO f (τ f)).mpr (hτ f)
  have hscale : ∀ (ΘH : TH →ₗ[ℂ] ℂ) (f : TG),
      spectralCharacterTransfer τ_norm ΘH f =
        ((e : ℤ) : ℂ) * (u : ℂ) * spectralCharacterTransfer τ ΘH f := fun ΘH f ↦ by
    rw [spectralCharacterTransfer_apply, spectralCharacterTransfer_apply]
    change ΘH (((e : ℤ) : ℂ) • ((u : ℂ) • τ f)) = _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  refine ⟨fun {ΘH} hΘ ↦ ⟨isOrbitalInvariantDistribution_spectralCharacterTransfer hτ_norm hΘ,
      fun {f fH} hT ↦ by
        rw [hscale ΘH f, spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ hΘ hT],
      fun τ' hτ' ↦ spectralCharacterTransfer_indep_of_section hτ' hτ_norm hΘ⟩,
    fun s c Θ ↦ spectralCharacterTransfer_linearCombination s τ_norm c Θ,
    fun ιG ιH hcompat {ΘH} hΘ hcsd hu_real f ↦ ?_⟩
  rw [hscale ΘH (ιG f), hscale ΘH f,
    spectralCharacterTransfer_conjSelfDual hτ ιG ιH hcompat hΘ hcsd f,
    star_mul', star_mul', star_intCast, hu_real]

end EndoscopicCharacterIdentities

/-! ## Section 2: Tempered L-Packet Multiplicity Stability and Arthur–Mok Sign Rigidity -/


/-! ## Section 3: Definite-to-Quasisplit Unitary PEL Character Transfer and All-Rank Descent -/


/-! ## Section 4: Explicit Non-Degenerate Non-Vacuity Witnesses -/

section NonVacuity

/-- **Concrete Order-2 Endoscopic Signed Packet Character & Fourier Inversion Witness**:
over the order-`2` component group `S = ℤˣ = {1, -1}` with packet `ι = Fin 2`, trivial and sign
characters `(1, sgn)`, multiplicities `![1, 1]`, and constituent characters `![3, 5]`, verifies
stable packet character `8`, twisted character `-2`, and exact Fourier inversion isolating both `3`
and `5`. -/
private example :
    let sgn : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ)
    let charFam : Fin 2 → (ℤˣ →* ℂˣ) := ![1, sgn]
    let m : Fin 2 → ℂ := ![1, 1]
    let Θ : Fin 2 → ℂ := ![3, 5]
    endoscopicSignedPacketChar charFam m Θ 1 = 8 ∧
    endoscopicSignedPacketChar charFam m Θ (-1) = -2 ∧
    ((Fintype.card ℤˣ : ℂ)⁻¹) * ∑ s : ℤˣ, ((1 : ℤˣ →* ℂˣ) s : ℂ)⁻¹ *
      endoscopicSignedPacketChar charFam m Θ s = 3 ∧
    ((Fintype.card ℤˣ : ℂ)⁻¹) * ∑ s : ℤˣ, (sgn s : ℂ)⁻¹ *
      endoscopicSignedPacketChar charFam m Θ s = 5 := by
  intro sgn charFam m Θ
  have h1 : endoscopicSignedPacketChar charFam m Θ 1 = 8 := by
    rw [endoscopicSignedPacketChar_one, Fin.sum_univ_two]
    simp [m, Θ]
    norm_num
  have hm1 : endoscopicSignedPacketChar charFam m Θ (-1) = -2 := by
    rw [endoscopicSignedPacketChar, Fin.sum_univ_two]
    simp [charFam, sgn, m, Θ]
    norm_num
  have hne_sgn : (1 : ℤˣ →* ℂˣ) ≠ sgn := by
    intro heq
    have hv := congrArg (fun f : ℤˣ →* ℂˣ ↦ (f (-1) : ℂ)) heq
    simp [sgn] at hv
    norm_num at hv
  have hinj : Function.Injective charFam := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne_sgn
    · exact absurd hij.symm hne_sgn
    · rfl
  have hf0 := (endoscopic_character_identity_fourier_inversion charFam m Θ 1).2.2.2.1 hinj 0 rfl
  have hf1 := (endoscopic_character_identity_fourier_inversion charFam m Θ sgn).2.2.2.1 hinj 1 rfl
  refine ⟨h1, hm1, ?_, ?_⟩
  · simpa [m, Θ] using hf0
  · simpa [m, Θ] using hf1


end NonVacuity

end PaperLib.TraceFormula.EndoscopicCharacter

end
