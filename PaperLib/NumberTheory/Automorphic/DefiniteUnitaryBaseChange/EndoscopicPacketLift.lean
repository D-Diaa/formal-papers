/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanWeightLift
import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedDiscreteSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endoscopic Abelian Isobaric Packet Lifts, Trivial-Character Realizations, and Sharpness

This module establishes unconditional adelic realizations and sharpness counterexamples for
conjugate-self-dual endoscopic abelian isobaric base-change packets on $\mathrm{GL}_n(\mathbb{A}_E)$
over CM number fields $E / E^+$:

1. **Unconditional rank-$0$ isobaric base change (`zeroRankIsobaricLift`)**:
   at rank $n = 0$, the empty isobaric sum ($r = 0$, $m = \mathrm{Fin.elim0}$) discharges the full
   five-conjunct existential conclusion of `exists_isobaricBaseChange_of_definiteUnitary`
   for every CM number field $E$, weight $a$, finite prime set $S_0$, and split parameter family
   $\alpha_{\mathrm{split}}$ with zero additional hypotheses.
2. **Rank-$1$ Hecke summands and arbitrary-rank endoscopic abelian isobaric lifts
   (`exists_endoscopicAbelianLift_of_heckeTuple`)**:
   instantiating `AutomorphicForm.heckeGL1Rep` and
   `AutomorphicForm.isUnitaryCuspidalAutomorphicRep_heckeGL1Rep`, any $n$-tuple of unitary Hecke
   characters $\omega_i$ of $E$ equipped with real shifts $\sigma_i$ and unramified Satake units
   $\alpha_{1, i}(w)$ outside $S_E$ obeying conjugate-reciprocal permutation symmetry under
   $\tau_{\mathrm{perm}} \in S_n$ realizes an $n$-summand conjugate-self-dual isobaric
   representation on $\mathbb{C}^n$ whose shifted inverse Satake product factors as the degree-$n$
   packet polynomial $\prod_{i = 0}^{n - 1} (1 - q_w^{-\sigma_i} \alpha_{1, i}(w) X)$.
3. **Unconditional trivial-character endoscopic and Arthur packets at every rank $n \ge 1$ and
   full rank-$1$ base change**:
   `AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter F)` has unramified Satake parameter $1$ at
   every height-one prime $w$ of $\mathcal{O}_F$ ($S_E = \emptyset$), instantiating both the
   tempered trivial packet ($(1 - X)^n$) and Arthur's half-integer staircase packet
   $\boxplus_{i = 0}^{n - 1} |\det|_{\mathbb{A}_E}^{(n - 1)/2 - i}$ unconditionally at every rank
   $n$; at $n = 1$, weight $a$ satisfies `IsRegularAlgebraicCuspidalOfWeight` on `heckeGL1Rep 1`
   if and only if $a = 0$, discharging the full existential conclusion of
   `exists_isobaricBaseChange_of_definiteUnitary` for the rank-$1$ trivial witness.
4. **Hypothesis-sharpness counterexamples**:
   the non-anti-symmetric shift $\sigma = (1, 1)$ fails both summand-wise and full-packet
   conjugate-self-duality on `(1 : HeckeCharacter E)` at every prime of $\mathcal{O}_E$, and
   nonzero weights (both constant $a = 1$ and regular $C$-algebraic CM-type weights) fail
   `IsRegularAlgebraicCuspidalOfWeight` on `heckeGL1Rep 1`.

## Main definitions

- `heckeIsobaricSummandSatakeParam`: canonical total unramified Satake unit function on
  `HeightOneSpectrum (𝓞 F)` attached to a Hecke character $\chi$.
- `endoscopicAbelianLiftArthurShift`: Arthur's half-integer staircase exponent profile
  $\sigma_i = (n - 1)/2 - i$ for the trivial representation of $\mathrm{U}(n)$.

## Main results

- `zeroRankIsobaricLift_unramifiedSatakeInvPoly`, `zeroRankIsobaricLift_isRegularCAlgebraicWeight`,
  `zeroRankIsobaricLift`.
- `heckeIsobaricSummandSatakeParam_coe_of_notMem`,
  `heckeIsobaricSummand_hasUnramifiedSatakeParameter`,
  `heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton`,
  `heckeIsobaricSummand_prod_unramifiedSatakeInvPoly`,
  `heckeIsobaricSummand_unramifiedSatakeInvPoly_eq_iff`,
  `heckeIsobaricSummand_satakeUnit_unique`,
  `exists_endoscopicAbelianLift_of_heckeTuple`,
  `endoscopicAbelianLift_conjPrime_invPoly_eq`.
- `trivialHeckeRegularCuspidal_isUnitaryCuspidal`,
  `trivialHeckeRegularCuspidal_hasUnramifiedSatakeParameter_one`,
  `endoscopicAbelianLiftArthurShift_strictAnti`,
  `endoscopicAbelianLiftArthurShift_rev`,
  `endoscopicAbelianLift_exists_trivialHeckePacket`,
  `endoscopicAbelianLift_exists_temperedTrivialPacket`,
  `endoscopicAbelianLift_exists_arthurTrivialPacket`,
  `trivialHeckeRegularCuspidal_weight_zero`,
  `trivialHeckeRegularCuspidal_iff_weight_eq_zero`,
  `trivialHeckeRegularCuspidal_exists_isobaricBaseChange_one`.
- `endoscopicAbelianLift_not_conjSelfDual_shift_one_one`,
  `trivialHeckeRegularCuspidal_not_weight_one`,
  `trivialHeckeRegularCuspidal_exists_regularWeight_not_cuspidalOfWeight`.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton University Press (1989),
  ISBN 978-1-4008-8240-3, Ch. 3.
- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*, in
  *Automorphic Forms, Shimura Varieties, and $L$-functions*, Vol. I, Perspectives in Mathematics
  **10**, Academic Press (1990), §3.5, 77–159.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, Société
  Mathématique de France (1999), Ch. 3–4.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011),
  ISBN 978-2-85629-304-1, Cor. 5.3.
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), §§11–13.

## Tags

endoscopic packet, abelian base change, Hecke character, isobaric representation, Satake parameter,
definite unitary group, Arthur parameter
-/

public noncomputable section

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

open Complex IsDedekindDomain Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixGroups NumberField nonZeroDivisors

/-! ### 1. Unconditional Rank-$0$ Isobaric Base-Change Realization -/

section ZeroRankIsobaricLift

/-- Every $0$-tuple $\alpha : \mathrm{Fin}\,0 \to \mathbb{C}$ has inverse Satake polynomial equal to
$1 \in \mathbb{C}[X]$. -/
@[simp]
theorem zeroRankIsobaricLift_unramifiedSatakeInvPoly (α : Fin 0 → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly α = 1 := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  simp

/-- At rank $n = 0$, every weight family $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,0 \to
\mathbb{Z}$ vacuously satisfies `IsRegularCAlgebraicWeight`. -/
theorem zeroRankIsobaricLift_isRegularCAlgebraicWeight {E : Type*} [Field E]
    (a : (E →+* ℂ) → Fin 0 → ℤ) :
    IsRegularCAlgebraicWeight a :=
  (isRegularCAlgebraicWeight_iff a).mpr ⟨fun _ i ↦ i.elim0, fun _ k ↦ k.elim0⟩

/-- **Unconditional Rank-$0$ Isobaric Base-Change Theorem**: for every CM number field $E$, every
weight family $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,0 \to \mathbb{Z}$, every finite set $S_0$
of finite places of $E^+$, and every split-place parameter family $\alpha_{\mathrm{split}}$, the
empty isobaric sum ($r = 0$, $m = \mathrm{Fin.elim0}$) satisfies the full existential conclusion of
`AutomorphicForm.exists_isobaricBaseChange_of_definiteUnitary` at $n = 0$. -/
theorem zeroRankIsobaricLift (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (a : (E →+* ℂ) → Fin 0 → ℤ)
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
    (α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
      (w : HeightOneSpectrum (𝓞 E)),
      w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin 0 → ℂˣ) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ : Fin r → ℝ)
      (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm : Equiv.Perm (Fin r)),
      (∑ i : Fin r, m i) = 0 ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω i) (πE i) ∧
        ∀ w ∉ S_E, AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm i) = m i ∧
        σ (τ_perm i) = -σ i ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
        (w : HeightOneSpectrum (𝓞 E))
        (hw : w.asIdeal.LiesOver v.asIdeal)
        (hsplit : w ≠ conjPrime E w)
        (hv : v ∉ S₀),
        w ∉ S_E →
          (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun j ↦ (α_split v w hw hsplit hv j : ℂ))) ∧
      (∀ hr1 : r = 1,
        let i₀ : Fin r := hr1 ▸ (0 : Fin 1)
        let _ := hNorm i₀
        let _ := hInner i₀
        σ i₀ = 0 ∧
        ∃ hmn : m i₀ = 0,
          IsRegularAlgebraicCuspidalOfWeight
            (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩)
            (πE i₀)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Fin.elim0,
    fun i ↦ i.elim0, Fin.elim0, ∅, fun i ↦ i.elim0, Equiv.refl (Fin 0), by simp, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun _ _ _ _ _ _ ↦ ?_, fun hr1 ↦ absurd hr1 Nat.zero_ne_one⟩
  rw [zeroRankIsobaricLift_unramifiedSatakeInvPoly]
  simp

end ZeroRankIsobaricLift

/-! ### 2. Rank-$1$ Hecke Isobaric Summands and Arbitrary-Rank Abelian Endoscopic Lift -/

section AbelianEndoscopicHeckeLift

/-- Canonical total Satake parameter unit on `HeightOneSpectrum (𝓞 F)` attached to a Hecke character
$\chi$: equal to $\chi(\mathfrak{p}_w) \in \mathbb{C}^\times$ at every prime $w$ coprime to
`finiteConductorModulus χ` and $1$ on ramified primes. -/
def heckeIsobaricSummandSatakeParam {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) (w : HeightOneSpectrum (𝓞 F)) : ℂˣ :=
  let _ := Classical.propDecidable ((finiteConductorModulus χ).IsCoprimeTo w.asIdeal)
  if hw : (finiteConductorModulus χ).IsCoprimeTo w.asIdeal then
    χ.idealCharacter ⟨FractionalIdeal.mk0 F
      ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩,
      coe_mk0_mem_idealsPrimeTo hw⟩
  else 1

private lemma isCoprimeTo_of_notMem_finiteConductorSupport {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} {w : HeightOneSpectrum (𝓞 F)}
    (hw : w ∉ (finiteConductorModulus χ).support) :
    (finiteConductorModulus χ).IsCoprimeTo w.asIdeal := by
  rw [Modulus.isCoprimeTo_iff]
  refine ⟨w.ne_bot, fun v hv hdvd ↦ hw ?_⟩
  have heq : w = v := HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd))
  exact heq ▸ hv

/-- Outside `(finiteConductorModulus χ).support`, `heckeIsobaricSummandSatakeParam χ w` coerces to
`(unitaryHeckeWeight χ hχ).1 w.asIdeal`. -/
theorem heckeIsobaricSummandSatakeParam_coe_of_notMem {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {w : HeightOneSpectrum (𝓞 F)}
    (hw : w ∉ (finiteConductorModulus χ).support) :
    (heckeIsobaricSummandSatakeParam χ w : ℂ) = (unitaryHeckeWeight χ hχ).1 w.asIdeal := by
  have hcop := isCoprimeTo_of_notMem_finiteConductorSupport hw
  unfold heckeIsobaricSummandSatakeParam
  rw [dite_eq_left hcop, val_unitaryHeckeWeight,
    heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop]

/-- Outside `(finiteConductorModulus χ).support`, `AutomorphicForm.heckeGL1Rep χ` has unramified
$1$-tuple Satake parameter `fun _ : Fin 1 ↦ heckeIsobaricSummandSatakeParam χ w`. -/
theorem heckeIsobaricSummand_hasUnramifiedSatakeParameter {F : Type*} [Field F] [NumberField F]
    {χ : HeckeCharacter F} (hχ : χ.shift = 0) {w : HeightOneSpectrum (𝓞 F)}
    (hw : w ∉ (finiteConductorModulus χ).support) :
    AutomorphicForm.HasUnramifiedSatakeParameter (AutomorphicForm.heckeGL1Rep χ) w
      (fun _ : Fin 1 ↦ heckeIsobaricSummandSatakeParam χ w) := by
  obtain ⟨αw, hαw_val, hsat⟩ := AutomorphicForm.hasUnramifiedSatakeParameter_heckeGL1Rep hχ hw
  have heq : αw = fun _ : Fin 1 ↦ heckeIsobaricSummandSatakeParam χ w := by
    funext k
    fin_cases k
    exact Units.ext (hαw_val.trans (heckeIsobaricSummandSatakeParam_coe_of_notMem hχ hw).symm)
  rwa [← heq]

/-- Degree-$1$ inverse Satake polynomial formula: `unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z) =
1 - C z * X`. -/
@[simp]
theorem heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton (z : ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z) = 1 - C z * X := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one]

/-- **Abelian Isobaric Satake Factorization**: the product of $n$ rank-$1$ inverse Satake
polynomials $1 - \beta_i X$ equals the single rank-$n$ inverse Satake polynomial
`unramifiedSatakeInvPoly β`. -/
theorem heckeIsobaricSummand_prod_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    (∏ i : Fin n, AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ β i)) =
      AutomorphicForm.unramifiedSatakeInvPoly β := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  exact Finset.prod_congr rfl fun i _ ↦ heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton (β i)

/-- Two $1$-tuples on $\mathrm{Fin}\,1$ have equal `unramifiedSatakeInvPoly` if and only if their
entries coincide. -/
theorem heckeIsobaricSummand_unramifiedSatakeInvPoly_eq_iff {z₁ z₂ : ℂ} :
    AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z₁) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z₂) ↔
      z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 1) h
  rw [heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton,
    heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton] at hc
  have h1 : (1 - C z₁ * X).coeff 1 = -z₁ := by simp [Polynomial.coeff_one]
  have h2 : (1 - C z₂ * X).coeff 1 = -z₂ := by simp [Polynomial.coeff_one]
  rw [h1, h2] at hc
  exact neg_inj.mp hc

/-- **Uniqueness of Rank-$1$ Unramified Satake Units on $\mathbb{C}$**: on any $1$-dimensional
adelic $\mathrm{GL}_1(\mathbb{A}_F)$-representation $\pi$ (such as `heckeGL1Rep χ`), unramified
Satake parameters at a finite place $w$ are uniquely determined. -/
theorem heckeIsobaricSummand_satakeUnit_unique {F : Type*} [Field F] [NumberField F]
    (π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) ℂ)
    (w : HeightOneSpectrum (𝓞 F)) {u₁ u₂ : ℂˣ}
    (h₁ : AutomorphicForm.HasUnramifiedSatakeParameter π w (fun _ : Fin 1 ↦ u₁))
    (h₂ : AutomorphicForm.HasUnramifiedSatakeParameter π w (fun _ : Fin 1 ↦ u₂)) :
    u₁ = u₂ := by
  obtain ⟨x₀, hinv₀, hx₀, heig₀⟩ := (AutomorphicForm.hasUnramifiedSatakeParameter_iff π w _).mp h₁
  have hscalar : ∀ (x : ℂ) (hinv : ∀ k ∈ AutomorphicForm.localHyperspecialSubgroup F 1 w,
        π (AutomorphicForm.glOfAdicCompletion F 1 w k) x = x)
      (ϖ : (w.adicCompletion F)ˣ),
      TauCeti.IsUniformizer (w.adicCompletion F) ϖ →
      ∀ k : Fin 1,
        ∃ hfin : Finite (AutomorphicForm.localHyperspecialSubgroup F 1 w ⧸
            AutomorphicForm.sphericalDoubleCosetStab F 1 w ϖ (k.1 + 1)),
          (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
            (AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion F 1 w)
              x hinv ϖ (k.1 + 1)) =
            (((Ideal.absNorm w.asIdeal : ℂ) ^
              ((((k.1 + 1 : ℕ) : ℝ) * ((1 - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
              MvPolynomial.aeval (fun _ : Fin 1 ↦ (u₁ : ℂ))
                (MvPolynomial.esymm (Fin 1) ℂ (k.1 + 1))) • x := by
    intro x hinv ϖ hϖ k
    obtain ⟨hfin, hsum₀⟩ := heig₀ ϖ hϖ k
    have hx_eq : x = (x * x₀⁻¹) • x₀ := by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
    have hterm : ∀ q : AutomorphicForm.localHyperspecialSubgroup F 1 w ⧸
        AutomorphicForm.sphericalDoubleCosetStab F 1 w ϖ (k.1 + 1),
        AutomorphicForm.sphericalCosetTerm π (AutomorphicForm.glOfAdicCompletion F 1 w)
            x hinv ϖ (k.1 + 1) q =
          (x * x₀⁻¹) • AutomorphicForm.sphericalCosetTerm π
            (AutomorphicForm.glOfAdicCompletion F 1 w) x₀ hinv₀ ϖ (k.1 + 1) q := fun q ↦ by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      rw [AutomorphicForm.sphericalCosetTerm_mk, AutomorphicForm.sphericalCosetTerm_mk,
        ← ContinuousLinearMap.map_smul, ← hx_eq]
    refine ⟨hfin, ?_⟩
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, hsum₀, smul_smul,
      mul_comm (x * x₀⁻¹), ← smul_smul, ← hx_eq]
  have hpoly :=
    AutomorphicForm.unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter π w hscalar h₂
  exact Units.ext (heckeIsobaricSummand_unramifiedSatakeInvPoly_eq_iff.mp hpoly)

/-- **Unconditional Arbitrary-Rank $n$ Abelian / Endoscopic Isobaric Base-Change Realization**
(Rogawski 1990, §§11–13; Arthur–Clozel 1989, Ch. 3; Labesse 2011, Cor. 5.3): for any CM number field
$E$, any rank $n \in \mathbb{N}$, any $n$-tuple of unitary Hecke characters $\omega_i$ of $E$
($(\omega_i).\mathrm{shift} = 0$), real shifts $\sigma_i$, finite prime set $S_E$, unramified Satake
units $\alpha_{1, i}(w)$ outside $S_E$, and permutation $\tau_{\mathrm{perm}} \in S_n$ satisfying
$\sigma(\tau_{\mathrm{perm}}(i)) = -\sigma(i)$ and
$\alpha_1(\tau_{\mathrm{perm}}(i), \bar{w}) = \alpha_1(i, w)^{-1}$ outside $S_E$, the $n$-summand
family $\pi_E(i) = \mathrm{heckeGL1Rep}(\omega_i)$ on $\mathbb{C}$ realizes a conjugate-self-dual
isobaric decomposition of total rank $n$ whose shifted inverse Satake product equals the unified
degree-$n$ endoscopic packet polynomial at every finite prime $w$ of $\mathcal{O}_E$. -/
theorem exists_endoscopicAbelianLift_of_heckeTuple
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (n : ℕ)
    (ω : Fin n → HeckeCharacter E)
    (hω : ∀ i : Fin n, (ω i).shift = 0)
    (σ : Fin n → ℝ)
    (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    (α_1 : Fin n → HeightOneSpectrum (𝓞 E) → ℂˣ)
    (hα_1 : ∀ i : Fin n, ∀ w ∉ S_E,
      AutomorphicForm.HasUnramifiedSatakeParameter (AutomorphicForm.heckeGL1Rep (ω i)) w
        (fun _ : Fin 1 ↦ α_1 i w))
    (τ_perm : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ (τ_perm i) = -σ i)
    (hduality : ∀ i : Fin n, ∀ w ∉ S_E, conjPrime E w ∉ S_E →
      α_1 (τ_perm i) (conjPrime E w) = (α_1 i w)⁻¹) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω' : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ' : Fin r → ℝ)
      (S_E' : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm' : Equiv.Perm (Fin r)),
      (∑ i : Fin r, m i) = n ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω' i) (πE i) ∧
        ∀ w ∉ S_E', AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm' i) = m i ∧
        σ' (τ_perm' i) = -σ' i ∧
        ∀ w ∉ S_E', conjPrime E w ∉ S_E' →
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm' i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ' i : ℂ))) * (α_E i w k : ℂ))) =
          AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_1 i w : ℂ))) := by
  refine ⟨n, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, ω, fun i ↦ AutomorphicForm.heckeGL1Rep (ω i), σ, S_E,
    fun i w _ ↦ α_1 i w, τ_perm, by simp,
    fun i ↦ ⟨AutomorphicForm.isUnitaryCuspidalAutomorphicRep_heckeGL1Rep (hω i), hα_1 i⟩,
    fun i ↦ ⟨rfl, hσ i, fun w hw hcw ↦ by dsimp only; rw [hduality i w hw hcw]⟩,
    fun w ↦ heckeIsobaricSummand_prod_unramifiedSatakeInvPoly _⟩

/-- **Global Conjugate-Prime Reciprocity of the Unified Endoscopic Packet Polynomial**: under the
shift anti-symmetry and conjugate-prime unit reciprocity hypotheses of
`exists_endoscopicAbelianLift_of_heckeTuple`, the degree-$n$ endoscopic packet Satake polynomial at
$\bar{w}$ equals that of the elementwise reciprocal shifted parameter tuple at $w$. -/
theorem endoscopicAbelianLift_conjPrime_invPoly_eq
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (σ : Fin n → ℝ) (S_E : Finset (HeightOneSpectrum (𝓞 E)))
    (α_1 : Fin n → HeightOneSpectrum (𝓞 E) → ℂˣ)
    (τ_perm : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ (τ_perm i) = -σ i)
    (hduality : ∀ i : Fin n, ∀ w ∉ S_E, conjPrime E w ∉ S_E →
      α_1 (τ_perm i) (conjPrime E w) = (α_1 i w)⁻¹)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ S_E)
    (hcw : conjPrime E w ∉ S_E) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun i : Fin n ↦
        ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) *
          (α_1 i (conjPrime E w) : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun i : Fin n ↦
        (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)) * (α_1 i w : ℂ))⁻¹)) := by
  rw [← heckeIsobaricSummand_prod_unramifiedSatakeInvPoly,
    ← heckeIsobaricSummand_prod_unramifiedSatakeInvPoly]
  exact prod_shifted_unramifiedSatakeInvPoly_conjPrime_eq (m := fun _ ↦ 1) σ τ_perm
    (fun i u _ ↦ α_1 i u) w hσ fun i ↦ by rw [hduality i w hw hcw]

end AbelianEndoscopicHeckeLift

/-! ### 3. Trivial-Character Endoscopic and Arthur Packets and Full Rank-$1$ Base Change -/

section TrivialHeckePacketsAndRankOne

/-- Over every number field $F$, `AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter F)` is a unitary
cuspidal automorphic representation of $\mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem trivialHeckeRegularCuspidal_isUnitaryCuspidal (F : Type*) [Field F] [NumberField F] :
    AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (1 : HeckeCharacter F)
      (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter F)) :=
  AutomorphicForm.isUnitaryCuspidalAutomorphicRep_heckeGL1Rep HeckeCharacter.shift_one

/-- **Everywhere-Unramified Satake Parameter of `heckeGL1Rep 1`**: over every number field $F$ and
at **every** height-one prime $w$ of $\mathcal{O}_F$ ($S_E = \emptyset$),
`AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter F)` has unramified Satake parameter
`fun _ : Fin 1 ↦ (1 : ℂˣ)`. -/
theorem trivialHeckeRegularCuspidal_hasUnramifiedSatakeParameter_one
    (F : Type*) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    AutomorphicForm.HasUnramifiedSatakeParameter
      (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter F)) w (fun _ : Fin 1 ↦ (1 : ℂˣ)) := by
  have hndvd : ¬ w.asIdeal ∣ (1 : HeckeCharacter F).finiteConductor := by
    rw [HeckeCharacter.finiteConductor_one]
    exact fun h ↦ w.isPrime.ne_top (top_unique (Ideal.le_of_dvd h))
  have hw_notMem : w ∉ (finiteConductorModulus (1 : HeckeCharacter F)).support := by
    rwa [mem_support_finiteConductorModulus_iff]
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (w.adicCompletion F)
  have hu_val := w.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
  have hparam : heckeIsobaricSummandSatakeParam (1 : HeckeCharacter F) w = 1 := by
    apply Units.ext
    rw [heckeIsobaricSummandSatakeParam_coe_of_notMem HeckeCharacter.shift_one hw_notMem,
      val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_prime _ hndvd u hu_val,
      HeckeCharacter.finiteComponent_one]
    rfl
  simpa only [hparam] using
    heckeIsobaricSummand_hasUnramifiedSatakeParameter HeckeCharacter.shift_one hw_notMem

/-- Arthur's half-integer staircase shift profile $\sigma_i = \frac{n - 1}{2} - i$ ($0 \le i < n$)
for the non-tempered Langlands–Arthur base-change packet of the trivial representation of
$\mathrm{U}(n)$ (Rogawski 1990, §§11–13; Labesse 1999, Ch. 4). -/
@[expose]
def endoscopicAbelianLiftArthurShift (n : ℕ) (i : Fin n) : ℝ :=
  ((n : ℝ) - 1) / 2 - (i.1 : ℝ)

/-- `endoscopicAbelianLiftArthurShift n` is strictly decreasing on `Fin n`. -/
theorem endoscopicAbelianLiftArthurShift_strictAnti (n : ℕ) :
    StrictAnti (endoscopicAbelianLiftArthurShift n) := by
  intro i j hij
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  dsimp only [endoscopicAbelianLiftArthurShift]
  linarith

/-- Reversing indices via `Fin.rev` negates `endoscopicAbelianLiftArthurShift n`. -/
@[simp]
theorem endoscopicAbelianLiftArthurShift_rev (n : ℕ) (i : Fin n) :
    endoscopicAbelianLiftArthurShift n (Fin.rev i) = -endoscopicAbelianLiftArthurShift n i := by
  have hi : i.1 < n := i.2
  have hrev : ((Fin.rev i).1 : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
    rw [Fin.val_rev]
    have hsub : ((n - (i.1 + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (i.1 : ℤ) := by omega
    exact_mod_cast hsub
  dsimp only [endoscopicAbelianLiftArthurShift]
  rw [hrev]
  ring

private def finRevPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

/-- **Unconditional Trivial-Character Endoscopic Packet Instantiation at Every Rank $n$**: for every
CM number field $E$, every rank $n \in \mathbb{N}$, and every shift tuple $\sigma : \mathrm{Fin}\,n
\to \mathbb{R}$ anti-symmetric under $\tau_{\mathrm{perm}} \in S_n$, instantiating
`exists_endoscopicAbelianLift_of_heckeTuple` with $\omega_i = 1$, $S_E = \emptyset$, and
$\alpha_{1, i}(w) = 1$ yields an everywhere-unramified conjugate-self-dual isobaric packet of rank
$n$. -/
theorem endoscopicAbelianLift_exists_trivialHeckePacket
    (E : Type*) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (σ : Fin n → ℝ) (τ_perm : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ (τ_perm i) = -σ i) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω' : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ' : Fin r → ℝ)
      (S_E' : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm' : Equiv.Perm (Fin r)),
      S_E' = ∅ ∧
      (∑ i : Fin r, m i) = n ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω' i) (πE i) ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm' i) = m i ∧
        σ' (τ_perm' i) = -σ' i ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm' i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ' i : ℂ))) * (α_E i w k : ℂ))) =
          AutomorphicForm.unramifiedSatakeInvPoly (fun i ↦
            (Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)))) := by
  refine ⟨n, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ 1,
    fun _ ↦ AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E), σ, ∅, fun _ _ _ ↦ 1, τ_perm,
    rfl, by simp,
    fun _ ↦ ⟨trivialHeckeRegularCuspidal_isUnitaryCuspidal E,
      trivialHeckeRegularCuspidal_hasUnramifiedSatakeParameter_one E⟩,
    fun i ↦ ⟨rfl, hσ i, fun _ ↦ by simp⟩, fun w ↦ ?_⟩
  simpa only [Units.val_one, mul_one] using
    heckeIsobaricSummand_prod_unramifiedSatakeInvPoly
      (fun i : Fin n ↦ (Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)))

/-- **Tempered Trivial-Character Endoscopic Packet at Every Rank $n \ge 1$**: taking $\sigma = 0$
in `endoscopicAbelianLift_exists_trivialHeckePacket` produces an everywhere-unramified $n$-summand
isobaric packet whose inverse Satake polynomial equals $(1 - X)^n$ at every height-one prime $w$ of
$\mathcal{O}_E$. -/
theorem endoscopicAbelianLift_exists_temperedTrivialPacket
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω' : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ' : Fin r → ℝ)
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm' : Equiv.Perm (Fin r)),
      1 ≤ r ∧
      (∑ i : Fin r, m i) = n ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω' i) (πE i) ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm' i) = m i ∧
        σ' (τ_perm' i) = -σ' i ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm' i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ' i : ℂ))) * (α_E i w k : ℂ))) =
          (1 - X : ℂ[X]) ^ n) := by
  obtain ⟨r, m, H, hNorm, hInner, hComp, ω', πE, σ', S_E', α_E, τ_perm', _, hsum, hcusp, hdual,
    hprod⟩ :=
    endoscopicAbelianLift_exists_trivialHeckePacket E n (fun _ ↦ 0) (Equiv.refl (Fin n))
      (fun _ ↦ neg_zero.symm)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    simp at hsum
    omega
  refine ⟨r, m, H, hNorm, hInner, hComp, ω', πE, σ', α_E, τ_perm', hr_pos, hsum, hcusp, hdual,
    fun w ↦ (hprod w).trans ?_⟩
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  simp

/-- **Arthur Staircase Trivial-Representation Lift at Every Rank $n \ge 1$**: taking
`σ = endoscopicAbelianLiftArthurShift n` and reversal $\tau_{\mathrm{perm}} = \mathrm{Fin.rev}$ in
`endoscopicAbelianLift_exists_trivialHeckePacket` realizes the everywhere-unramified
Langlands–Arthur packet $\boxplus_{i = 0}^{n - 1} |\det|_{\mathbb{A}_E}^{(n - 1)/2 - i}$ of the
trivial representation of $\mathrm{U}(n)$. -/
theorem endoscopicAbelianLift_exists_arthurTrivialPacket
    (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω' : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ' : Fin r → ℝ)
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm' : Equiv.Perm (Fin r)),
      1 ≤ r ∧
      (∑ i : Fin r, m i) = n ∧
      StrictAnti σ' ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω' i) (πE i) ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm' i) = m i ∧
        σ' (τ_perm' i) = -σ' i ∧
        ∀ w : HeightOneSpectrum (𝓞 E),
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm' i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ' i : ℂ))) * (α_E i w k : ℂ))) =
          AutomorphicForm.unramifiedSatakeInvPoly (fun i : Fin n ↦
            (Ideal.absNorm w.asIdeal : ℂ) ^ (-(endoscopicAbelianLiftArthurShift n i : ℂ)))) := by
  refine ⟨n, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ 1,
    fun _ ↦ AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E),
    endoscopicAbelianLiftArthurShift n, fun _ _ _ ↦ 1, finRevPerm n, hn, by simp,
    endoscopicAbelianLiftArthurShift_strictAnti n,
    fun _ ↦ ⟨trivialHeckeRegularCuspidal_isUnitaryCuspidal E,
      trivialHeckeRegularCuspidal_hasUnramifiedSatakeParameter_one E⟩,
    fun i ↦ ⟨rfl, endoscopicAbelianLiftArthurShift_rev n i, fun _ ↦ by simp⟩, fun w ↦ ?_⟩
  simpa only [Units.val_one, mul_one] using
    heckeIsobaricSummand_prod_unramifiedSatakeInvPoly
      (fun i : Fin n ↦
        (Ideal.absNorm w.asIdeal : ℂ) ^ (-(endoscopicAbelianLiftArthurShift n i : ℂ)))

/-- **Unconditional Weight-$0$ Archimedean Regularity of `heckeGL1Rep 1`**: over every CM number
field $E$, `AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)` satisfies
`IsRegularAlgebraicCuspidalOfWeight` of weight $a = 0$. -/
theorem trivialHeckeRegularCuspidal_weight_zero
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    IsRegularAlgebraicCuspidalOfWeight
      (fun (_ : E →+* ℂ) (_ : Fin 1) ↦ (0 : ℤ))
      (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)) := by
  have ha0 : IsRegularCAlgebraicWeight
      (fun (_ : E →+* ℂ) (_ : Fin 1) ↦ (0 : ℤ)) :=
    (isRegularCAlgebraicWeight_iff _).mpr
      ⟨fun _ ↦ antitone_const, fun _ _ ↦ by simp⟩
  refine isRegularAlgebraicCuspidalOfWeight_one_of_archChar ha0 fun w g ↦ ?_
  intro ew
  rw [AutomorphicForm.heckeGL1Rep_apply]
  simp

private lemma gl_fin_one_mul_comm {R : Type*} [CommRing R] (a b : GL (Fin 1) R) :
    a * b = b * a := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma weight_at_infinitePlace_eq_zero_of_borel_model
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {a : (E →+* ℂ) → Fin 1 → ℤ} (w : InfinitePlace E)
    (hmodel :
      let ew : w.Completion ≃+* ℂ :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      ∃ (Ww : Submodule ℂ ℂ) (jw : Ww →ₗ[ℂ] (GL (Fin 1) ℂ → ℂ)),
        Dense (Ww : Set ℂ) ∧
        (∀ (g : GL (Fin 1) ℂ) (x : Ww),
          AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
            (AutomorphicForm.glOfCompletion E 1 w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈ Ww) ∧
        Function.Injective jw ∧
        (∀ (x : Ww) (h g : GL (Fin 1) ℂ)
            (hx' : AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
              (AutomorphicForm.glOfCompletion E 1 w
                (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ Ww),
          jw ⟨AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
            (AutomorphicForm.glOfCompletion E 1 w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
            jw x (g * h)) ∧
        ∀ x : Ww,
          Continuous (jw x) ∧
          ∀ (b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ) (g : GL (Fin 1) ℂ),
            jw x (b.1 * g) = (borelWeightChar a w.embedding b : ℂ) * jw x g) :
    a w.embedding = 0 := by
  let ew : w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  obtain ⟨Ww, jw, hdense, hinv, hinj, heq, hborel⟩ := hmodel
  obtain ⟨x₀, hx₀W, hx₀_ne⟩ :=
    hdense.exists_mem_open isOpen_compl_singleton ⟨(1 : ℂ), Set.mem_compl_singleton_iff.mpr
      one_ne_zero⟩
  have hx₀_nz : x₀ ≠ 0 := Set.mem_compl_singleton_iff.mp hx₀_ne
  let x : Ww := ⟨x₀, hx₀W⟩
  have hx_ne : x ≠ 0 := fun h ↦ hx₀_nz (congrArg Subtype.val h)
  have hjx_ne : jw x ≠ 0 := fun h ↦ hx_ne (hinj (h.trans (map_zero jw).symm))
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hjx_ne
  have hchar_one : ∀ b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ,
      (borelWeightChar a w.embedding b : ℂ) = 1 := fun b ↦ by
    have hact : AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
        (AutomorphicForm.glOfCompletion E 1 w
          (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x.1 = x.1 := by
      rw [AutomorphicForm.heckeGL1Rep_apply]; simp
    have hsub : (⟨AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
        (AutomorphicForm.glOfCompletion E 1 w
          (Matrix.GeneralLinearGroup.map ew.symm.toRingHom b.1)) x.1, hinv b.1 x⟩ : Ww) = x :=
      Subtype.ext hact
    have hright := heq x b.1 g₀ (hinv b.1 x)
    rw [hsub, gl_fin_one_mul_comm g₀ b.1, (hborel x).2 b g₀] at hright
    exact mul_right_cancel₀ hg₀ (hright.symm.trans (one_mul (jw x g₀)).symm)
  have htorus : ∀ z : Fin 1 → Circle,
      (∏ k : Fin 1, (z k : ℂ) ^ (-harishChandraDoubledParam a w.embedding k)) =
        ∏ k : Fin 1, (z k : ℂ) ^ (0 : Fin 1 → ℤ) k := fun z ↦ by
    have hb := hchar_one (compactTorusToBorel 1 z)
    rw [borelWeightChar_compactTorusToBorel] at hb
    have hcoe : (((∏ k : Fin 1, Circle.toUnits (z k) ^
        (-harishChandraDoubledParam a w.embedding k) : ℂˣ) : ℂ)) =
        ∏ k : Fin 1, (z k : ℂ) ^ (-harishChandraDoubledParam a w.embedding k) := by
      push_cast; rfl
    rw [hcoe] at hb
    simpa using hb
  have hhc := congrFun (eq_of_forall_circle_prod_zpow_eq htorus) 0
  change -(2 * a w.embedding 0 + (1 : ℤ) - 1 - 2 * 0) = (0 : ℤ) at hhc
  funext k
  fin_cases k
  change a w.embedding 0 = 0
  omega

/-- **Exact Archimedean Weight Classification of `heckeGL1Rep 1`**: over any CM number field $E$,
a rank-$1$ weight $a : (E \to+* \mathbb{C}) \to \mathrm{Fin}\,1 \to \mathbb{Z}$ satisfies
`IsRegularAlgebraicCuspidalOfWeight a (heckeGL1Rep 1)` if and only if $a = 0$. -/
theorem trivialHeckeRegularCuspidal_iff_weight_eq_zero
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) :
    IsRegularAlgebraicCuspidalOfWeight a
        (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)) ↔
      a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha ▸ trivialHeckeRegularCuspidal_weight_zero E⟩
  rw [isRegularAlgebraicCuspidalOfWeight_iff] at h
  obtain ⟨hreg, harch⟩ := h
  funext τ k
  fin_cases k
  let w : InfinitePlace E := InfinitePlace.mk τ
  have hw0 : a w.embedding 0 = 0 :=
    congrFun (weight_at_infinitePlace_eq_zero_of_borel_model w (harch w)) 0
  have hmk : InfinitePlace.mk w.embedding = InfinitePlace.mk τ := InfinitePlace.mk_embedding w
  rcases InfinitePlace.mk_eq_iff.mp hmk with hemb | hconj
  · rw [← hemb]; exact hw0
  · have hsym := ((isRegularCAlgebraicWeight_iff a).mp hreg).2 w.embedding 0
    have hcomp : (starRingEnd ℂ).comp w.embedding = τ :=
      RingHom.ext fun x ↦ RingHom.congr_fun hconj x
    have hrev0 : Fin.rev (0 : Fin 1) = 0 := rfl
    rw [hcomp, hrev0, hw0, add_zero] at hsym
    exact hsym

/-- **Unconditional Full Rank-$1$ Base-Change Realization for the Trivial Witness**: over every CM
number field $E$ and for every finite set $S_0$ of finite places of $E^+$, the single-summand
representation `heckeGL1Rep (1 : HeckeCharacter E)` ($r = 1$, $m_0 = 1$, $\sigma_0 = 0$,
$S_E = \emptyset$) discharges the **entire** five-conjunct existential conclusion of
`AutomorphicForm.exists_isobaricBaseChange_of_definiteUnitary` at rank $n = 1$, weight $a = 0$, and
trivial split Satake parameter $\alpha_{\mathrm{split}} = 1$. -/
theorem trivialHeckeRegularCuspidal_exists_isobaricBaseChange_one
    (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (S₀ : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) :
    let a : (E →+* ℂ) → Fin 1 → ℤ := fun _ _ ↦ 0
    let α_split : ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
        (w : HeightOneSpectrum (𝓞 E)),
        w.asIdeal.LiesOver v.asIdeal → w ≠ conjPrime E w → v ∉ S₀ → Fin 1 → ℂˣ :=
      fun _ _ _ _ _ _ ↦ 1
    ∃ (r : ℕ) (m : Fin r → ℕ)
      (H : Fin r → Type)
      (hNorm : ∀ i, NormedAddCommGroup (H i))
      (hInner : ∀ i, InnerProductSpace ℂ (H i))
      (hComp : ∀ i, CompleteSpace (H i))
      (ω : Fin r → HeckeCharacter E)
      (πE : ∀ i,
        let _ := hNorm i
        let _ := hInner i
        ContRepresentation ℂ (GL (Fin (m i)) (AdeleRing (𝓞 E) E)) (H i))
      (σ : Fin r → ℝ)
      (S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (α_E : ∀ i, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
      (τ_perm : Equiv.Perm (Fin r)),
      (∑ i : Fin r, m i) = 1 ∧
      (∀ i : Fin r,
        let _ := hNorm i
        let _ := hInner i
        let _ := hComp i
        AutomorphicForm.IsUnitaryCuspidalAutomorphicRep (ω i) (πE i) ∧
        ∀ w ∉ S_E, AutomorphicForm.HasUnramifiedSatakeParameter (πE i) w (α_E i w)) ∧
      (∀ i : Fin r,
        m (τ_perm i) = m i ∧
        σ (τ_perm i) = -σ i ∧
        ∀ w ∉ S_E, conjPrime E w ∉ S_E →
          AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) ∧
      (∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
        (w : HeightOneSpectrum (𝓞 E))
        (hw : w.asIdeal.LiesOver v.asIdeal)
        (hsplit : w ≠ conjPrime E w)
        (hv : v ∉ S₀),
        w ∉ S_E →
          (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))) =
            AutomorphicForm.unramifiedSatakeInvPoly
              (fun j ↦ (α_split v w hw hsplit hv j : ℂ))) ∧
      (∀ hr1 : r = 1,
        let i₀ : Fin r := hr1 ▸ (0 : Fin 1)
        let _ := hNorm i₀
        let _ := hInner i₀
        σ i₀ = 0 ∧
        ∃ hmn : m i₀ = 1,
          IsRegularAlgebraicCuspidalOfWeight
            (fun τ k ↦ a τ ⟨k.1, k.2.trans_eq hmn⟩)
            (πE i₀)) := by
  dsimp only
  refine ⟨1, fun _ ↦ 1, fun _ ↦ ℂ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ 1,
    fun _ ↦ AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E), fun _ ↦ 0, ∅, fun _ _ _ ↦ 1,
    Equiv.refl (Fin 1), by simp,
    fun _ ↦ ⟨trivialHeckeRegularCuspidal_isUnitaryCuspidal E,
      fun w _ ↦ trivialHeckeRegularCuspidal_hasUnramifiedSatakeParameter_one E w⟩,
    fun _ ↦ ⟨rfl, neg_zero.symm, fun _ _ _ ↦ by simp⟩,
    fun _ w _ _ _ _ ↦ by rw [Fin.prod_univ_one]; simp,
    fun hr1 ↦ ?_⟩
  have hrfl : hr1 = rfl := Subsingleton.elim hr1 rfl
  subst hrfl
  exact ⟨rfl, rfl, trivialHeckeRegularCuspidal_weight_zero E⟩

end TrivialHeckePacketsAndRankOne

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

section HypothesisSharpness

private lemma nonempty_heightOneSpectrum_ringOfIntegers (E : Type*) [Field E] [NumberField E] :
    Nonempty (HeightOneSpectrum (𝓞 E)) := by
  have hnf : ¬ IsField (𝓞 E) := RingOfIntegers.not_isField E
  have hex : ∃ x : 𝓞 E, x ≠ 0 ∧ ¬ IsUnit x := by
    by_contra! hall
    refine hnf ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hall x hx
    exact ⟨↑u⁻¹, Units.mul_inv u⟩
  obtain ⟨x, hx0, hxu⟩ := hex
  have hne_top : Ideal.span ({x} : Set (𝓞 E)) ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({x} : Set (𝓞 E))) hne_top
  have hne_bot : M ≠ ⊥ := fun hb ↦ hx0 (Ideal.mem_bot.mp (hb ▸ hle (Ideal.subset_span rfl)))
  exact ⟨⟨M, hM_max.isPrime, hne_bot⟩⟩

private lemma two_le_absNorm_prime (E : Type*) [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    2 ≤ Ideal.absNorm w.asIdeal := by
  have _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Nontrivial (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
  rw [Ideal.absNorm_of_ne_bot w.ne_bot, Submodule.cardQuot_apply]
  exact Finite.one_lt_card

private lemma inv_ne_self_of_two_le_nat {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℂ)⁻¹) ≠ (q : ℂ) := by
  intro heq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hmul : (q : ℂ) * (q : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq_pos.ne')
  rw [heq] at hmul
  have hre : (q : ℝ) * (q : ℝ) = 1 := by exact_mod_cast hmul
  nlinarith

/-- **Sharpness of Shift Anti-Symmetry ($\sigma = ![1, 1]$ Counterexample)**: over every CM number
field $E$, `HeightOneSpectrum (𝓞 E)` is nonempty, the constant positive shift tuple
$\sigma = ![1, 1] : \mathrm{Fin}\,2 \to \mathbb{R}$ fails $\sigma(\tau_{\mathrm{perm}}(i)) =
-\sigma(i)$ under every $\tau_{\mathrm{perm}} \in S_2$, and on the trivial-character packet
`(fun _ ↦ heckeGL1Rep (1 : HeckeCharacter E))` ($\alpha_E = 1$) it violates both summand-wise and
full-product shifted Satake conjugate-self-duality between `conjPrime E w` and `w` at every
height-one prime $w$ of $\mathcal{O}_E$. -/
theorem endoscopicAbelianLift_not_conjSelfDual_shift_one_one
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    let σ : Fin 2 → ℝ := ![1, 1]
    Nonempty (HeightOneSpectrum (𝓞 E)) ∧
    (∀ τ_perm : Equiv.Perm (Fin 2), ∃ i : Fin 2, σ (τ_perm i) ≠ -σ i) ∧
    (∀ (w : HeightOneSpectrum (𝓞 E)) (τ_perm : Equiv.Perm (Fin 2)) (i : Fin 2),
      AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^
            (-(σ (τ_perm i) : ℂ))) * (1 : ℂ)) ≠
        AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)) * (1 : ℂ))⁻¹))) ∧
    (∀ w : HeightOneSpectrum (𝓞 E),
      (∏ i : Fin 2, AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) *
            (1 : ℂ))) ≠
        (∏ i : Fin 2, AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)) * (1 : ℂ))⁻¹)))) := by
  intro σ
  have hσ_val : ∀ k : Fin 2, σ k = 1 := fun k ↦ by fin_cases k <;> rfl
  refine ⟨nonempty_heightOneSpectrum_ringOfIntegers E, fun τ_perm ↦ ⟨0, ?_⟩,
    fun w τ_perm i heq ↦ ?_, fun w heq ↦ ?_⟩
  · rw [hσ_val (τ_perm 0), hσ_val 0]; norm_num
  · have hlhs : (fun _ : Fin 1 ↦
        ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^
          (-(σ (τ_perm i) : ℂ))) * (1 : ℂ)) =
        fun _ ↦ (Ideal.absNorm w.asIdeal : ℂ)⁻¹ := by
      ext _
      rw [absNorm_conjPrime E w, hσ_val (τ_perm i)]
      simp [Complex.cpow_neg_one]
    have hrhs : (fun _ : Fin 1 ↦
        (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ)) * (1 : ℂ))⁻¹)) =
        fun _ ↦ (Ideal.absNorm w.asIdeal : ℂ) := by
      ext _
      rw [hσ_val i]
      simp [Complex.cpow_neg_one]
    rw [hlhs, hrhs, heckeIsobaricSummand_unramifiedSatakeInvPoly_eq_iff] at heq
    exact inv_ne_self_of_two_le_nat (two_le_absNorm_prime E w) heq
  · set q : ℕ := Ideal.absNorm w.asIdeal
    have hq2 : 2 ≤ q := two_le_absNorm_prime E w
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
    have hlhs_f : ∀ i : Fin 2,
        AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) * (1 : ℂ)) =
          1 - C ((q : ℂ)⁻¹) * X := fun i ↦ by
      rw [heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton, absNorm_conjPrime E w, hσ_val i]
      simp [Complex.cpow_neg_one, q]
    have hrhs_f : ∀ i : Fin 2,
        AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦
          (((q : ℂ) ^ (-(σ i : ℂ)) * (1 : ℂ))⁻¹)) =
          1 - C (q : ℂ) * X := fun i ↦ by
      rw [heckeIsobaricSummand_unramifiedSatakeInvPoly_singleton, hσ_val i]
      simp [Complex.cpow_neg_one]
    have heval := congrArg (Polynomial.eval ((q : ℂ)⁻¹)) heq
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hlhs_f 0, hlhs_f 1, hrhs_f 0, hrhs_f 1] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, mul_inv_cancel₀ hq_ne, sub_self, mul_zero] at heval
    have hfac0 : 1 - (q : ℂ)⁻¹ * (q : ℂ)⁻¹ = 0 :=
      (mul_eq_zero.mp heval).elim id id
    have hsq1 : (q : ℂ) * (q : ℂ) = 1 := by
      have hm := congrArg (fun z : ℂ ↦ (q : ℂ) * ((q : ℂ) * z)) hfac0
      simp only [mul_zero, mul_sub, mul_one] at hm
      have hcancel : (q : ℂ) * ((q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹)) = 1 := by
        field_simp [hq_ne]
      rw [hcancel] at hm
      exact sub_eq_zero.mp hm
    have hre : (q : ℝ) * (q : ℝ) = 1 := by exact_mod_cast hsq1
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    nlinarith

/-- **Sharpness of Zero Weight ($a = 1$ Counterexample on `heckeGL1Rep 1`)**: over every CM number
field $E$, the nonzero constant weight $a = 1$ fails
`IsRegularAlgebraicCuspidalOfWeight` on `heckeGL1Rep (1 : HeckeCharacter E)` (and,
moreover, at every infinite place $w$ of $E$, `heckeGL1Rep 1` admits no dense injective equivariant
embedding into the Borel principal series of weight $a = 1$). -/
theorem trivialHeckeRegularCuspidal_not_weight_one
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    let a₁ : (E →+* ℂ) → Fin 1 → ℤ := fun _ _ ↦ 1
    ¬ IsRegularAlgebraicCuspidalOfWeight a₁
        (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)) ∧
    ∀ w : InfinitePlace E,
      let ew : w.Completion ≃+* ℂ :=
        InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
      ¬ ∃ (Ww : Submodule ℂ ℂ) (jw : Ww →ₗ[ℂ] (GL (Fin 1) ℂ → ℂ)),
        Dense (Ww : Set ℂ) ∧
        (∀ (g : GL (Fin 1) ℂ) (x : Ww),
          AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
            (AutomorphicForm.glOfCompletion E 1 w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom g)) x.1 ∈ Ww) ∧
        Function.Injective jw ∧
        (∀ (x : Ww) (h g : GL (Fin 1) ℂ)
            (hx' : AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
              (AutomorphicForm.glOfCompletion E 1 w
                (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1 ∈ Ww),
          jw ⟨AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)
            (AutomorphicForm.glOfCompletion E 1 w
              (Matrix.GeneralLinearGroup.map ew.symm.toRingHom h)) x.1, hx'⟩ g =
            jw x (g * h)) ∧
        ∀ x : Ww,
          Continuous (jw x) ∧
          ∀ (b : AutomorphicForm.blockParabolicSubgroup ⟨1, id⟩ ℂ) (g : GL (Fin 1) ℂ),
            jw x (b.1 * g) = (borelWeightChar a₁ w.embedding b : ℂ) * jw x g := by
  intro a₁
  refine ⟨fun hreg ↦ ?_, fun w hmodel ↦ ?_⟩
  · have hzero := (trivialHeckeRegularCuspidal_iff_weight_eq_zero a₁).mp hreg
    let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
    exact one_ne_zero (congrFun (congrFun hzero w₀.embedding) 0)
  · have hw0 := weight_at_infinitePlace_eq_zero_of_borel_model w hmodel
    exact one_ne_zero (congrFun hw0 0)

/-- **Sharpness of Archimedean Borel Matching Among Regular $C$-Algebraic Weights**: over every CM
number field $E$, there exists a nonzero rank-$1$ weight $a : (E \to+* \mathbb{C}) \to
\mathrm{Fin}\,1 \to \mathbb{Z}$ that satisfies `IsRegularCAlgebraicWeight a` yet
fails `IsRegularAlgebraicCuspidalOfWeight a (heckeGL1Rep 1)`. -/
theorem trivialHeckeRegularCuspidal_exists_regularWeight_not_cuspidalOfWeight
    (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    ∃ a : (E →+* ℂ) → Fin 1 → ℤ,
      IsRegularCAlgebraicWeight a ∧
      a ≠ 0 ∧
      ¬ IsRegularAlgebraicCuspidalOfWeight a
          (AutomorphicForm.heckeGL1Rep (1 : HeckeCharacter E)) := by
  classical
  let w₀ : InfinitePlace E := Classical.arbitrary (InfinitePlace E)
  let τ₀ : E →+* ℂ := w₀.embedding
  let τ₀_bar : E →+* ℂ := (starRingEnd ℂ).comp τ₀
  have hne_conj : τ₀_bar ≠ τ₀ := by
    have hcplx : w₀.IsComplex := IsTotallyComplex.isComplex w₀
    rw [InfinitePlace.isComplex_iff] at hcplx
    intro heq
    refine hcplx (isSelfAdjoint_iff.mpr (RingHom.ext fun x ↦ ?_))
    exact RingHom.congr_fun heq x
  let a : (E →+* ℂ) → Fin 1 → ℤ :=
    fun τ _ ↦ if τ = τ₀ then 1 else if τ = τ₀_bar then -1 else 0
  have hconj_inv : ∀ τ : E →+* ℂ, (starRingEnd ℂ).comp ((starRingEnd ℂ).comp τ) = τ :=
    fun τ ↦ RingHom.ext fun x ↦ Complex.conj_conj (τ x)
  have ha_reg : IsRegularCAlgebraicWeight a := by
    rw [isRegularCAlgebraicWeight_iff]
    refine ⟨fun _ i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun τ k ↦ ?_⟩
    fin_cases k
    by_cases h1 : τ = τ₀
    · subst h1
      have hbar_ne : (starRingEnd ℂ).comp τ₀ ≠ τ₀ := hne_conj
      simp [a, τ₀_bar, hbar_ne]
    · by_cases h2 : τ = τ₀_bar
      · subst h2
        have hbar_eq : (starRingEnd ℂ).comp τ₀_bar = τ₀ := hconj_inv τ₀
        simp [a, h1, hbar_eq]
      · have hbar1 : (starRingEnd ℂ).comp τ ≠ τ₀ := fun h ↦ by
          have := congrArg (starRingEnd ℂ).comp h
          rw [hconj_inv] at this
          exact h2 this
        have hbar2 : (starRingEnd ℂ).comp τ ≠ τ₀_bar := fun h ↦ by
          have := congrArg (starRingEnd ℂ).comp h
          rw [hconj_inv, hconj_inv] at this
          exact h1 this
        simp [a, h1, h2, hbar1, hbar2]
  have ha_nz : a ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 τ₀) 0
    simp [a] at hval
  refine ⟨a, ha_reg, ha_nz, fun hcusp ↦ ha_nz ?_⟩
  exact (trivialHeckeRegularCuspidal_iff_weight_eq_zero a).mp hcusp

end HypothesisSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
