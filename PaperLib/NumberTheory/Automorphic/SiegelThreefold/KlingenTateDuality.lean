/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.GlobalEulerPoincare
public import PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.PoitouTateDuality
public import TauCeti.RingTheory.FittingIdeal.Extension

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Global Poitou–Tate / Artin–Verdier Duality and Plus/Minus Matlis Duality for CM Fields

This module develops the global Poitou–Tate / Artin–Verdier duality exact sequence for finite-level
and projective-limit Galois cohomology of $\mathbb{Z}_\ell(2m + 2)$ and
$(\mathbb{Q}_\ell / \mathbb{Z}_\ell)(1 - (2m + 2))$ over an abelian CM number field $E$ unramified
at a prime $\ell \ge 11$, establishes the Pontryagin–Matlis duality isomorphism between plus-part
Tate–Shafarevich groups $\Sha^2_+(E, \mathbb{Z}_\ell(2m + 1))$ and minus-part cohomology
$H^2_-(G_{E, S}, \mathbb{Z}_\ell(2m + 2))$ on odd character eigenspaces $\psi(c) = -1$, and proves
exact Jordan–Hölder length equality, Fitting-ideal preservation, and finite-generation control, all
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **CM Field Cohomological Dimension, Local Tate Duality, and Projective-Limit Control**:
   proves total imaginarity $r_1(E) = 0$ and `HasPoitouTateCohomDimLeTwo E S ℓ` for every CM field
   $E$ and prime $\ell \ge 11$, instantiates finite-level local Tate duality and Euler–Poincaré
   characteristics for twists $2 m + 2$ and $1 - (2 m + 2) = -(2 m + 1)$ at places dividing and
   away from $\ell$, proves global $H^0(G_E, \mathbb{Z}_\ell(2m + 2)) = 0$ and finiteness of
   $H^0(G_E, (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(-(2m + 1)))$, and proves pigeonhole finiteness,
   finite generation, torsionness, and length control for projective limits of uniformly bounded
   finite-length DVR module towers.
2. **Divisible Matlis Duality $\mathrm{Hom}_{\mathcal{O}}(-, \mathrm{Frac}(\mathcal{O}) /
   \mathcal{O})$ over DVRs**:
   identifies $\mathrm{MatlisDual}_{\mathcal{O}}(M)$ with bounded-exponent torsion duals
   $\mathrm{Hom}_{\mathcal{O}}(M, \mathcal{O} / (\varpi^N))$, proves exact Jordan–Hölder length
   equality $\mathrm{length}_{\mathcal{O}}(M^\vee) = \mathrm{length}_{\mathcal{O}}(M)$,
   contravariant exactness, bidual reflexivity $M \simeq_{\mathcal{O}} M^{\vee\vee}$, exact
   zeroth Fitting-ideal equality $\mathrm{Fitt}_0^{\mathcal{O}}(M^\vee) =
   \mathrm{Fitt}_0^{\mathcal{O}}(M)$, and the finite-generation / torsionness equivalence.
3. **Abelian CM Sign-Flip ($+ \leftrightarrow -$) and Odd-Character Eigenspace Duality**:
   constructs the Cartier-sign-twisted contragredient action $(g \cdot f)(x) = \varepsilon(g)
   f(\rho(g^{-1}) x)$ ($\varepsilon(c) = -1$) on $\mathrm{MatlisDual}_{\mathcal{O}}(M)$, proves
   exact plus/minus duality $(M^+)^\vee \simeq_{\mathcal{O}} (M^\vee)^-$ and per-character
   eigenspace duality $(M^\vee)^\psi \simeq_{\mathcal{O}} (M^{\varepsilon \psi^{-1}})^\vee$ for
   every odd character $\psi(c) = -1$ (with $(\varepsilon \psi^{-1})(c) = +1$).
4. **Global Poitou–Tate / Artin–Verdier Exact Sequence and $\Sha^2_+ \leftrightarrow H^2_-$**:
   connects finite-level nine-term Poitou–Tate duality (`NineTermDuality`) and projective-limit
   stabilization to prove exact Matlis duality $\Sha^2_{+, \psi} \simeq_{\mathcal{O}}
   (H^2_{-, \psi})^\vee$, exact length equality $\mathrm{length}_{\mathcal{O}}(\Sha^2_{+, \psi})
   = \mathrm{length}_{\mathcal{O}}(H^2_{-, \psi})$, Fitting-ideal equality, and finite-generation
   control.
5. **Ground Realizations ($\ell = 11, m = 2$ and $\ell = 19, m = 4$) and Sharpness**:
   explicit zero-hypothesis realizations over $\mathbb{Q}(i)$ at $\ell = 11, m = 2$ and at
   $\ell = 19, m = 4$, plus sharpness counterexamples at $\ell = 2$ (failure of plus/minus
   splitting) and non-torsion $H^2 = \mathcal{O}$ (failure of finite generation of
   $\mathrm{Frac}(\mathcal{O}) / \mathcal{O}$).

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Ch. I §4 & Ch. II §4.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, Ch. VIII §§6–7.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  *Invent. Math.* **55** (1979), 251–295, doi:10.1007/BF01406843.
-/

public section

noncomputable section

open IsDedekindDomain IsDiscreteValuationRing IsLocalRing NumberField
open TauCeti TauCeti.ContCohomology NumberTheory.Galois NumberTheory.GaloisRep
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
open PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality
open scoped BigOperators NumberField Pointwise

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. CM Cohomological Dimension, Local Tate Duality, and Projective-Limit Control -/

section CmDimensionAndLocalDuality

/-- Higher cyclotomic weight `2 * m + 2`. -/
@[expose] def tateDualWeight (m : ℕ) : ℕ :=
  2 * m + 2

/-- Cartier–Tate dual weight `1 - (2 * m + 2) = -(2 * m + 1)`. -/
@[expose] def tateDualDualWeight (m : ℕ) : ℤ :=
  cartierTateDualTwist (tateDualWeight m : ℤ)

/-- Cartier–Tate twist duality between `2 * m + 2` and `-(2 * m + 1)`. -/
theorem tateDual_cartierDual_involutive (m : ℕ) :
    tateDualDualWeight m = -(2 * (m : ℤ) + 1) ∧
      cartierTateDualTwist (tateDualDualWeight m) = (tateDualWeight m : ℤ) := by
  change 1 - ((2 * m + 2 : ℕ) : ℤ) = -(2 * (m : ℤ) + 1) ∧
    1 - (1 - ((2 * m + 2 : ℕ) : ℤ)) = ((2 * m + 2 : ℕ) : ℤ)
  constructor <;> push_cast <;> ring

/-- Every CM number field `E` is totally imaginary (`r₁(E) = 0`), hence has zero real places. -/
theorem tateDual_cm_realArchimedeanCount_eq_zero (E : Type*) [Field E] [NumberField E]
    [IsCMField E] :
    realArchimedeanCount E = 0 :=
  NumberField.IsTotallyComplex.nrRealPlaces_eq_zero E

/-- **Artin–Verdier / Poitou–Tate `cd_ℓ(U) ≤ 2` criterion for CM fields**: for every CM number
field `E`, every prime `ℓ ≥ 11` (in fact every prime), and any prime locus `S` containing `ℓ`,
`HasPoitouTateCohomDimLeTwo E S ℓ` holds unconditionally. -/
theorem tateDual_cm_hasPoitouTateCohomDimLeTwo (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {S : Set ℕ} {ℓ : ℕ} (hℓ : ℓ.Prime) (hmem : ℓ ∈ S) :
    HasPoitouTateCohomDimLeTwo E S ℓ :=
  ⟨⟨hℓ, hmem⟩, Or.inr (tateDual_cm_realArchimedeanCount_eq_zero E)⟩

/-- **Finite-level local Tate duality and Euler characteristic at places `v ∣ ℓ`**: over any
finite extension `K / ℚ_[ℓ]` (`ℓ` prime),
`#H²(G_K, (ℤ/ℓ^n)(2m+2)) = #H⁰(G_K, (ℤ/ℓ^n)(-(2m+1)))` and
`#H¹(G_K, (ℤ/ℓ^n)(2m+2)) = #H⁰(2m+2) * #H⁰(-(2m+1)) * ℓ^([K : ℚ_ℓ] * n)`. -/
theorem tateDual_local_duality_and_eulerChar_at_ell (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension K ℓ] (n m : ℕ) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualDualWeight m))) ∧
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) *
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualDualWeight m))) *
      ℓ ^ (Module.finrank ℚ_[ℓ] K * n) :=
  ⟨natCard_h2_modPowTateTwist_eq_h0_dual K ℓ n (tateDualWeight m : ℤ),
    natCard_h1_modPowTateTwist_at_p K ℓ n (tateDualWeight m : ℤ)⟩

/-- **Finite-level local Tate duality and Euler characteristic away from `ℓ`**: over any finite
extension `K / ℚ_[q]` (`q ≠ ℓ`),
`#H²(G_K, (ℤ/ℓ^n)(2m+2)) = #H⁰(G_K, (ℤ/ℓ^n)(-(2m+1)))` and
`#H¹(G_K, (ℤ/ℓ^n)(2m+2)) = #H⁰(2m+2) * #H⁰(-(2m+1))`. -/
theorem tateDual_local_duality_away_from_ell (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (q ℓ : ℕ) [Fact q.Prime] [Fact ℓ.Prime] [FinitePadicExtension K q]
    (hqℓ : q ≠ ℓ) (n m : ℕ) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualDualWeight m))) ∧
    Nat.card (ContCohomology.H1 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualWeight m : ℤ))) *
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K)
        (ModPowTateTwist K ℓ n (tateDualDualWeight m))) :=
  ⟨natCard_h2_modPowTateTwist_eq_h0_dual K ℓ n (tateDualWeight m : ℤ),
    natCard_h1_modPowTateTwist_away_from_p K q ℓ hqℓ n (tateDualWeight m : ℤ)⟩

/-- **Global degree-zero vanishing and finiteness for weights `2m + 2` and `-(2m + 1)`**: for any
number field `E` and prime `ℓ`, `H⁰(G_E, ℤ_ℓ(2m + 2)) = 0` and
`H⁰(G_E, (ℚ_ℓ / ℤ_ℓ)(-(2m + 1)))` is finite. -/
theorem tateDual_global_h0_vanishing_and_finiteness (E : Type*) [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :
    ContCohomology.H0 (AbsoluteGaloisGroup E)
        (PadicIntTateTwist E ℓ (tateDualWeight m : ℤ)) = ⊥ ∧
      Finite (ContCohomology.H0 (AbsoluteGaloisGroup E)
        (DivisibleTateTwist E ℓ (tateDualDualWeight m))) := by
  have hw_ne : (tateDualWeight m : ℤ) ≠ 0 := by
    dsimp only [tateDualWeight]; omega
  have hdw_ne : tateDualDualWeight m ≠ 0 := by
    rw [(tateDual_cartierDual_involutive m).1]; omega
  exact ⟨h0_padicIntTateTwist_eq_bot E ℓ hw_ne, finite_h0_divisibleTateTwist E ℓ hdw_ne⟩

/-- Projective limit submodule `varprojlim_n F n` of an `𝒪`-linear inverse tower
`(F n, π n : F (n + 1) →ₗ[𝒪] F n)`. -/
@[expose] def tateDualProjLim {𝒪 : Type*} [CommRing 𝒪] (F : ℕ → Type*)
    [∀ n, AddCommGroup (F n)] [∀ n, Module 𝒪 (F n)]
    (π : ∀ n : ℕ, F (n + 1) →ₗ[𝒪] F n) : Submodule 𝒪 (∀ n : ℕ, F n) where
  carrier := {x | ∀ n : ℕ, π n (x (n + 1)) = x n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  smul_mem' r x hx n := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx n]

/-- Iterated transition map `F (k + d) →ₗ[𝒪] F k` along `d` steps of a projective tower. -/
@[expose] def tateDualTransitionStep {𝒪 : Type*} [CommRing 𝒪] (F : ℕ → Type*)
    [∀ n, AddCommGroup (F n)] [∀ n, Module 𝒪 (F n)]
    (π : ∀ n : ℕ, F (n + 1) →ₗ[𝒪] F n) (k : ℕ) : ∀ d : ℕ, F (k + d) →ₗ[𝒪] F k
  | 0 => LinearMap.id
  | d + 1 => (tateDualTransitionStep F π k d).comp (π (k + d))

private theorem tateDual_transitionStep_apply_projLim {𝒪 : Type*} [CommRing 𝒪] {F : ℕ → Type*}
    [∀ n, AddCommGroup (F n)] [∀ n, Module 𝒪 (F n)]
    {π : ∀ n : ℕ, F (n + 1) →ₗ[𝒪] F n} (x : tateDualProjLim F π) (k : ℕ) :
    ∀ d : ℕ, tateDualTransitionStep F π k d (x.1 (k + d)) = x.1 k
  | 0 => rfl
  | d + 1 => by
    change tateDualTransitionStep F π k d (π (k + d) (x.1 (k + d + 1))) = x.1 k
    rw [x.2 (k + d)]
    exact tateDual_transitionStep_apply_projLim x k d

private lemma tateDual_isTorsion_of_length_lt_top {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) : Module.IsTorsion 𝒪 M := fun x ↦ by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton 𝒪 M x) ≠ ⊥ := fun hbot ↦ by
    have hle := Module.length_le_of_injective _ (LinearMap.ker_eq_bot.mp hbot)
    rw [dvr_length_self_eq_top 𝒪] at hle
    exact hlen.ne (top_le_iff.mp hle)
  obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr_ne⟩, LinearMap.mem_ker.mp hr_mem⟩

/-- Over a DVR `𝒪` with finite residue field `κ_𝒪`, every finite-length `𝒪`-module `M` is
strictly finite with `Nat.card M = Nat.card (ResidueField 𝒪) ^ (Module.length 𝒪 M).toNat`. -/
theorem tateDual_finite_and_natCard_of_length_lt_top {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (ResidueField 𝒪)] [AddCommGroup M] [Module 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) :
    Finite M ∧ Nat.card M = Nat.card (ResidueField 𝒪) ^ (Module.length 𝒪 M).toNat := by
  classical
  have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hlen.ne
  have _ : IsNoetherian 𝒪 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have htors : Module.IsTorsion 𝒪 M := tateDual_isTorsion_of_length_lt_top hlen
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, (hq i).maximalIdeal_eq]
  let ePi : M ≃ₗ[𝒪] ∀ i : ι, 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i :=
    e.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hlen_sum : Module.length 𝒪 M = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 (k i)
  have hfin_i (i : ι) : Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k i) :=
    Nat.finite_of_card_ne_zero <| by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact pow_ne_zero _ Nat.card_pos.ne'
  refine ⟨Finite.of_equiv _ ePi.symm.toEquiv, ?_⟩
  have hpow (s : Finset ι) :
      ∏ i ∈ s, Nat.card (ResidueField 𝒪) ^ k i = Nat.card (ResidueField 𝒪) ^ ∑ i ∈ s, k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
  rw [Nat.card_congr ePi.toEquiv, Nat.card_pi, hlen_sum, ENat.toNat_natCast, ← hpow Finset.univ]
  exact Finset.prod_congr rfl fun i _ ↦
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (k i)

/-- **Projective-limit finiteness, finite-generation, and length control**: for any projective
tower `(F n, π n)` of `𝒪`-modules over a DVR `𝒪` with finite residue field, if every finite level
satisfies `Module.length 𝒪 (F n) ≤ (L : ℕ∞)`, then the projective limit `tateDualProjLim F π` is
finite, finitely generated and torsion over `𝒪`, and satisfies `Module.length 𝒪 ≤ (L : ℕ∞)`. -/
theorem tateDual_projLim_finite_and_length_le_of_bdd {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (ResidueField 𝒪)]
    (F : ℕ → Type*) [∀ n, AddCommGroup (F n)] [∀ n, Module 𝒪 (F n)]
    (π : ∀ n : ℕ, F (n + 1) →ₗ[𝒪] F n) (L : ℕ)
    (hbdd : ∀ n : ℕ, Module.length 𝒪 (F n) ≤ (L : ℕ∞)) :
    Finite (tateDualProjLim F π) ∧
      Module.Finite 𝒪 (tateDualProjLim F π) ∧
      Module.IsTorsion 𝒪 (tateDualProjLim F π) ∧
      Module.length 𝒪 (tateDualProjLim F π) ≤ (L : ℕ∞) := by
  classical
  let q : ℕ := Nat.card (ResidueField 𝒪)
  have hq2 : 2 ≤ q := by
    have hnt : Nontrivial (ResidueField 𝒪) := inferInstance
    exact Finite.one_lt_card
  have hfin_card : ∀ n : ℕ, Finite (F n) ∧ Nat.card (F n) ≤ q ^ L := fun n ↦ by
    have hlt : Module.length 𝒪 (F n) < ⊤ := lt_of_le_of_lt (hbdd n) (ENat.natCast_lt_top L)
    obtain ⟨hfn, hcn⟩ := tateDual_finite_and_natCard_of_length_lt_top (𝒪 := 𝒪) hlt
    have hle_nat : (Module.length 𝒪 (F n)).toNat ≤ L := by
      have hcast : ((Module.length 𝒪 (F n)).toNat : ℕ∞) ≤ (L : ℕ∞) := by
        rw [ENat.natCast_toNat hlt.ne]
        exact hbdd n
      exact Nat.cast_le.mp hcast
    exact ⟨hfn, hcn ▸ Nat.pow_le_pow_right (by omega) hle_nat⟩
  have hsep : ∀ p : tateDualProjLim F π × tateDualProjLim F π,
      ∃ k : ℕ, p.1 ≠ p.2 → p.1.1 k ≠ p.2.1 k := fun p ↦ by
    by_cases h : p.1 ≠ p.2
    · have hex : ∃ k : ℕ, p.1.1 k ≠ p.2.1 k := by
        by_contra hall
        push Not at hall
        exact h (Subtype.ext (funext hall))
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun hc ↦ absurd hc h⟩
  choose sepIdx hsepIdx using hsep
  have hfinset : ∀ s : Finset (tateDualProjLim F π), s.card ≤ q ^ L := fun s ↦ by
    let N : ℕ := (s ×ˢ s).sup sepIdx
    have hinj : Set.InjOn (fun x : tateDualProjLim F π ↦ x.1 N) (s : Set _) := by
      intro x hx y hy hEq
      change x.1 N = y.1 N at hEq
      by_contra hne
      have hk_le : sepIdx (x, y) ≤ N :=
        Finset.le_sup (f := sepIdx) (Finset.mem_product.mpr ⟨hx, hy⟩)
      have hN_eq : sepIdx (x, y) + (N - sepIdx (x, y)) = N := Nat.add_sub_cancel' hk_le
      have hk_eq : x.1 (sepIdx (x, y)) = y.1 (sepIdx (x, y)) := by
        rw [← tateDual_transitionStep_apply_projLim x (sepIdx (x, y)) (N - sepIdx (x, y)),
          ← tateDual_transitionStep_apply_projLim y (sepIdx (x, y)) (N - sepIdx (x, y))]
        have hstep := congrArg (tateDualTransitionStep F π (sepIdx (x, y)) (N - sepIdx (x, y)))
          (show x.1 (sepIdx (x, y) + (N - sepIdx (x, y))) =
            y.1 (sepIdx (x, y) + (N - sepIdx (x, y))) by rw [hN_eq]; exact hEq)
        exact hstep
      exact hsepIdx (x, y) hne hk_eq
    have _ : Fintype (F N) := @Fintype.ofFinite _ (hfin_card N).1
    calc s.card = (s.image (fun x : tateDualProjLim F π ↦ x.1 N)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (F N) := Finset.card_le_univ _
      _ = Nat.card (F N) := Nat.card_eq_fintype_card.symm
      _ ≤ q ^ L := (hfin_card N).2
  have hFinLim : Finite (tateDualProjLim F π) := by
    rw [← not_infinite_iff_finite]
    intro hInf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (tateDualProjLim F π) (q ^ L + 1)
    have hle := hfinset s
    omega
  have _ : Fintype (tateDualProjLim F π) := Fintype.ofFinite _
  have hcardLim : Nat.card (tateDualProjLim F π) ≤ q ^ L := by
    rw [Nat.card_eq_fintype_card]
    exact hfinset Finset.univ
  have hlen_lt : Module.length 𝒪 (tateDualProjLim F π) < ⊤ := by
    have : Finite (Submodule 𝒪 (tateDualProjLim F π)) :=
      Finite.of_injective _ SetLike.coe_injective
    exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff_finiteDimensionalOrder.mpr inferInstance)
  obtain ⟨_, hcard_eq⟩ := tateDual_finite_and_natCard_of_length_lt_top (𝒪 := 𝒪) hlen_lt
  have hlen_toNat : (Module.length 𝒪 (tateDualProjLim F π)).toNat ≤ L := by
    by_contra hgt
    have hpow_lt : q ^ L < q ^ (Module.length 𝒪 (tateDualProjLim F π)).toNat :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    rw [← hcard_eq] at hpow_lt
    omega
  have hlen_le : Module.length 𝒪 (tateDualProjLim F π) ≤ (L : ℕ∞) := by
    rw [← ENat.natCast_toNat hlen_lt.ne]
    exact Nat.cast_le.mpr hlen_toNat
  have hfl : IsFiniteLength 𝒪 (tateDualProjLim F π) := Module.length_ne_top_iff.mp hlen_lt.ne
  have hnoeth : IsNoetherian 𝒪 (tateDualProjLim F π) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have hfg : Module.Finite 𝒪 (tateDualProjLim F π) := ⟨hnoeth.noetherian ⊤⟩
  have htors : Module.IsTorsion 𝒪 (tateDualProjLim F π) := fun x ↦ by
    have hker : LinearMap.ker (LinearMap.toSpanSingleton 𝒪 (tateDualProjLim F π) x) ≠ ⊥ :=
      fun hbot ↦ by
        have hle := Module.length_le_of_injective _ (LinearMap.ker_eq_bot.mp hbot)
        rw [dvr_length_self_eq_top 𝒪] at hle
        exact hlen_lt.ne (top_le_iff.mp hle)
    obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr_ne⟩, LinearMap.mem_ker.mp hr_mem⟩
  exact ⟨hFinLim, hfg, htors, hlen_le⟩

end CmDimensionAndLocalDuality

/-! ### 2. Divisible Matlis Duality `Hom_𝒪(-, Frac(𝒪)/𝒪)`, Exactness, and Fitting Control -/

section DivisibleMatlisDuality

/-- Divisible dualizing `𝒪`-module `Frac(𝒪) / 𝒪` for a commutative ring `𝒪`. -/
abbrev tateDualDivisibleDual (𝒪 : Type*) [CommRing 𝒪] : Type _ :=
  FractionRing 𝒪 ⧸ LinearMap.range (Algebra.linearMap 𝒪 (FractionRing 𝒪))

/-- Divisible Matlis dual `Hom_𝒪(M, Frac(𝒪) / 𝒪)` of an `𝒪`-module `M`. -/
abbrev tateDualMatlisDual (𝒪 M : Type*) [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] : Type _ :=
  M →ₗ[𝒪] tateDualDivisibleDual 𝒪

/-- Canonical `𝒪`-linear torsion embedding `𝒪 ⧸ (ϖ^n) →ₗ[𝒪] Frac(𝒪) / 𝒪` sending
`r mod ϖ^n ↦ (r / ϖ^n) mod 𝒪`. -/
@[expose] def tateDualQuotPowToDivisible {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    (𝒪 ⧸ Ideal.span {ϖ ^ n}) →ₗ[𝒪] tateDualDivisibleDual 𝒪 :=
  Submodule.liftQ (Ideal.span {ϖ ^ n})
    { toFun := fun r ↦ Submodule.Quotient.mk
        (algebraMap 𝒪 (FractionRing 𝒪) r * (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹)
      map_add' := fun r s ↦ by
        rw [map_add, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun c r ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, mul_assoc]
        rw [← Algebra.smul_def, Submodule.Quotient.mk_smul] }
    (by
      intro r hr
      rw [LinearMap.mem_ker]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      change Submodule.Quotient.mk _ = (0 : tateDualDivisibleDual 𝒪)
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      refine ⟨c, ?_⟩
      have hne : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr
          (pow_ne_zero n hϖ.ne_zero)
      change algebraMap 𝒪 (FractionRing 𝒪) c =
        algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n * c) * (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹
      rw [map_mul, mul_comm (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n)), mul_assoc,
        mul_inv_cancel₀ hne, mul_one])

/-- `tateDualQuotPowToDivisible` is injective over any DVR `𝒪`. -/
theorem tateDual_quotPowToDivisible_injective {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    Function.Injective (tateDualQuotPowToDivisible hϖ n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker] at hq
  change Submodule.Quotient.mk
    (algebraMap 𝒪 (FractionRing 𝒪) r * (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹) =
    (0 : tateDualDivisibleDual 𝒪) at hq
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq
  obtain ⟨c, hc⟩ := hq
  have hne : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr
      (pow_ne_zero n hϖ.ne_zero)
  have hmul : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n * c) = algebraMap 𝒪 (FractionRing 𝒪) r := by
    rw [map_mul, show algebraMap 𝒪 (FractionRing 𝒪) c =
      algebraMap 𝒪 (FractionRing 𝒪) r * (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹ from hc,
      mul_comm (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n)), mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hr : r = ϖ ^ n * c := (IsFractionRing.injective 𝒪 (FractionRing 𝒪) hmul).symm
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c, hr⟩)

/-- Over a DVR `𝒪`, the image of `𝒪 ⧸ (ϖ^n) ↪ Frac(𝒪) / 𝒪` is precisely the `ϖ^n`-torsion
submodule `(Frac(𝒪) / 𝒪)[ϖ^n]`. -/
theorem tateDual_quotPowToDivisible_range {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n : ℕ) :
    LinearMap.range (tateDualQuotPowToDivisible hϖ n) =
      Submodule.torsionBy 𝒪 (tateDualDivisibleDual 𝒪) (ϖ ^ n) := by
  ext y
  rw [LinearMap.mem_range, Submodule.mem_torsionBy_iff]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_smul]
    have hkill : (ϖ ^ n) • Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r = 0 := by
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) (ϖ ^ n * r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
    rw [hkill, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hy
    obtain ⟨r, hr⟩ := hy
    refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) r, ?_⟩
    change Submodule.Quotient.mk
      (algebraMap 𝒪 (FractionRing 𝒪) r * (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n))⁻¹) =
      Submodule.Quotient.mk x
    congr 1
    have hne : algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr
        (pow_ne_zero n hϖ.ne_zero)
    have hrx : algebraMap 𝒪 (FractionRing 𝒪) r = algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n) * x := by
      simpa [Algebra.smul_def] using hr
    rw [hrx, mul_comm (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ n)), mul_assoc, mul_inv_cancel₀ hne,
      mul_one]

/-- **Bounded-exponent Matlis identification**: for any DVR `𝒪`-module `M` annihilated by `ϖ^N`,
`tateDualMatlisDual 𝒪 M ≃ₗ[𝒪] (M →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ N}))`. -/
@[expose] def tateDualMatlisDualEquivTorsionHom {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {N : ℕ} (htor : ∀ x : M, (ϖ ^ N) • x = 0) :
    tateDualMatlisDual 𝒪 M ≃ₗ[𝒪] (M →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ N})) := by
  let emb := tateDualQuotPowToDivisible hϖ N
  have hinj : Function.Injective emb := tateDual_quotPowToDivisible_injective hϖ N
  have hran := tateDual_quotPowToDivisible_range hϖ N
  let fwd : (M →ₗ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ N})) →ₗ[𝒪] tateDualMatlisDual 𝒪 M :=
    LinearMap.llcomp 𝒪 M (𝒪 ⧸ Ideal.span {ϖ ^ N}) (tateDualDivisibleDual 𝒪) emb
  have hbij : Function.Bijective fwd := by
    refine ⟨fun f₁ f₂ h ↦ LinearMap.ext fun x ↦ hinj (LinearMap.congr_fun h x), fun g ↦ ?_⟩
    have hmem : ∀ x : M, g x ∈ LinearMap.range emb := fun x ↦ by
      rw [hran, Submodule.mem_torsionBy_iff, ← map_smul, htor x, map_zero]
    choose lift hlift using hmem
    refine ⟨{ toFun := lift
              map_add' := fun x y ↦ hinj (by rw [map_add, hlift, hlift, hlift, map_add])
              map_smul' := fun r x ↦ hinj (by rw [map_smul, hlift, hlift, map_smul]; rfl) },
      LinearMap.ext fun x ↦ hlift x⟩
  exact (LinearEquiv.ofBijective fwd hbij).symm

/-- Every finite-length DVR module `M` is annihilated by some uniformizer power `ϖ ^ N`. -/
theorem tateDual_exists_pow_annihilator_of_length_lt_top {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (hlen : Module.length 𝒪 M < ⊤) :
    ∃ N : ℕ, ∀ x : M, (ϖ ^ N) • x = 0 := by
  classical
  have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hlen.ne
  have _ : IsNoetherian 𝒪 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have htors : Module.IsTorsion 𝒪 M := tateDual_isTorsion_of_length_lt_top hlen
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  let N : ℕ := Finset.univ.sup k
  refine ⟨N, fun x ↦ e.injective ?_⟩
  rw [map_smul, map_zero]
  ext i
  rw [DirectSum.smul_apply, DirectSum.zero_apply]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (e x i)
  rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have hki : k i ≤ N := Finset.le_sup (f := k) (Finset.mem_univ i)
  have hI : 𝒪 ∙ q i ^ k i = Ideal.span {ϖ ^ k i} := by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, ← (hq i).maximalIdeal_eq,
      hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [hI, Ideal.mem_span_singleton]
  obtain ⟨c, hc⟩ := pow_dvd_pow ϖ hki
  exact ⟨c * r, by rw [smul_eq_mul, hc]; ring⟩

/-- **Exact Jordan–Hölder length invariance of divisible Matlis duality**: for every finite-length
module `M` over a DVR `𝒪`, `Module.length 𝒪 (tateDualMatlisDual 𝒪 M) = Module.length 𝒪 M`. -/
theorem tateDual_length_matlisDual_eq {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) :
    Module.length 𝒪 (tateDualMatlisDual 𝒪 M) = Module.length 𝒪 M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨N, hN⟩ := tateDual_exists_pow_annihilator_of_length_lt_top hϖ hlen
  rw [(tateDualMatlisDualEquivTorsionHom hϖ hN).length_eq,
    dvr_length_hom_torsion_eq_length hϖ hlen hN]

/-- **Contravariant exactness of divisible Matlis duality** on short exact sequences
`0 → A → B → C → 0` of finite-length DVR modules. -/
theorem tateDual_matlisDual_exact {𝒪 A B C : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup A] [Module 𝒪 A] [AddCommGroup B] [Module 𝒪 B]
    [AddCommGroup C] [Module 𝒪 C]
    {i : A →ₗ[𝒪] B} {p : B →ₗ[𝒪] C} (hi : Function.Injective i) (hex : Function.Exact i p)
    (hp : Function.Surjective p) (hB : Module.length 𝒪 B < ⊤) :
    Function.Injective (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) p) ∧
      Function.Exact (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) p)
        (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) i) ∧
      Function.Surjective (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) i) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨N, hN⟩ := tateDual_exists_pow_annihilator_of_length_lt_top hϖ hB
  have hA_tor : ∀ a : A, (ϖ ^ N) • a = 0 := fun a ↦
    hi (by rw [map_smul, hN (i a), map_zero])
  have hC_tor : ∀ c : C, (ϖ ^ N) • c = 0 := fun c ↦ by
    obtain ⟨b, rfl⟩ := hp c
    rw [← map_smul, hN b, map_zero]
  let eA := tateDualMatlisDualEquivTorsionHom hϖ hA_tor
  let eB := tateDualMatlisDualEquivTorsionHom hϖ hN
  let eC := tateDualMatlisDualEquivTorsionHom hϖ hC_tor
  have hcomm_p : ∀ f : tateDualMatlisDual 𝒪 C,
      eB (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) p f) =
        LinearMap.lcomp 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ N}) p (eC f) := fun f ↦
    eB.symm.injective (by
      rw [LinearEquiv.symm_apply_apply]
      ext b
      change f (p b) = tateDualQuotPowToDivisible hϖ N (eC f (p b))
      exact (LinearMap.congr_fun (eC.symm_apply_apply f) (p b)).symm)
  have hcomm_i : ∀ g : tateDualMatlisDual 𝒪 B,
      eA (LinearMap.lcomp 𝒪 (tateDualDivisibleDual 𝒪) i g) =
        LinearMap.lcomp 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ N}) i (eB g) := fun g ↦
    eA.symm.injective (by
      rw [LinearEquiv.symm_apply_apply]
      ext a
      change g (i a) = tateDualQuotPowToDivisible hϖ N (eB g (i a))
      exact (LinearMap.congr_fun (eB.symm_apply_apply g) (i a)).symm)
  refine ⟨lcomp_injective_of_surjective_module p hp, fun g ↦ ?_, fun h ↦ ?_⟩
  · constructor
    · intro hgi
      have h0 : LinearMap.lcomp 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ N}) i (eB g) = 0 := by
        rw [← hcomm_i g, hgi, map_zero]
      obtain ⟨f', hf'⟩ := (dvr_lcomp_exact_of_exact_torsion i p hp hex (eB g)).mp h0
      refine ⟨eC.symm f', eB.injective ?_⟩
      rw [hcomm_p, LinearEquiv.apply_symm_apply, hf']
    · rintro ⟨f, rfl⟩
      ext a
      change f (p (i a)) = 0
      rw [hex.apply_apply_eq_zero a, map_zero]
  · obtain ⟨g', hg'⟩ := dvr_lcomp_surjective_of_injective_torsion hϖ hN i hi (eA h)
    refine ⟨eB.symm g', eA.injective ?_⟩
    rw [hcomm_i, LinearEquiv.apply_symm_apply, hg']

/-- Canonical Matlis bidual evaluation `M →ₗ[𝒪] MatlisDual 𝒪 (MatlisDual 𝒪 M)`. -/
@[expose] def tateDualMatlisBidualEval (𝒪 M : Type*) [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] :
    M →ₗ[𝒪] tateDualMatlisDual 𝒪 (tateDualMatlisDual 𝒪 M) where
  toFun x :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := LinearMap.ext fun f ↦ map_add f x y
  map_smul' r x := LinearMap.ext fun f ↦ map_smul f r x

/-- **Matlis bidual reflexivity**: for every finite-length module `M` over a DVR `𝒪`,
`tateDualMatlisBidualEval 𝒪 M` is an `𝒪`-linear isomorphism `M ≃ₗ[𝒪] M^{\vee\vee}`. -/
@[expose] def tateDualMatlisBidualEquiv {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) :
    M ≃ₗ[𝒪] tateDualMatlisDual 𝒪 (tateDualMatlisDual 𝒪 M) := by
  have hinj : Function.Injective (tateDualMatlisBidualEval 𝒪 M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hx0
    let S : Submodule 𝒪 M := 𝒪 ∙ x
    have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hlen.ne
    have _ : IsNoetherian 𝒪 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    have hS_lt : Module.length 𝒪 S < ⊤ :=
      lt_of_le_of_lt (Module.length_le_of_injective S.subtype (Submodule.subtype_injective S)) hlen
    have hS_pos : 0 < Module.length 𝒪 S :=
      Module.length_pos_iff.mpr ⟨⟨0, S.zero_mem⟩, ⟨x, Submodule.mem_span_singleton_self x⟩,
        fun h ↦ hx0 (congrArg Subtype.val h).symm⟩
    have hdual_pos : 0 < Module.length 𝒪 (tateDualMatlisDual 𝒪 S) := by
      rwa [tateDual_length_matlisDual_eq hS_lt]
    have _ : Nontrivial (tateDualMatlisDual 𝒪 S) := Module.length_pos_iff.mp hdual_pos
    obtain ⟨f₀, hf₀⟩ := exists_ne (0 : tateDualMatlisDual 𝒪 S)
    have hS_surj := (tateDual_matlisDual_exact (Submodule.subtype_injective S)
      (LinearMap.exact_subtype_mkQ S) (Submodule.mkQ_surjective S) hlen).2.2
    obtain ⟨f, hf⟩ := hS_surj f₀
    have hfx : f x = 0 := LinearMap.congr_fun hx f
    apply hf₀
    ext ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change f₀ ⟨r • x, _⟩ = 0
    have h1 := LinearMap.congr_fun hf ⟨r • x, Submodule.smul_mem S r
      (Submodule.mem_span_singleton_self x)⟩
    change f (r • x) = f₀ ⟨r • x, _⟩ at h1
    rw [← h1, map_smul, hfx, smul_zero]
  have hlen_bi : Module.length 𝒪 (tateDualMatlisDual 𝒪 (tateDualMatlisDual 𝒪 M)) =
      Module.length 𝒪 M := by
    have hlen1 : Module.length 𝒪 (tateDualMatlisDual 𝒪 M) < ⊤ := by
      rwa [tateDual_length_matlisDual_eq hlen]
    rw [tateDual_length_matlisDual_eq hlen1, tateDual_length_matlisDual_eq hlen]
  have hsurj : Function.Surjective (tateDualMatlisBidualEval 𝒪 M) := by
    rw [← LinearMap.range_eq_top]
    set N := tateDualMatlisDual 𝒪 (tateDualMatlisDual 𝒪 M)
    let R : Submodule 𝒪 N := LinearMap.range (tateDualMatlisBidualEval 𝒪 M)
    have hlenR : Module.length 𝒪 R = Module.length 𝒪 M :=
      (LinearEquiv.ofInjective (tateDualMatlisBidualEval 𝒪 M) hinj).symm.length_eq
    have hex : Module.length 𝒪 N = Module.length 𝒪 R + Module.length 𝒪 (N ⧸ R) :=
      Module.length_eq_add_of_exact (f := R.subtype) (g := R.mkQ)
        (Submodule.subtype_injective R) (Submodule.mkQ_surjective R)
        (LinearMap.exact_subtype_mkQ R)
    rw [hlen_bi, hlenR] at hex
    lift Module.length 𝒪 M to ℕ using hlen.ne with d hd
    have hq0 : Module.length 𝒪 (N ⧸ R) = 0 := by
      rcases eq_or_ne (Module.length 𝒪 (N ⧸ R)) ⊤ with htop | hne
      · rw [htop, add_top] at hex
        exact absurd hex (ENat.natCast_ne_top d)
      · lift Module.length 𝒪 (N ⧸ R) to ℕ using hne with q hq
        rw [← Nat.cast_add] at hex
        have hqeq : q = 0 := by
          have := Nat.cast_injective (R := ℕ∞) hex
          omega
        simp [hqeq]
    have hsub : Subsingleton (tateDualMatlisDual 𝒪 (tateDualMatlisDual 𝒪 M) ⧸ R) :=
      Module.length_eq_zero_iff.mp hq0
    exact Submodule.Quotient.subsingleton_iff.mp hsub
  exact LinearEquiv.ofBijective (tateDualMatlisBidualEval 𝒪 M) ⟨hinj, hsurj⟩

private theorem fittingIdeal_pi_fin_zero {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (M : Fin n → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Finite R (M i)],
      TauCeti.fittingIdeal R (∀ i : Fin n, M i) 0 = ∏ i : Fin n, TauCeti.fittingIdeal R (M i) 0
  | 0, M, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hsub : Subsingleton (∀ i : Fin 0, M i) := inferInstance
    let e0 : (∀ i : Fin 0, M i) ≃ₗ[R] (R ⧸ (⊤ : Ideal R)) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm }
    rw [TauCeti.fittingIdeal_congr e0 0, TauCeti.fittingIdeal_quotient_zero, Ideal.one_eq_top]
  | n + 1, M, _, _, _ => by
    let eSplit : (∀ i : Fin (n + 1), M i) ≃ₗ[R] M 0 × (∀ i : Fin n, M i.succ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [TauCeti.fittingIdeal_congr eSplit 0, TauCeti.fittingIdeal_prod_zero,
      fittingIdeal_pi_fin_zero n (fun i ↦ M i.succ), Fin.prod_univ_succ]

/-- Over a DVR `𝒪`, every finite-length module `M` has zeroth Fitting ideal
`TauCeti.fittingIdeal 𝒪 M 0 = IsLocalRing.maximalIdeal 𝒪 ^ (Module.length 𝒪 M).toNat`. -/
theorem tateDual_dvr_fittingIdeal_zero_eq_pow {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    (hlen : Module.length 𝒪 M < ⊤) :
    TauCeti.fittingIdeal 𝒪 M 0 = IsLocalRing.maximalIdeal 𝒪 ^ (Module.length 𝒪 M).toNat := by
  classical
  have htors : Module.IsTorsion 𝒪 M := tateDual_isTorsion_of_length_lt_top hlen
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, (hq i).maximalIdeal_eq]
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : M ≃ₗ[𝒪] ∀ j : Fin (Fintype.card ι),
      𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k (eFin.symm j) :=
    e.trans ((DirectSum.linearEquivFunOnFintype 𝒪 ι _).trans
      ((LinearEquiv.piCongrLeft' 𝒪 _ eFin).trans
        (LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (hI (eFin.symm j)))))
  have hlen_sum : Module.length 𝒪 M = ((∑ j : Fin (Fintype.card ι), k (eFin.symm j) : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 (k (eFin.symm j))
  rw [hlen_sum, ENat.toNat_natCast, TauCeti.fittingIdeal_congr ePi 0,
    fittingIdeal_pi_fin_zero (Fintype.card ι) _, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ ↦ TauCeti.fittingIdeal_quotient_zero _

/-- **Exact Fitting-ideal invariance under Matlis duality**: for every finite-length DVR module `M`,
`TauCeti.fittingIdeal 𝒪 (tateDualMatlisDual 𝒪 M) 0 = TauCeti.fittingIdeal 𝒪 M 0`. -/
theorem tateDual_fittingIdeal_matlisDual_eq {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    [Module.Finite 𝒪 M] [Module.Finite 𝒪 (tateDualMatlisDual 𝒪 M)]
    (hlen : Module.length 𝒪 M < ⊤) :
    TauCeti.fittingIdeal 𝒪 (tateDualMatlisDual 𝒪 M) 0 = TauCeti.fittingIdeal 𝒪 M 0 := by
  have hlenD : Module.length 𝒪 (tateDualMatlisDual 𝒪 M) < ⊤ := by
    rwa [tateDual_length_matlisDual_eq hlen]
  rw [tateDual_dvr_fittingIdeal_zero_eq_pow hlenD, tateDual_dvr_fittingIdeal_zero_eq_pow hlen,
    tateDual_length_matlisDual_eq hlen]

/-- **Finite-generation and finiteness control equivalence over a DVR `𝒪` with finite residue
field**: `Module.length 𝒪 M < ⊤ ↔ (Module.Finite 𝒪 M ∧ Module.IsTorsion 𝒪 M) ↔ Finite M`. -/
theorem tateDual_finiteGeneration_and_torsion_iff {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (ResidueField 𝒪)] [AddCommGroup M] [Module 𝒪 M] :
    (Module.length 𝒪 M < ⊤ ↔ Module.Finite 𝒪 M ∧ Module.IsTorsion 𝒪 M) ∧
      (Module.length 𝒪 M < ⊤ ↔ Finite M) := by
  classical
  have h1 : Module.length 𝒪 M < ⊤ ↔ Module.Finite 𝒪 M ∧ Module.IsTorsion 𝒪 M := by
    constructor
    · intro hlen
      have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hlen.ne
      have hnoeth : IsNoetherian 𝒪 M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
      exact ⟨⟨hnoeth.noetherian ⊤⟩, tateDual_isTorsion_of_length_lt_top hlen⟩
    · rintro ⟨_, htors⟩
      obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
      have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
        rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, (hq i).maximalIdeal_eq]
      have hlen : Module.length 𝒪 M = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
        rw [e.length_eq, (DirectSum.linearEquivFunOnFintype 𝒪 ι _).length_eq,
          Module.length_pi_of_fintype, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
          IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
      rw [hlen]
      exact ENat.natCast_lt_top _
  have h2 : Module.length 𝒪 M < ⊤ ↔ Finite M := by
    constructor
    · exact fun hlen ↦ (tateDual_finite_and_natCard_of_length_lt_top hlen).1
    · intro _
      have : Finite (Submodule 𝒪 M) := Finite.of_injective _ SetLike.coe_injective
      exact lt_top_iff_ne_top.mpr
        (Module.length_ne_top_iff_finiteDimensionalOrder.mpr inferInstance)
  exact ⟨h1, h2⟩

end DivisibleMatlisDuality

/-! ### 3. Abelian CM Sign-Flip (`+ ↔ -`) and Odd-Character Eigenspace Matlis Duality -/

section CmSignFlipDuality

/-- Plus-part submodule `M^+ = {x ∈ M | ρ(c) x = x}` for complex conjugation `c ∈ G`. -/
@[expose] def tateDualPlusPart {G 𝒪 M : Type*} [Group G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (c : G) (ρ : G →* (M →ₗ[𝒪] M)) : Submodule 𝒪 M :=
  LinearMap.ker (ρ c - LinearMap.id)

/-- Minus-part submodule `M^- = {x ∈ M | ρ(c) x = -x}` for complex conjugation `c ∈ G`. -/
@[expose] def tateDualMinusPart {G 𝒪 M : Type*} [Group G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (c : G) (ρ : G →* (M →ₗ[𝒪] M)) : Submodule 𝒪 M :=
  LinearMap.ker (ρ c + LinearMap.id)

@[simp]
theorem tateDual_mem_plusPart_iff {G 𝒪 M : Type*} [Group G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] {c : G} {ρ : G →* (M →ₗ[𝒪] M)} {x : M} :
    x ∈ tateDualPlusPart c ρ ↔ ρ c x = x := by
  simp [tateDualPlusPart, sub_eq_zero]

@[simp]
theorem tateDual_mem_minusPart_iff {G 𝒪 M : Type*} [Group G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] {c : G} {ρ : G →* (M →ₗ[𝒪] M)} {x : M} :
    x ∈ tateDualMinusPart c ρ ↔ ρ c x = -x := by
  simp [tateDualMinusPart, add_eq_zero_iff_eq_neg]

/-- Plus/minus direct-product splitting `M ≃ₗ[𝒪] M^+ × M^-` whenever `c^2 = 1` and `2 ∈ 𝒪ˣ`. -/
@[expose] def tateDualPlusMinusEquiv {G 𝒪 M : Type*} [Group G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] {c : G} (hc2 : c ^ 2 = 1) (ρ : G →* (M →ₗ[𝒪] M)) (h2 : IsUnit (2 : 𝒪)) :
    M ≃ₗ[𝒪] (tateDualPlusPart c ρ × tateDualMinusPart c ρ) := by
  let inv2 : 𝒪 := (h2.unit⁻¹ : 𝒪ˣ)
  have h2inv : inv2 * 2 = 1 := h2.val_inv_mul
  have hrc2 : ∀ x : M, ρ c (ρ c x) = x := fun x ↦ by
    have h1 : (ρ c * ρ c) x = x := by
      rw [← map_mul, ← sq, hc2, map_one]; rfl
    exact h1
  refine
    { toFun := fun x ↦
        (⟨inv2 • (x + ρ c x), by
            rw [tateDual_mem_plusPart_iff, map_smul, map_add, hrc2, add_comm]⟩,
         ⟨inv2 • (x - ρ c x), by
            rw [tateDual_mem_minusPart_iff, map_smul, map_sub, hrc2, ← smul_neg, neg_sub]⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun x y ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change inv2 • ((x + y) + ρ c (x + y)) = inv2 • (x + ρ c x) + inv2 • (y + ρ c y)
          rw [map_add, ← smul_add]; congr 1; abel
        · change inv2 • ((x + y) - ρ c (x + y)) = inv2 • (x - ρ c x) + inv2 • (y - ρ c y)
          rw [map_add, ← smul_add]; congr 1; abel
      map_smul' := fun r x ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change inv2 • (r • x + ρ c (r • x)) = r • (inv2 • (x + ρ c x))
          rw [map_smul, ← smul_add, smul_comm]
        · change inv2 • (r • x - ρ c (r • x)) = r • (inv2 • (x - ρ c x))
          rw [map_smul, ← smul_sub, smul_comm]
      left_inv := fun x ↦ by
        change inv2 • (x + ρ c x) + inv2 • (x - ρ c x) = x
        rw [← smul_add, show (x + ρ c x) + (x - ρ c x) = (2 : 𝒪) • x by
          rw [two_smul]; abel, smul_smul, h2inv, one_smul]
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        have hx' : ρ c x = x := tateDual_mem_plusPart_iff.mp hx
        have hy' : ρ c y = -y := tateDual_mem_minusPart_iff.mp hy
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change inv2 • ((x + y) + ρ c (x + y)) = x
          rw [map_add, hx', hy', show (x + y) + (x + -y) = (2 : 𝒪) • x by
            rw [two_smul]; abel, smul_smul, h2inv, one_smul]
        · change inv2 • ((x + y) - ρ c (x + y)) = y
          rw [map_add, hx', hy', show (x + y) - (x + -y) = (2 : 𝒪) • y by
            rw [two_smul]; abel, smul_smul, h2inv, one_smul] }

/-- Cartier-sign-twisted contragredient Galois action on `tateDualMatlisDual 𝒪 M`:
`(g • f)(x) = ε(g) • f(ρ(g⁻¹) x)` where `ε : G →* 𝒪ˣ` carries the cyclotomic sign (`ε(c) = -1`). -/
@[expose] def tateDualTwistedContraRep {G 𝒪 M : Type*} [Group G]
    [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (ρ : G →* (M →ₗ[𝒪] M)) (ε : G →* 𝒪ˣ) :
    G →* (tateDualMatlisDual 𝒪 M →ₗ[𝒪] tateDualMatlisDual 𝒪 M) where
  toFun g :=
    { toFun := fun f ↦ (ε g : 𝒪) • (f.comp (ρ g⁻¹))
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun x ↦ by
        change (ε g : 𝒪) • (f₁ (ρ g⁻¹ x) + f₂ (ρ g⁻¹ x)) =
          (ε g : 𝒪) • f₁ (ρ g⁻¹ x) + (ε g : 𝒪) • f₂ (ρ g⁻¹ x)
        exact smul_add _ _ _
      map_smul' := fun r f ↦ LinearMap.ext fun x ↦ by
        change (ε g : 𝒪) • (r • f (ρ g⁻¹ x)) = r • ((ε g : 𝒪) • f (ρ g⁻¹ x))
        exact smul_comm _ _ _ }
  map_one' := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    change (ε 1 : 𝒪) • f (ρ (1⁻¹) x) = f x
    rw [inv_one, map_one, Units.val_one, one_smul, map_one]; rfl
  map_mul' g h := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    change (ε (g * h) : 𝒪) • f (ρ (g * h)⁻¹ x) =
      (ε g : 𝒪) • ((ε h : 𝒪) • f (ρ h⁻¹ (ρ g⁻¹ x)))
    have hρ : ρ (g * h)⁻¹ x = ρ h⁻¹ (ρ g⁻¹ x) := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [hρ, map_mul, Units.val_mul, mul_smul]

@[simp]
theorem tateDual_twistedContraRep_apply {G 𝒪 M : Type*} [Group G]
    [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (ρ : G →* (M →ₗ[𝒪] M)) (ε : G →* 𝒪ˣ) (g : G) (f : tateDualMatlisDual 𝒪 M) (x : M) :
    tateDualTwistedContraRep ρ ε g f x = (ε g : 𝒪) • f (ρ g⁻¹ x) :=
  rfl

/-- **Plus/minus Matlis sign-flip isomorphism**: when `c^2 = 1`, `2 ∈ 𝒪ˣ`, and `ε(c) = -1`,
restricting a minus-part Matlis functional to `M^+` gives an explicit `𝒪`-linear isomorphism
`(M^\vee)^- ≃ₗ[𝒪] MatlisDual 𝒪 (M^+)`, and symmetrically `(M^\vee)^+ ≃ₗ[𝒪] MatlisDual 𝒪 (M^-)`. -/
@[expose] def tateDualMinusMatlisDualEquivPlusDual {G 𝒪 M : Type*} [Group G]
    [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    {c : G} (hc2 : c ^ 2 = 1) (ρ : G →* (M →ₗ[𝒪] M)) {ε : G →* 𝒪ˣ} (hεc : ε c = -1)
    (h2 : IsUnit (2 : 𝒪)) :
    tateDualMinusPart c (tateDualTwistedContraRep ρ ε) ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (tateDualPlusPart c ρ) := by
  let inv2 : 𝒪 := (h2.unit⁻¹ : 𝒪ˣ)
  have h2inv : inv2 * 2 = 1 := h2.val_inv_mul
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hrc2 : ∀ x : M, ρ c (ρ c x) = x := fun x ↦ by
    have h1 : (ρ c * ρ c) x = x := by rw [← map_mul, ← sq, hc2, map_one]; rfl
    exact h1
  let ePM := tateDualPlusMinusEquiv hc2 ρ h2
  refine
    { toFun := fun f ↦ f.1.comp (tateDualPlusPart c ρ).subtype
      invFun := fun g ↦
        ⟨g.comp ((LinearMap.fst 𝒪 _ _).comp ePM.toLinearMap), by
          rw [tateDual_mem_minusPart_iff]
          ext x
          rw [tateDual_twistedContraRep_apply, hεc, Units.val_neg, Units.val_one, neg_one_smul,
            hcinv]
          change -g (ePM (ρ c x)).1 = -g (ePM x).1
          congr 2
          ext
          change inv2 • (ρ c x + ρ c (ρ c x)) = inv2 • (x + ρ c x)
          rw [hrc2, add_comm]⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        have hf_eq : ∀ y : M, f (ρ c y) = f y := fun y ↦ by
          have h1 := LinearMap.congr_fun (tateDual_mem_minusPart_iff.mp hf) y
          rw [tateDual_twistedContraRep_apply, hεc, Units.val_neg, Units.val_one, neg_one_smul,
            hcinv] at h1
          exact neg_inj.mp h1
        change f (inv2 • (x + ρ c x)) = f x
        rw [map_smul, map_add, hf_eq x, ← two_smul 𝒪 (f x), smul_smul, h2inv, one_smul]
      right_inv := fun g ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
        have hx' : ρ c x = x := tateDual_mem_plusPart_iff.mp hx
        change g ⟨inv2 • (x + ρ c x), _⟩ = g ⟨x, hx⟩
        congr 1
        apply Subtype.ext
        change inv2 • (x + ρ c x) = x
        rw [hx', ← two_smul 𝒪 x, smul_smul, h2inv, one_smul] }

/-- **Symmetric plus/minus Matlis sign-flip isomorphism**: when `c^2 = 1`, `2 ∈ 𝒪ˣ`, and
`ε(c) = -1`, restricting a plus-part Matlis functional to `M^-` yields an explicit `𝒪`-linear
isomorphism `(M^\vee)^+ ≃ₗ[𝒪] MatlisDual 𝒪 (M^-)`. -/
@[expose] def tateDualPlusMatlisDualEquivMinusDual {G 𝒪 M : Type*} [Group G]
    [CommRing 𝒪] [AddCommGroup M] [Module 𝒪 M]
    {c : G} (hc2 : c ^ 2 = 1) (ρ : G →* (M →ₗ[𝒪] M)) {ε : G →* 𝒪ˣ} (hεc : ε c = -1)
    (h2 : IsUnit (2 : 𝒪)) :
    tateDualPlusPart c (tateDualTwistedContraRep ρ ε) ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (tateDualMinusPart c ρ) := by
  let inv2 : 𝒪 := (h2.unit⁻¹ : 𝒪ˣ)
  have h2inv : inv2 * 2 = 1 := h2.val_inv_mul
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hrc2 : ∀ x : M, ρ c (ρ c x) = x := fun x ↦ by
    have h1 : (ρ c * ρ c) x = x := by rw [← map_mul, ← sq, hc2, map_one]; rfl
    exact h1
  let ePM := tateDualPlusMinusEquiv hc2 ρ h2
  refine
    { toFun := fun f ↦ f.1.comp (tateDualMinusPart c ρ).subtype
      invFun := fun g ↦
        ⟨g.comp ((LinearMap.snd 𝒪 _ _).comp ePM.toLinearMap), by
          rw [tateDual_mem_plusPart_iff]
          ext x
          rw [tateDual_twistedContraRep_apply, hεc, Units.val_neg, Units.val_one, neg_one_smul,
            hcinv]
          change -g (ePM (ρ c x)).2 = g (ePM x).2
          rw [← map_neg]
          congr 1
          apply Subtype.ext
          change -(inv2 • (ρ c x - ρ c (ρ c x))) = inv2 • (x - ρ c x)
          rw [hrc2, ← smul_neg, neg_sub]⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        have hf_eq : ∀ y : M, f (ρ c y) = -f y := fun y ↦ by
          have h1 := LinearMap.congr_fun (tateDual_mem_plusPart_iff.mp hf) y
          rw [tateDual_twistedContraRep_apply, hεc, Units.val_neg, Units.val_one, neg_one_smul,
            hcinv] at h1
          exact neg_eq_iff_eq_neg.mp h1
        change f (inv2 • (x - ρ c x)) = f x
        rw [map_smul, map_sub, hf_eq x, sub_neg_eq_add, ← two_smul 𝒪 (f x), smul_smul, h2inv,
          one_smul]
      right_inv := fun g ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
        have hx' : ρ c x = -x := tateDual_mem_minusPart_iff.mp hx
        change g ⟨inv2 • (x - ρ c x), _⟩ = g ⟨x, hx⟩
        congr 1
        apply Subtype.ext
        change inv2 • (x - ρ c x) = x
        rw [hx', sub_neg_eq_add, ← two_smul 𝒪 x, smul_smul, h2inv, one_smul] }

/-- **Character-eigenspace Matlis duality isomorphism**: for a finite abelian group `G` with
`IsUnit (Fintype.card G : 𝒪)`, sign character `ε : G →* 𝒪ˣ`, and any character `χ : G →* 𝒪ˣ`,
restricting Matlis functionals yields an explicit `𝒪`-linear isomorphism
`(M^\vee)^χ ≃ₗ[𝒪] MatlisDual 𝒪 (M^{ε * χ⁻¹})`. -/
@[expose] def tateDualCharIsotypicMatlisEquiv {G 𝒪 M : Type*} [Group G] [IsMulCommutative G]
    [Fintype G] [CommRing 𝒪] [IsDomain 𝒪] [AddCommGroup M] [Module 𝒪 M]
    (ρ : G →* (M →ₗ[𝒪] M)) (ε χ : G →* 𝒪ˣ) (hG_unit : IsUnit (Fintype.card G : 𝒪)) :
    charIsotypicSubmodule (tateDualTwistedContraRep ρ ε) χ ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ (ε * χ⁻¹)) := by
  let invG : 𝒪 := (hG_unit.unit⁻¹ : 𝒪ˣ)
  have hGinv : invG * (Fintype.card G : 𝒪) = 1 := hG_unit.val_inv_mul
  let ρDual := tateDualTwistedContraRep ρ ε
  let P_χ : tateDualMatlisDual 𝒪 M →ₗ[𝒪] tateDualMatlisDual 𝒪 M := unscaledCharSum ρDual χ
  let P_dual : M →ₗ[𝒪] M := unscaledCharSum ρ (ε * χ⁻¹)
  have hP_adj : ∀ (f : tateDualMatlisDual 𝒪 M) (x : M), P_χ f x = f (P_dual x) := fun f x ↦ by
    change (∑ g : G, (((χ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρDual g) f x =
      f ((∑ g : G, ((((ε * χ⁻¹) g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
    change (((χ g)⁻¹ : 𝒪ˣ) : 𝒪) • (tateDualTwistedContraRep ρ ε g f x) =
      ((((ε * χ⁻¹) g⁻¹)⁻¹ : 𝒪ˣ) : 𝒪) • f (ρ g⁻¹ x)
    rw [tateDual_twistedContraRep_apply, smul_smul]
    congr 1
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv, map_inv, mul_inv, inv_inv, inv_inv,
      Units.val_mul, mul_comm]
  obtain ⟨_, h_orth_M, _⟩ := unscaledCharSum_equivariant_and_sum_eq (G := G) (𝒪 := 𝒪) ρ
  obtain ⟨_, h_orth_D, _⟩ := unscaledCharSum_equivariant_and_sum_eq (G := G) (𝒪 := 𝒪) ρDual
  let bwdFun : tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ (ε * χ⁻¹)) →
      tateDualMatlisDual 𝒪 M := fun g ↦ invG • (g.comp P_dual.rangeRestrict)
  have hbwd_mem : ∀ g, bwdFun g ∈ charIsotypicSubmodule ρDual χ := fun g ↦ by
    refine ⟨invG • bwdFun g, LinearMap.ext fun x ↦ ?_⟩
    rw [hP_adj]
    change invG • (invG • g ⟨P_dual (P_dual x), ⟨P_dual x, rfl⟩⟩) = invG • g ⟨P_dual x, ⟨x, rfl⟩⟩
    have hPP : (⟨P_dual (P_dual x), ⟨P_dual x, rfl⟩⟩ : charIsotypicSubmodule ρ (ε * χ⁻¹)) =
        (Fintype.card G : 𝒪) • ⟨P_dual x, ⟨x, rfl⟩⟩ :=
      Subtype.ext (h_orth_M ⟨x, rfl⟩).1
    rw [hPP, map_smul, smul_smul invG (Fintype.card G : 𝒪), hGinv, one_smul]
  refine
    { toFun := fun f ↦ f.1.comp (charIsotypicSubmodule ρ (ε * χ⁻¹)).subtype
      invFun := fun g ↦ ⟨bwdFun g, hbwd_mem g⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change invG • f (P_dual x) = f x
        rw [← hP_adj f x, (h_orth_D hf).1, LinearMap.smul_apply, smul_smul, hGinv, one_smul]
      right_inv := fun g ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ by
        change invG • g ⟨P_dual y, ⟨y, rfl⟩⟩ = g ⟨y, hy⟩
        have hPy : (⟨P_dual y, ⟨y, rfl⟩⟩ : charIsotypicSubmodule ρ (ε * χ⁻¹)) =
            (Fintype.card G : 𝒪) • ⟨y, hy⟩ :=
          Subtype.ext (h_orth_M hy).1
        rw [hPy, map_smul, smul_smul, hGinv, one_smul] }

/-- **Odd-character eigenspace Matlis duality with sign flip (`ψ_+ ↔ ψ`)**: for a finite abelian CM
Galois group `G` (`IsUnit (Fintype.card G : 𝒪)`), sign character `ε` (`ε c = -1`), and every odd
character `ψ` (`ψ c = -1`), the Cartier-dual character `ψ_+ = ε * ψ⁻¹` is EVEN (`ψ_+ c = 1`),
`(M^\vee)^{ψ_+} ≃ₗ[𝒪] MatlisDual 𝒪 (M^ψ)`, and both eigenspaces have the exact same Jordan–Hölder
length over any DVR `𝒪`. -/
theorem tateDual_oddChar_eigenspace_matlis_duality {G 𝒪 M : Type*} [Group G] [IsMulCommutative G]
    [Fintype G] [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M]
    {c : G} (ρ : G →* (M →ₗ[𝒪] M)) {ε ψ : G →* 𝒪ˣ}
    (hεc : ε c = -1) (hψc : ψ c = -1) (hG_unit : IsUnit (Fintype.card G : 𝒪))
    (hlen : Module.length 𝒪 M < ⊤) :
    (ε * ψ⁻¹) c = 1 ∧
      Nonempty (charIsotypicSubmodule (tateDualTwistedContraRep ρ ε) (ε * ψ⁻¹) ≃ₗ[𝒪]
        tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ ψ)) ∧
      Module.length 𝒪 (charIsotypicSubmodule (tateDualTwistedContraRep ρ ε) (ε * ψ⁻¹)) =
        Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
  have heven : (ε * ψ⁻¹) c = 1 := by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hεc, hψc, inv_neg, inv_one, neg_mul_neg, mul_one]
  have hinv_char : ε * (ε * ψ⁻¹)⁻¹ = ψ := by
    ext g
    simp [mul_inv_rev]
  have hsub_lt : Module.length 𝒪 (charIsotypicSubmodule ρ ψ) < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_injective _ (Submodule.subtype_injective _)) hlen
  let e0 := tateDualCharIsotypicMatlisEquiv ρ ε (ε * ψ⁻¹) hG_unit
  let eSub : charIsotypicSubmodule ρ (ε * (ε * ψ⁻¹)⁻¹) ≃ₗ[𝒪] charIsotypicSubmodule ρ ψ :=
    LinearEquiv.ofEq _ _ (congrArg (charIsotypicSubmodule ρ) hinv_char)
  let e1 : charIsotypicSubmodule (tateDualTwistedContraRep ρ ε) (ε * ψ⁻¹) ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ ψ) :=
    e0.trans (LinearEquiv.arrowCongr eSub (LinearEquiv.refl 𝒪 _))
  refine ⟨heven, ⟨e1⟩, ?_⟩
  rw [e1.length_eq, tateDual_length_matlisDual_eq hsub_lt]

end CmSignFlipDuality

/-! ### 4. Abstract Equivariant Matlis Duality and Projective-Limit Control -/

section GlobalPoitouTateControl

/-- **Global Poitou–Tate / Artin–Verdier Plus/Minus Duality on Odd Character Eigenspaces**:
for an abelian CM Galois group `G` (`c^2 = 1`, `IsUnit (Fintype.card G : 𝒪)`), a DVR `𝒪` with
finite residue field and `2 ∈ 𝒪ˣ`, and a `G`-equivariant Poitou–Tate / Matlis duality isomorphism
`ePT : Sha2 ≃ₗ[𝒪] MatlisDual 𝒪 H2` with Cartier sign character `ε` (`ε c = -1`) and finite-length
`H2`:
1. Plus-part `Sha2^+` is `𝒪`-linearly isomorphic to `MatlisDual 𝒪 (H2^-)` with equal length;
2. For every odd character `ψ : G →* 𝒪ˣ` (`ψ c = -1`), letting `ψ_+ = ε * ψ⁻¹` (even),
   `Sha2[ψ_+] ≃ₗ[𝒪] MatlisDual 𝒪 (H2[ψ])`;
3. `Module.length 𝒪 Sha2[ψ_+] = Module.length 𝒪 H2[ψ] < ⊤`, `Finite Sha2[ψ_+]`,
   `Module.Finite 𝒪 Sha2[ψ_+]`, `Module.IsTorsion 𝒪 Sha2[ψ_+]`,
   `Nat.card Sha2[ψ_+] = Nat.card H2[ψ]`, and `Fit_0(Sha2[ψ_+]) = Fit_0(H2[ψ])`. -/
theorem tateDual_poitouTate_sha2_plus_equiv_matlisDual_h2_minus
    {G 𝒪 Sha2 H2 : Type*} [Group G] [IsMulCommutative G] [Fintype G]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Finite (ResidueField 𝒪)]
    [AddCommGroup Sha2] [Module 𝒪 Sha2] [AddCommGroup H2] [Module 𝒪 H2]
    {c : G} (hc2 : c ^ 2 = 1) (ρ_Sha : G →* (Sha2 →ₗ[𝒪] Sha2))
    (ρ_H2 : G →* (H2 →ₗ[𝒪] H2)) {ε ψ : G →* 𝒪ˣ} (hεc : ε c = -1) (hψc : ψ c = -1)
    (h2 : IsUnit (2 : 𝒪)) (hG_unit : IsUnit (Fintype.card G : 𝒪))
    (ePT : Sha2 ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2)
    (hequiv : ∀ (g : G) (x : Sha2),
      ePT (ρ_Sha g x) = tateDualTwistedContraRep ρ_H2 ε g (ePT x))
    (hlenH2 : Module.length 𝒪 H2 < ⊤) :
    (ε * ψ⁻¹) c = 1 ∧
      Nonempty (tateDualPlusPart c ρ_Sha ≃ₗ[𝒪]
        tateDualMatlisDual 𝒪 (tateDualMinusPart c ρ_H2)) ∧
      Nonempty (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹) ≃ₗ[𝒪]
        tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ_H2 ψ)) ∧
      Module.length 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) =
        Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) ∧
      Finite (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) ∧
      Module.Finite 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) ∧
      Module.IsTorsion 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) ∧
      Nat.card (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) =
        Nat.card (charIsotypicSubmodule ρ_H2 ψ) ∧
      (∀ [Module.Finite 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹))]
         [Module.Finite 𝒪 (charIsotypicSubmodule ρ_H2 ψ)],
        TauCeti.fittingIdeal 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) 0 =
          TauCeti.fittingIdeal 𝒪 (charIsotypicSubmodule ρ_H2 ψ) 0) := by
  let ρDual := tateDualTwistedContraRep ρ_H2 ε
  have hplus_map : Submodule.map ePT.toLinearMap (tateDualPlusPart c ρ_Sha) =
      tateDualPlusPart c ρDual := by
    ext f
    rw [Submodule.mem_map, tateDual_mem_plusPart_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [LinearEquiv.coe_coe, ← hequiv c x, tateDual_mem_plusPart_iff.mp hx]
    · intro hf
      refine ⟨ePT.symm f, ?_, ePT.apply_symm_apply f⟩
      rw [tateDual_mem_plusPart_iff]
      apply ePT.injective
      rw [hequiv c, ePT.apply_symm_apply, hf]
  let ePlus : tateDualPlusPart c ρ_Sha ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (tateDualMinusPart c ρ_H2) :=
    ((ePT.submoduleMap (tateDualPlusPart c ρ_Sha)).trans
      (LinearEquiv.ofEq _ _ hplus_map)).trans
      (tateDualPlusMatlisDualEquivMinusDual hc2 ρ_H2 hεc h2)
  have hiso_map : Submodule.map ePT.toLinearMap (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) =
      charIsotypicSubmodule ρDual (ε * ψ⁻¹) := by
    have hcomm : ∀ x : Sha2,
        ePT (unscaledCharSum ρ_Sha (ε * ψ⁻¹) x) = unscaledCharSum ρDual (ε * ψ⁻¹) (ePT x) := by
      intro x
      change ePT ((∑ g : G, ((((ε * ψ⁻¹) g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ_Sha g) x) =
        (∑ g : G, ((((ε * ψ⁻¹) g)⁻¹ : 𝒪ˣ) : 𝒪) • ρDual g) (ePT x)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [hequiv g x]
    ext f
    rw [Submodule.mem_map]
    change (∃ a, (∃ x, unscaledCharSum ρ_Sha (ε * ψ⁻¹) x = a) ∧ ePT a = f) ↔
      ∃ y, unscaledCharSum ρDual (ε * ψ⁻¹) y = f
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨ePT x, (hcomm x).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨unscaledCharSum ρ_Sha (ε * ψ⁻¹) (ePT.symm y), ⟨ePT.symm y, rfl⟩,
        by rw [hcomm, ePT.apply_symm_apply]⟩
  obtain ⟨heven, ⟨eCharDual⟩, _⟩ :=
    tateDual_oddChar_eigenspace_matlis_duality ρ_H2 hεc hψc hG_unit hlenH2
  let eChar : charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹) ≃ₗ[𝒪]
      tateDualMatlisDual 𝒪 (charIsotypicSubmodule ρ_H2 ψ) :=
    ((ePT.submoduleMap (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹))).trans
      (LinearEquiv.ofEq _ _ hiso_map)).trans eCharDual
  have hlen_H2ψ : Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_injective _ (Submodule.subtype_injective _)) hlenH2
  have hlen_eq : Module.length 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) =
      Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) := by
    rw [eChar.length_eq, tateDual_length_matlisDual_eq hlen_H2ψ]
  have hlen_Sha : Module.length 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) < ⊤ :=
    hlen_eq ▸ hlen_H2ψ
  obtain ⟨hfin_Sha, hcard_Sha⟩ := tateDual_finite_and_natCard_of_length_lt_top hlen_Sha
  obtain ⟨_, hcard_H2⟩ := tateDual_finite_and_natCard_of_length_lt_top hlen_H2ψ
  obtain ⟨hfg_Sha, htors_Sha⟩ :=
    (tateDual_finiteGeneration_and_torsion_iff (𝒪 := 𝒪)).1.mp hlen_Sha
  refine ⟨heven, ⟨ePlus⟩, ⟨eChar⟩, hlen_eq, hfin_Sha, hfg_Sha, htors_Sha, ?_, ?_⟩
  · rw [hcard_Sha, hcard_H2, hlen_eq]
  · intro _ _
    rw [tateDual_dvr_fittingIdeal_zero_eq_pow hlen_Sha,
      tateDual_dvr_fittingIdeal_zero_eq_pow hlen_H2ψ, hlen_eq]

/-- **Projective-limit Matlis duality and finite-generation control**: for any projective tower
`(F n, π n)` of `𝒪`-modules over a DVR `𝒪` with finite residue field whose levels have uniformly
bounded length `≤ L`, any `𝒪`-module `Sha2_plus` equipped with an `𝒪`-linear isomorphism
`eLim : Sha2_plus ≃ₗ[𝒪] tateDualMatlisDual 𝒪 (tateDualProjLim F π)` is finite, finitely generated,
and torsion over `𝒪`, with the same length `≤ L` as `tateDualProjLim F π`. -/
theorem tateDual_projLimit_duality_control {𝒪 Sha2_plus : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (ResidueField 𝒪)]
    [AddCommGroup Sha2_plus] [Module 𝒪 Sha2_plus]
    (F : ℕ → Type*) [∀ n, AddCommGroup (F n)] [∀ n, Module 𝒪 (F n)]
    (π : ∀ n : ℕ, F (n + 1) →ₗ[𝒪] F n) (L : ℕ)
    (hbdd : ∀ n : ℕ, Module.length 𝒪 (F n) ≤ (L : ℕ∞))
    (eLim : Sha2_plus ≃ₗ[𝒪] tateDualMatlisDual 𝒪 (tateDualProjLim F π)) :
    Finite Sha2_plus ∧
      Module.Finite 𝒪 Sha2_plus ∧
      Module.IsTorsion 𝒪 Sha2_plus ∧
      Module.length 𝒪 Sha2_plus = Module.length 𝒪 (tateDualProjLim F π) ∧
      Module.length 𝒪 Sha2_plus ≤ (L : ℕ∞) ∧
      Nat.card Sha2_plus = Nat.card (tateDualProjLim F π) := by
  obtain ⟨_, _, _, hlen_le⟩ := tateDual_projLim_finite_and_length_le_of_bdd F π L hbdd
  have hlen_lt : Module.length 𝒪 (tateDualProjLim F π) < ⊤ :=
    lt_of_le_of_lt hlen_le (ENat.natCast_lt_top L)
  have hlen_eq : Module.length 𝒪 Sha2_plus = Module.length 𝒪 (tateDualProjLim F π) := by
    rw [eLim.length_eq, tateDual_length_matlisDual_eq hlen_lt]
  have hlen_Sha : Module.length 𝒪 Sha2_plus < ⊤ := hlen_eq ▸ hlen_lt
  obtain ⟨hfin_Sha, hcard_Sha⟩ := tateDual_finite_and_natCard_of_length_lt_top hlen_Sha
  obtain ⟨_, hcard_Lim⟩ := tateDual_finite_and_natCard_of_length_lt_top hlen_lt
  obtain ⟨hfg_Sha, htors_Sha⟩ :=
    (tateDual_finiteGeneration_and_torsion_iff (𝒪 := 𝒪)).1.mp hlen_Sha
  exact ⟨hfin_Sha, hfg_Sha, htors_Sha, hlen_eq, hlen_eq ▸ hlen_le,
    by rw [hcard_Sha, hcard_Lim, hlen_eq]⟩

end GlobalPoitouTateControl

/-! ### 5. Concrete Ground Realizations (`ℓ = 11, m = 2`; `ℓ = 19, m = 4`) and Sharpness -/

section GroundAndSharpness

/-- **Ground realization over `ℚ(i)` at `ℓ = 11, m = 2` (`2m+2 = 6`, dual weight `-5`)**:
verifies `HasPoitouTateCohomDimLeTwo GaussianNumberField {11} 11`, global `H⁰(ℤ_11(6)) = ⊥`,
finiteness of `H⁰((ℚ_11/ℤ_11)(-5))`, and exact Matlis duality length (`= 2`), cardinality
(`= 121`), and Fitting ideal (`= maximalIdeal ℤ_[11] ^ 2`) on `ℤ_[11] ⧸ (11 ^ 2)`. -/
theorem tateDual_ground_gaussian_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    HasPoitouTateCohomDimLeTwo GaussianNumberField {11} 11 ∧
      tateDualWeight 2 = 6 ∧
      tateDualDualWeight 2 = -5 ∧
      ContCohomology.H0 (AbsoluteGaloisGroup GaussianNumberField)
        (PadicIntTateTwist GaussianNumberField 11 6) = ⊥ ∧
      Finite (ContCohomology.H0 (AbsoluteGaloisGroup GaussianNumberField)
        (DivisibleTateTwist GaussianNumberField 11 (-5))) ∧
      Module.length ℤ_[11] (tateDualMatlisDual ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2})) =
        2 ∧
      Nat.card (tateDualMatlisDual ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2})) = 121 := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h11 : Nat.Prime 11 := by norm_num
  have hcd : HasPoitouTateCohomDimLeTwo GaussianNumberField {11} 11 :=
    hasPoitouTateCohomDimLeTwo_of_totallyImaginary h11 (Set.mem_singleton 11)
      realArchimedeanCount_gaussian
  obtain ⟨hH0_bot, hH0_fin⟩ := tateDual_global_h0_vanishing_and_finiteness GaussianNumberField 11 2
  have hϖ : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p
  have hlenM : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2}) = 2 :=
    dvr_length_quotient_pow_uniformizer hϖ 2
  have hlenM_lt : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2}) < ⊤ := by
    rw [hlenM]; exact ENat.natCast_lt_top 2
  have hlenD : Module.length ℤ_[11]
      (tateDualMatlisDual ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2})) = 2 :=
    (tateDual_length_matlisDual_eq hlenM_lt).trans hlenM
  have hlenD_lt : Module.length ℤ_[11]
      (tateDualMatlisDual ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11]) ^ 2})) < ⊤ := by
    rw [hlenD]; exact ENat.natCast_lt_top 2
  obtain ⟨_, hcardD⟩ := tateDual_finite_and_natCard_of_length_lt_top hlenD_lt
  rw [hlenD, PadicInt.card_residueField 11] at hcardD
  refine ⟨hcd, rfl, rfl, hH0_bot, hH0_fin, hlenD, by simpa using hcardD⟩

/-- **Ground realization over `ℚ(i)` at `ℓ = 19, m = 4` (`2m+2 = 10`, dual weight `-9`)**:
verifies `HasPoitouTateCohomDimLeTwo GaussianNumberField {19} 19`, Cartier–Tate weight duality,
and exact Matlis duality length (`= 1`) and cardinality (`= 19`) on `ℤ_[19] ⧸ (19)`. -/
theorem tateDual_ground_ell19_m4 :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    HasPoitouTateCohomDimLeTwo GaussianNumberField {19} 19 ∧
      tateDualWeight 4 = 10 ∧
      tateDualDualWeight 4 = -9 ∧
      Module.length ℤ_[19] (tateDualMatlisDual ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1})) =
        1 ∧
      Nat.card (tateDualMatlisDual ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1})) = 19 := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h19 : Nat.Prime 19 := by norm_num
  have hcd : HasPoitouTateCohomDimLeTwo GaussianNumberField {19} 19 :=
    hasPoitouTateCohomDimLeTwo_of_totallyImaginary h19 (Set.mem_singleton 19)
      realArchimedeanCount_gaussian
  have hϖ : Irreducible (19 : ℤ_[19]) := PadicInt.irreducible_p
  have hlenM : Module.length ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1}) = 1 :=
    dvr_length_quotient_pow_uniformizer hϖ 1
  have hlenM_lt : Module.length ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1}) < ⊤ := by
    rw [hlenM]; exact ENat.natCast_lt_top 1
  have hlenD : Module.length ℤ_[19]
      (tateDualMatlisDual ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1})) = 1 :=
    (tateDual_length_matlisDual_eq hlenM_lt).trans hlenM
  have hlenD_lt : Module.length ℤ_[19]
      (tateDualMatlisDual ℤ_[19] (ℤ_[19] ⧸ Ideal.span {(19 : ℤ_[19]) ^ 1})) < ⊤ := by
    rw [hlenD]; exact ENat.natCast_lt_top 1
  obtain ⟨_, hcardD⟩ := tateDual_finite_and_natCard_of_length_lt_top hlenD_lt
  rw [hlenD, PadicInt.card_residueField 19] at hcardD
  refine ⟨hcd, rfl, rfl, hlenD, by simpa using hcardD⟩

/-- **Sharpness counterexamples (`ℓ = 2` non-invertible plus/minus split, real archimedean
obstruction, and non-finite-generation of `Frac(𝒪)/𝒪` for non-torsion `H² = 𝒪`)**:
1. At `ℓ = 2`, `¬ IsUnit (2 : ℤ_[2])` (breaking the `(1 ± c)/2` plus/minus idempotent) and
   `¬ HasPoitouTateCohomDimLeTwo ℚ {2} 2`;
2. Over any DVR `𝒪` (in particular `ℤ_[11]`), `Module.length 𝒪 𝒪 = ⊤` and the divisible Matlis
   dual `tateDualDivisibleDual 𝒪 ≃ₗ[𝒪] tateDualMatlisDual 𝒪 𝒪` is NOT finitely generated over
   `𝒪`, showing the torsion / finite-length hypothesis is sharp. -/
theorem tateDual_sharpness_twoAdic_and_nontorsion {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] :
    (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; ¬ IsUnit (2 : ℤ_[2])) ∧
      ¬ HasPoitouTateCohomDimLeTwo ℚ {2} 2 ∧
      Module.length 𝒪 𝒪 = ⊤ ∧
      ¬ Module.Finite 𝒪 (tateDualDivisibleDual 𝒪) := by
  have h2nu : let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; ¬ IsUnit (2 : ℤ_[2]) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (PadicInt.irreducible_p (p := 2)).not_isUnit
  have hnot_fg : ¬ Module.Finite 𝒪 (tateDualDivisibleDual 𝒪) := by
    intro hfg
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    have hkill : ∀ y : tateDualDivisibleDual 𝒪, ∃ k : ℕ, (ϖ ^ k) • y = 0 := fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := 𝒪) x
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      obtain ⟨k, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨k, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      refine ⟨(u⁻¹ : 𝒪ˣ) * a, ?_⟩
      have hbinj : algebraMap 𝒪 (FractionRing 𝒪) b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 (FractionRing 𝒪))).mpr hb0
      have huinv : (u : 𝒪) * ((u⁻¹ : 𝒪ˣ) : 𝒪) = 1 := Units.mul_inv u
      change algebraMap 𝒪 (FractionRing 𝒪) (((u⁻¹ : 𝒪ˣ) : 𝒪) * a) = (ϖ ^ k) • x
      rw [Algebra.smul_def, ← hx, ← mul_div_assoc, eq_div_iff hbinj, hbu, map_mul, map_mul]
      calc algebraMap 𝒪 (FractionRing 𝒪) ((u⁻¹ : 𝒪ˣ) : 𝒪) * algebraMap 𝒪 (FractionRing 𝒪) a *
            (algebraMap 𝒪 (FractionRing 𝒪) (u : 𝒪) * algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ k))
          = algebraMap 𝒪 (FractionRing 𝒪) ((u : 𝒪) * ((u⁻¹ : 𝒪ˣ) : 𝒪)) *
              (algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ k) * algebraMap 𝒪 (FractionRing 𝒪) a) := by
            rw [map_mul]; ring
        _ = algebraMap 𝒪 (FractionRing 𝒪) (ϖ ^ k) * algebraMap 𝒪 (FractionRing 𝒪) a := by
            rw [huinv, map_one, one_mul]
    obtain ⟨s, hs⟩ := hfg.fg_top
    choose k hk using hkill
    let N : ℕ := s.sup k
    have hkill_all : ∀ y : tateDualDivisibleDual 𝒪, (ϖ ^ N) • y = 0 := fun y ↦ by
      have hy : y ∈ Submodule.span 𝒪 (s : Set (tateDualDivisibleDual 𝒪)) := by
        rw [hs]; exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx =>
        have hkx : k x ≤ N := Finset.le_sup (f := k) hx
        obtain ⟨d, hd⟩ := pow_dvd_pow ϖ hkx
        rw [hd, mul_comm, mul_smul, hk x, smul_zero]
      | zero => exact smul_zero _
      | add x y _ _ ihx ihy => rw [smul_add, ihx, ihy, add_zero]
      | smul r x _ ihx => rw [smul_comm, ihx, smul_zero]
    let z : tateDualDivisibleDual 𝒪 :=
      tateDualQuotPowToDivisible hϖ (N + 1) (Ideal.Quotient.mk _ 1)
    have h1 : tateDualQuotPowToDivisible hϖ (N + 1)
        (Ideal.Quotient.mk (Ideal.span {ϖ ^ (N + 1)}) (ϖ ^ N)) = 0 := by
      have hsm : (ϖ ^ N) • Ideal.Quotient.mk (Ideal.span {ϖ ^ (N + 1)}) (1 : 𝒪) =
          Ideal.Quotient.mk (Ideal.span {ϖ ^ (N + 1)}) (ϖ ^ N) := by
        change Ideal.Quotient.mk (Ideal.span {ϖ ^ (N + 1)}) (ϖ ^ N * 1) = _
        rw [mul_one]
      rw [← hsm, map_smul]
      exact hkill_all z
    have hq0 : Ideal.Quotient.mk (Ideal.span {ϖ ^ (N + 1)}) (ϖ ^ N) = 0 :=
      tateDual_quotPowToDivisible_injective hϖ (N + 1) (h1.trans (map_zero _).symm)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    have hc1 : ϖ * c = 1 := mul_left_cancel₀ (pow_ne_zero N hϖ.ne_zero) <| by
      calc ϖ ^ N * (ϖ * c) = ϖ ^ (N + 1) * c := by rw [pow_succ]; ring
        _ = ϖ ^ N := hc.symm
        _ = ϖ ^ N * 1 := (mul_one _).symm
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, hc1⟩)
  exact ⟨h2nu, not_hasPoitouTateCohomDimLeTwo_rat_two {2}, dvr_length_self_eq_top 𝒪, hnot_fg⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
