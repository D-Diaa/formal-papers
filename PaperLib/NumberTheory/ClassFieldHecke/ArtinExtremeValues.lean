module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinConductor
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinGlobal

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RepresentationTheory.CharacterTable.Kernel

/-!
# Extreme-Value Conjecture and Short Euler Families for Artin $L$-Functions

This file defines rational prime ideals of `𝓞 ℚ`, character subsets, finite Galois extensions of
`ℚ` with Galois-group identifications, the open extreme-values conjecture for leading Laurent
coefficients of Artin $L$-functions at $s = 1$, short and uniform short Euler product family
predicates over $\mathbb{Q}$, complex-norm short Euler sum comparison bounds, and
$\mathbb{Q}$-algebra equivalence / fixed-field descent invariance for Artin invariants.

## Main declarations

* `PaperLib.ratPrimeIdeal`, `PaperLib.ratPrimeIdeal_asIdeal`, `PaperLib.absNorm_ratPrimeIdeal`:
  the height-one prime `(p)` of `𝓞 ℚ` and its norm `p`.
* `PaperLib.representationCharacters`, `PaperLib.nontrivialIrreducibleCharacters`,
  `PaperLib.faithfulIrreducibleCharacters`, `PaperLib.comp_mem_irreducibleCharacters`,
  `PaperLib.norm_irreducibleCharacter_le`: character subsets and degree norm bounds.
* `PaperLib.GaloisRatExtension`, `PaperLib.ArtinExtremeValuesConjecture`,
  `PaperLib.artinExtremeValuesConjecture_def`, `PaperLib.ArtinExtremeValuesConjecture.mono`,
  `PaperLib.not_artinExtremeValuesConjecture_of_subsingleton`,
  `PaperLib.not_artinExtremeValuesConjecture_of_one_mem`: open extreme-values conjecture on
  `‖artinLeadingCoeff ℚ (K n).field χn‖` along `G`-extensions of `ℚ` with diverging conductor.
* `PaperLib.HasShortEulerFamily`, `PaperLib.HasUniformShortEulerFamily`,
  `PaperLib.hasShortEulerFamily_def`, `PaperLib.hasUniformShortEulerFamily_def`,
  `PaperLib.HasUniformShortEulerFamily.hasShortEulerFamily`,
  `PaperLib.not_hasShortEulerFamily_of_subsingleton`, `PaperLib.not_hasShortEulerFamily_one`,
  `PaperLib.abs_log_norm_sub_re_le_of_eq_exp`, `PaperLib.abs_log_norm_sub_sum_re_le_of_eq_exp`:
  short and uniform short Euler family predicates, logarithmic modulus extraction, and
  non-vacuity refutations.
* `PaperLib.norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le`,
  `PaperLib.norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le_of_mem_irreducibleCharacters`,
  `PaperLib.norm_sum_artinLocalLog_sub_sum_artinFrobAvg_two_cutoffs_le`,
  `PaperLib.abs_log_log_log_sub_rpow_le`: single-cutoff and two-cutoff complex-norm short Euler
  sum comparison bounds and iterated-logarithm bounds.
* `PaperLib.artinFrobAvgPow_eq_of_algEquiv`, `PaperLib.artinLocalLog_eq_of_algEquiv`,
  `PaperLib.artinLFunction_eq_of_algEquiv`, `PaperLib.artinConductorRatExp_eq_of_algEquiv`,
  `PaperLib.artinConductor_eq_of_algEquiv`, `PaperLib.artinLeadingCoeff_eq_of_algEquiv`,
  `PaperLib.descend_irreducibleCharacter_to_fixedField`, `PaperLib.natAbs_discr_fixedField_le`,
  `PaperLib.transfer_artin_and_discr_of_algEquiv`: `ℚ`-algebra equivalence invariance and
  faithful quotient descent for Artin invariants.
-/

noncomputable section

open Complex Filter Ideal IsDedekindDomain NumberField TauCeti.LFunctions
open scoped NumberField Pointwise Topology

namespace PaperLib

/-! ### 1. Rational prime ideals and character subsets -/

/-- The height-one prime ideal `(p)` in `𝓞 ℚ` attached to a rational prime `p`. -/
@[expose] public def ratPrimeIdeal (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(p : 𝓞 ℚ)}
  isPrime := by
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hZ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
    have hmap : Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 ℚ)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hmap]; exact Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv.symm
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero

/-- Definitional expansion of `(ratPrimeIdeal p hp).asIdeal`. -/
@[simp] public theorem ratPrimeIdeal_asIdeal (p : ℕ) (hp : p.Prime) :
    (ratPrimeIdeal p hp).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := rfl

/-- The absolute norm of `ratPrimeIdeal p hp` equals `p`. -/
public theorem absNorm_ratPrimeIdeal (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratPrimeIdeal p hp).asIdeal = p := by
  have hmap : Ideal.map Rat.ringOfIntegersEquiv.symm (Ideal.span {(p : ℤ)}) =
      Ideal.span {(p : 𝓞 ℚ)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [ratPrimeIdeal_asIdeal, ← hmap, Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm,
    Ideal.absNorm_span_singleton]; simp

/-- The set `Char(G)` of characters of finite-dimensional complex representations of `G`. -/
public def representationCharacters (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, V.character = χ}

/-- Membership in `representationCharacters G`. -/
public theorem mem_representationCharacters_iff {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ representationCharacters G ↔ ∃ V : FDRep ℂ G, V.character = χ := Iff.rfl

/-- Every irreducible character of a finite group `G` belongs to `representationCharacters G`. -/
public theorem irreducibleCharacters_subset_representationCharacters (G : Type*) [Group G]
    [Finite G] : TauCeti.irreducibleCharacters ℂ G ⊆ representationCharacters G := fun _ hχ ↦ by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq (k := ℂ) (G := G) hχ
  exact ⟨FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i),
    TauCeti.character_irreducibleRepresentation ℂ (G := G) i⟩

/-- Every representation character of `G` is a virtual character. -/
public theorem mem_virtualCharacters_of_mem_representationCharacters {G : Type*} [Group G]
    {χ : G → ℂ} (hχ : χ ∈ representationCharacters G) : χ ∈ TauCeti.virtualCharacters ℂ G := by
  obtain ⟨V, rfl⟩ := hχ; exact TauCeti.character_mem_virtualCharacters V

/-- The subset of nontrivial irreducible complex characters of `G`. -/
public def nontrivialIrreducibleCharacters (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | χ ∈ TauCeti.irreducibleCharacters ℂ G ∧ χ ≠ 1}

/-- Membership in `nontrivialIrreducibleCharacters G`. -/
public theorem mem_nontrivialIrreducibleCharacters_iff {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ nontrivialIrreducibleCharacters G ↔ χ ∈ TauCeti.irreducibleCharacters ℂ G ∧ χ ≠ 1 :=
  Iff.rfl

/-- The subset of faithful irreducible complex characters of `G` (`χ g = χ 1 → g = 1`). -/
public def faithfulIrreducibleCharacters (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | χ ∈ TauCeti.irreducibleCharacters ℂ G ∧ ∀ g : G, χ g = χ 1 → g = 1}

/-- Membership in `faithfulIrreducibleCharacters G`. -/
public theorem mem_faithfulIrreducibleCharacters_iff {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ faithfulIrreducibleCharacters G ↔
      χ ∈ TauCeti.irreducibleCharacters ℂ G ∧ ∀ g : G, χ g = χ 1 → g = 1 := Iff.rfl

/-- For a nontrivial group `G`, every faithful irreducible character is nontrivial. -/
public theorem faithfulIrreducibleCharacters_subset_nontrivial {G : Type*} [Group G]
    [Nontrivial G] :
    faithfulIrreducibleCharacters G ⊆ nontrivialIrreducibleCharacters G := fun _ ⟨hχ, hf⟩ ↦
  ⟨hχ, fun h1 ↦ let ⟨g, hg⟩ := exists_ne (1 : G); hg (hf g (by simp [h1]))⟩

/-- Irreducibility transfers along a surjective homomorphism `π : G →* H` on the same space. -/
private theorem isIrreducible_of_surjective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] {ρG : Representation ℂ G V} {ρH : Representation ℂ H V}
    (π : G →* H) (hπ : Function.Surjective π) (hcomp : ∀ g, ρH (π g) = ρG g) :
    ρG.IsIrreducible ↔ ρH.IsIrreducible := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have _ : Nontrivial (Subrepresentation ρH) := ⟨⟨⊥, ⊤, fun hbot ↦ hG.bot_ne_top
      (Subrepresentation.ext (show (⊥ : Submodule ℂ V) = ⊤ from
        congrArg Subrepresentation.toSubmodule hbot))⟩⟩
    exact {
      eq_bot_or_eq_top := fun W ↦ by
        let W' : Subrepresentation ρG :=
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv ↦ by
              simpa [hcomp g] using W.apply_mem_toSubmodule (π g) hv }
        rcases hG.eq_bot_or_eq_top W' with h0 | h1
        · exact Or.inl (Subrepresentation.ext (show W.toSubmodule = (⊥ : Submodule ℂ V) from
            congrArg Subrepresentation.toSubmodule h0))
        · exact Or.inr (Subrepresentation.ext (show W.toSubmodule = (⊤ : Submodule ℂ V) from
            congrArg Subrepresentation.toSubmodule h1)) }
  · have _ : Nontrivial (Subrepresentation ρG) := ⟨⟨⊥, ⊤, fun hbot ↦ hH.bot_ne_top
      (Subrepresentation.ext (show (⊥ : Submodule ℂ V) = ⊤ from
        congrArg Subrepresentation.toSubmodule hbot))⟩⟩
    exact {
      eq_bot_or_eq_top := fun W ↦ by
        let W' : Subrepresentation ρH :=
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun h v hv ↦ by
              obtain ⟨g, rfl⟩ := hπ h; rw [hcomp g]; exact W.apply_mem_toSubmodule g hv }
        rcases hH.eq_bot_or_eq_top W' with h0 | h1
        · exact Or.inl (Subrepresentation.ext (show W.toSubmodule = (⊥ : Submodule ℂ V) from
            congrArg Subrepresentation.toSubmodule h0))
        · exact Or.inr (Subrepresentation.ext (show W.toSubmodule = (⊤ : Submodule ℂ V) from
            congrArg Subrepresentation.toSubmodule h1)) }

/-- Composing an irreducible character with `e : H ≃* G` preserves irreducibility. -/
public theorem comp_mem_irreducibleCharacters {G H : Type*} [Group G] [Group H]
    (e : H ≃* G) {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    (fun σ ↦ χ (e σ)) ∈ TauCeti.irreducibleCharacters ℂ H := by
  obtain ⟨d, ρ, hρ_irr, hρ_eq⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  let ρH : Representation ℂ H (Fin d → ℂ) := ρ.comp e.toMonoidHom
  refine TauCeti.mem_irreducibleCharacters_iff.mpr ⟨d, ρH,
    (isIrreducible_of_surjective e.toMonoidHom e.surjective fun _ ↦ rfl).mpr hρ_irr, ?_⟩
  ext σ; change ρH.character σ = χ (e σ); rw [← hρ_eq]; rfl

/-- Every irreducible character `χ` of a finite group `G` satisfies `‖χ g‖ ≤ (χ 1).re`. -/
public theorem norm_irreducibleCharacter_le {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) (g : G) : ‖χ g‖ ≤ (χ 1).re := by
  obtain ⟨_, ρ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  have h1 := Representation.norm_char_le_finrank ρ Nat.card_pos.ne' (pow_card_eq_one' (x := g))
  rwa [Representation.char_one, Complex.natCast_re]

/-! ### 2. Extreme-values conjecture and short Euler family predicates -/

/-- A finite Galois extension `K / ℚ` inside `AlgebraicClosure ℚ` equipped with a Galois
group isomorphism `Gal(K / ℚ) ≃* G`. -/
public structure GaloisRatExtension (G : Type*) [Group G] where
  /-- The underlying intermediate field `K ⊆ AlgebraicClosure ℚ`. -/
  field : IntermediateField ℚ (AlgebraicClosure ℚ)
  /-- Finiteness of `K / ℚ`, realizing `K` as a number field. -/
  numberField : NumberField field
  /-- Galois property of `K / ℚ`. -/
  isGalois : IsGalois ℚ field
  /-- Identification of `Gal(K / ℚ)` with `G`. -/
  galoisEquiv : (field ≃ₐ[ℚ] field) ≃* G

attribute [instance] GaloisRatExtension.numberField GaloisRatExtension.isGalois

/-- **Extreme-values conjecture for Artin $L$-function leading coefficients at $s = 1$** over `ℚ`:
for every `χ ∈ 𝒮` and `g ∈ G`, there exists a sequence of finite Galois extensions `K_n / ℚ` with
`e_n : Gal(K_n / ℚ) ≃* G` such that `q(χ_{K_n}) → ∞` and
`‖κ(χ_{K_n})‖ = (exp γ * log (log q(χ_{K_n}))) ^ (Re(χ(g)) - ⟨χ, 1⟩ + o(1))`. -/
public def ArtinExtremeValuesConjecture (G : Type*) [Group G] (𝒮 : Set (G → ℂ)) : Prop :=
  ∀ χ ∈ 𝒮, ∀ g : G,
    ∃ K : ℕ → GaloisRatExtension G,
      Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
        atTop atTop ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          ‖artinLeadingCoeff ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))‖ =
            (Real.exp Real.eulerMascheroniConstant *
              Real.log (Real.log
                (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))))) ^
              ((χ g).re -
                (artinTrivInner ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))).re + ε n)

/-- Definitional unfolding of `ArtinExtremeValuesConjecture`. -/
public theorem artinExtremeValuesConjecture_def (G : Type*) [Group G] (𝒮 : Set (G → ℂ)) :
    ArtinExtremeValuesConjecture G 𝒮 ↔
      ∀ χ ∈ 𝒮, ∀ g : G,
        ∃ K : ℕ → GaloisRatExtension G,
          Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
            atTop atTop ∧
          ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ᶠ n in atTop,
              ‖artinLeadingCoeff ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))‖ =
                (Real.exp Real.eulerMascheroniConstant *
                  Real.log (Real.log
                    (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))))) ^
                  ((χ g).re -
                    (artinTrivInner ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))).re + ε n) :=
  Iff.rfl

/-- Monotonicity of `ArtinExtremeValuesConjecture` in the character subset `𝒮`. -/
public theorem ArtinExtremeValuesConjecture.mono {G : Type*} [Group G] {𝒮₁ 𝒮₂ : Set (G → ℂ)}
    (h : ArtinExtremeValuesConjecture G 𝒮₂) (hsub : 𝒮₁ ⊆ 𝒮₂) :
    ArtinExtremeValuesConjecture G 𝒮₁ := fun χ hχ g ↦ h χ (hsub hχ) g

/-- When `G` is subsingleton and `𝒮` is nonempty, `ArtinExtremeValuesConjecture G 𝒮` fails
because every character on `G` is constant and hence has Artin conductor `1`. -/
public theorem not_artinExtremeValuesConjecture_of_subsingleton (G : Type*) [Group G]
    [Subsingleton G] {𝒮 : Set (G → ℂ)} (h𝒮 : 𝒮.Nonempty) :
    ¬ ArtinExtremeValuesConjecture G 𝒮 := fun h ↦ by
  obtain ⟨χ, hχ⟩ := h𝒮
  obtain ⟨K, hq, -⟩ := h χ hχ 1
  have hconst : (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))) =
      fun _ ↦ 1 := by
    funext n
    have hχ_eq : (fun σ : (K n).field ≃ₐ[ℚ] (K n).field ↦ χ ((K n).galoisEquiv σ)) =
        fun _ ↦ χ 1 := funext fun σ ↦ by rw [Subsingleton.elim ((K n).galoisEquiv σ) 1]
    rw [hχ_eq, artinConductor_const]
  rw [hconst] at hq
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hq

/-- On any group `G`, `ArtinExtremeValuesConjecture G 𝒮` fails whenever `(1 : G → ℂ) ∈ 𝒮`. -/
public theorem not_artinExtremeValuesConjecture_of_one_mem {G : Type*} [Group G] {𝒮 : Set (G → ℂ)}
    (h1 : (1 : G → ℂ) ∈ 𝒮) : ¬ ArtinExtremeValuesConjecture G 𝒮 := fun h ↦ by
  obtain ⟨K, hq, -⟩ := h 1 h1 1
  have hconst : (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ (1 : G → ℂ) ((K n).galoisEquiv σ))) =
      fun _ ↦ 1 := funext fun n ↦ by simp
  rw [hconst] at hq
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hq

/-- **Short Euler family property** for a group `G`, character `χ : G → ℂ`, and element `g ∈ G`:
there exist constants `δ, C, c₁, c₂ > 0`, a sequence of finite Galois extensions `K_n / ℚ` with
`e_n : Gal(K_n / ℚ) ≃* G` and `q(χ_{K_n}) → ∞`, and parameters `y_n → ∞` with
`y_n ≤ (log q(χ_{K_n})) ^ δ` and `c₁ log (log q(χ_{K_n})) ≤ log y_n ≤ c₂ log (log q(χ_{K_n}))`
such that for sufficiently large `n`, every rational prime `p ≤ y_n` is unramified in `K_n` with
arithmetic Frobenius in the conjugacy class of `g`, and
`L(1, χ_{K_n}) = exp (∑_{p ≤ (log q(χ_{K_n})) ^ δ} artinFrobAvg p / p + z_n)` with `‖z_n‖ ≤ C`. -/
public def HasShortEulerFamily (G : Type*) [Group G] (χ : G → ℂ) (g : G) : Prop :=
  ∃ (δ C c₁ c₂ : ℝ) (K : ℕ → GaloisRatExtension G) (y : ℕ → ℝ),
    0 < δ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
    Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
      atTop atTop ∧
    Tendsto y atTop atTop ∧
    ∀ᶠ n in atTop,
      y n ≤ (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ ∧
      c₁ * Real.log (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ≤
        Real.log (y n) ∧
      Real.log (y n) ≤
        c₂ * Real.log (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ∧
      (∀ (p : ℕ) (hp : p.Prime), (p : ℝ) ≤ y n →
        ratPrimeIdeal p hp ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (K n).field ∧
        ∀ (Q : HeightOneSpectrum (𝓞 (K n).field))
          [Q.asIdeal.LiesOver (ratPrimeIdeal p hp).asIdeal]
          (φ : (K n).field ≃ₐ[ℚ] (K n).field),
          IsArithFrobAt (𝓞 ℚ) φ Q.asIdeal →
            ConjClasses.mk ((K n).galoisEquiv φ) = ConjClasses.mk g) ∧
      ∃ z : ℂ, ‖z‖ ≤ C ∧
        artinLFunction ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) 1 = Complex.exp
          ((∑ p ∈ (Finset.Icc 1
              ⌊(Real.log (artinConductor ℚ (K n).field
                (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ⌋₊).filter Nat.Prime,
            if hp : p.Prime then
              artinFrobAvg ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) (ratPrimeIdeal p hp) /
                (p : ℂ)
            else 0) + z)

/-- **Uniform short Euler family property** for `(G, g)`: a single sequence of finite Galois
extensions `K_n / ℚ`, parameters `y_n → ∞`, and uniform constants `(δ, C, c₁, c₂)` realizing a
short Euler family simultaneously for every nontrivial irreducible character `χ` of `G`. -/
public def HasUniformShortEulerFamily (G : Type*) [Group G] (g : G) : Prop :=
  ∃ (δ C c₁ c₂ : ℝ) (K : ℕ → GaloisRatExtension G) (y : ℕ → ℝ),
    0 < δ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
    Tendsto y atTop atTop ∧
    (∀ᶠ n in atTop,
      ∀ (p : ℕ) (hp : p.Prime), (p : ℝ) ≤ y n →
        ratPrimeIdeal p hp ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (K n).field ∧
        ∀ (Q : HeightOneSpectrum (𝓞 (K n).field))
          [Q.asIdeal.LiesOver (ratPrimeIdeal p hp).asIdeal]
          (φ : (K n).field ≃ₐ[ℚ] (K n).field),
          IsArithFrobAt (𝓞 ℚ) φ Q.asIdeal →
            ConjClasses.mk ((K n).galoisEquiv φ) = ConjClasses.mk g) ∧
    ∀ χ ∈ nontrivialIrreducibleCharacters G,
      Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
        atTop atTop ∧
      ∀ᶠ n in atTop,
        y n ≤ (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ ∧
        c₁ * Real.log (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ≤
          Real.log (y n) ∧
        Real.log (y n) ≤
          c₂ * Real.log (Real.log
            (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ∧
        ∃ z : ℂ, ‖z‖ ≤ C ∧
          artinLFunction ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) 1 = Complex.exp
            ((∑ p ∈ (Finset.Icc 1
                ⌊(Real.log (artinConductor ℚ (K n).field
                  (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ⌋₊).filter Nat.Prime,
              if hp : p.Prime then
                artinFrobAvg ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) (ratPrimeIdeal p hp) /
                  (p : ℂ)
              else 0) + z)

/-- Definitional unfolding of `HasShortEulerFamily`. -/
public theorem hasShortEulerFamily_def (G : Type*) [Group G] (χ : G → ℂ) (g : G) :
    HasShortEulerFamily G χ g ↔
      ∃ (δ C c₁ c₂ : ℝ) (K : ℕ → GaloisRatExtension G) (y : ℕ → ℝ),
        0 < δ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
        Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
          atTop atTop ∧
        Tendsto y atTop atTop ∧
        ∀ᶠ n in atTop,
          y n ≤ (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ ∧
          c₁ * Real.log (Real.log
              (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ≤
            Real.log (y n) ∧
          Real.log (y n) ≤
            c₂ * Real.log (Real.log
              (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ∧
          (∀ (p : ℕ) (hp : p.Prime), (p : ℝ) ≤ y n →
            ratPrimeIdeal p hp ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (K n).field ∧
            ∀ (Q : HeightOneSpectrum (𝓞 (K n).field))
              [Q.asIdeal.LiesOver (ratPrimeIdeal p hp).asIdeal]
              (φ : (K n).field ≃ₐ[ℚ] (K n).field),
              IsArithFrobAt (𝓞 ℚ) φ Q.asIdeal →
                ConjClasses.mk ((K n).galoisEquiv φ) = ConjClasses.mk g) ∧
          ∃ z : ℂ, ‖z‖ ≤ C ∧
            artinLFunction ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) 1 = Complex.exp
              ((∑ p ∈ (Finset.Icc 1
                  ⌊(Real.log (artinConductor ℚ (K n).field
                    (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ⌋₊).filter Nat.Prime,
                if hp : p.Prime then
                  artinFrobAvg ℚ (K n).field
                    (fun σ ↦ χ ((K n).galoisEquiv σ)) (ratPrimeIdeal p hp) / (p : ℂ)
                else 0) + z) := Iff.rfl

/-- Definitional unfolding of `HasUniformShortEulerFamily`. -/
public theorem hasUniformShortEulerFamily_def (G : Type*) [Group G] (g : G) :
    HasUniformShortEulerFamily G g ↔
      ∃ (δ C c₁ c₂ : ℝ) (K : ℕ → GaloisRatExtension G) (y : ℕ → ℝ),
        0 < δ ∧ 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
        Tendsto y atTop atTop ∧
        (∀ᶠ n in atTop,
          ∀ (p : ℕ) (hp : p.Prime), (p : ℝ) ≤ y n →
            ratPrimeIdeal p hp ∉ NumberField.Chebotarev.ramifiedPrimes ℚ (K n).field ∧
            ∀ (Q : HeightOneSpectrum (𝓞 (K n).field))
              [Q.asIdeal.LiesOver (ratPrimeIdeal p hp).asIdeal]
              (φ : (K n).field ≃ₐ[ℚ] (K n).field),
              IsArithFrobAt (𝓞 ℚ) φ Q.asIdeal →
                ConjClasses.mk ((K n).galoisEquiv φ) = ConjClasses.mk g) ∧
        ∀ χ ∈ nontrivialIrreducibleCharacters G,
          Tendsto (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))
            atTop atTop ∧
          ∀ᶠ n in atTop,
            y n ≤ (Real.log (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ ∧
            c₁ * Real.log (Real.log
                (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ≤
              Real.log (y n) ∧
            Real.log (y n) ≤
              c₂ * Real.log (Real.log
                (artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)))) ∧
            ∃ z : ℂ, ‖z‖ ≤ C ∧
              artinLFunction ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ)) 1 = Complex.exp
                ((∑ p ∈ (Finset.Icc 1
                    ⌊(Real.log (artinConductor ℚ (K n).field
                      (fun σ ↦ χ ((K n).galoisEquiv σ)))) ^ δ⌋₊).filter Nat.Prime,
                  if hp : p.Prime then
                    artinFrobAvg ℚ (K n).field
                      (fun σ ↦ χ ((K n).galoisEquiv σ)) (ratPrimeIdeal p hp) / (p : ℂ)
                  else 0) + z) := Iff.rfl

/-- A uniform short Euler family for `(G, g)` induces a short Euler family for every nontrivial
irreducible character `χ` of `G`. -/
public theorem HasUniformShortEulerFamily.hasShortEulerFamily {G : Type*} [Group G] {g : G}
    (h : HasUniformShortEulerFamily G g) {χ : G → ℂ} (hχ : χ ∈ nontrivialIrreducibleCharacters G) :
    HasShortEulerFamily G χ g := by
  obtain ⟨δ, C, c₁, c₂, K, y, hδ, hC, hc₁, hc₂, hy, hfrob, hall⟩ := h
  obtain ⟨hq, hχ_ev⟩ := hall χ hχ
  refine ⟨δ, C, c₁, c₂, K, y, hδ, hC, hc₁, hc₂, hq, hy, ?_⟩
  filter_upwards [hfrob, hχ_ev] with n hn_frob ⟨hy_le, hlo, hhi, hexp⟩
  exact ⟨hy_le, hlo, hhi, hn_frob, hexp⟩

/-- When `G` is subsingleton, `HasShortEulerFamily G χ g` fails for every `χ` and `g`. -/
public theorem not_hasShortEulerFamily_of_subsingleton (G : Type*) [Group G] [Subsingleton G]
    (χ : G → ℂ) (g : G) : ¬ HasShortEulerFamily G χ g := fun h ↦ by
  obtain ⟨_, _, _, _, K, _, _, _, _, _, hq, -⟩ := h
  have hconst : (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ χ ((K n).galoisEquiv σ))) =
      fun _ ↦ 1 := by
    funext n
    have hχ_eq : (fun σ : (K n).field ≃ₐ[ℚ] (K n).field ↦ χ ((K n).galoisEquiv σ)) =
        fun _ ↦ χ 1 := funext fun σ ↦ by rw [Subsingleton.elim ((K n).galoisEquiv σ) 1]
    rw [hχ_eq, artinConductor_const]
  rw [hconst] at hq
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hq

/-- On any group `G`, `HasShortEulerFamily G 1 g` fails because `artinConductor ℚ K 1 = 1`. -/
public theorem not_hasShortEulerFamily_one (G : Type*) [Group G] (g : G) :
    ¬ HasShortEulerFamily G 1 g := fun h ↦ by
  obtain ⟨_, _, _, _, K, _, _, _, _, _, hq, -⟩ := h
  have hconst : (fun n ↦ artinConductor ℚ (K n).field (fun σ ↦ (1 : G → ℂ) ((K n).galoisEquiv σ))) =
      fun _ ↦ 1 := funext fun n ↦ by simp
  rw [hconst] at hq
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hq

/-- Extracting `|Real.log ‖L‖ - S.re| ≤ C` from `L = Complex.exp (S + z)` with `‖z‖ ≤ C`. -/
public theorem abs_log_norm_sub_re_le_of_eq_exp {L S z : ℂ} {C : ℝ} (hz : ‖z‖ ≤ C)
    (hL : L = Complex.exp (S + z)) : |Real.log ‖L‖ - S.re| ≤ C := by
  rw [hL, Complex.norm_exp, Real.log_exp, Complex.add_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm z).trans hz

/-- Specialization of `abs_log_norm_sub_re_le_of_eq_exp` to prime-sum short Euler products. -/
public theorem abs_log_norm_sub_sum_re_le_of_eq_exp {L z : ℂ} {C : ℝ} (s : Finset ℕ)
    (f : ∀ p, p.Prime → ℂ) (hz : ‖z‖ ≤ C)
    (hL : L = Complex.exp ((∑ p ∈ s, if hp : p.Prime then f p hp / (p : ℂ) else 0) + z)) :
    |Real.log ‖L‖ - ∑ p ∈ s, if hp : p.Prime then (f p hp).re / (p : ℝ) else 0| ≤ C := by
  refine (abs_log_norm_sub_re_le_of_eq_exp hz hL).trans_eq' ?_
  congr 2; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.Prime
  · rw [dite_eq_left hp, dite_eq_left hp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  · simp [hp]

/-! ### 3. Complex-norm short-sum comparison and iterated-logarithm bounds -/

/-- **Single-cutoff complex-norm comparison** between `∑_{p ≤ X} artinLocalLog p 1` and
`∑_{p ≤ X} artinFrobAvg p / p` for any bounded `χ` (`‖χ g‖ ≤ M`) and any real `X`. -/
public theorem norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {χ : (K ≃ₐ[ℚ] K) → ℂ} {M : ℝ} (hM : ∀ g, ‖χ g‖ ≤ M) (X : ℝ) :
    ‖(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinLocalLog ℚ K χ (ratPrimeIdeal p hp) 1 else 0) -
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
      2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  set S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ p ∈ S,
      ‖(if hp : p.Prime then artinLocalLog ℚ K χ (ratPrimeIdeal p hp) 1 else 0) -
        (if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
        2 * M / (p : ℝ) ^ 2 := fun p hpS ↦ by
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2
    rw [dite_eq_left hp, dite_eq_left hp]
    have hbound := norm_artinLocalLog_sub_div_le ℚ K hM (ratPrimeIdeal p hp)
    rwa [absNorm_ratPrimeIdeal p hp] at hbound
  refine (Finset.sum_le_sum hpt).trans ?_
  have hsub : S ⊆ Finset.Icc 2 (max 2 ⌊X⌋₊) := fun p hpS ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpS).2.two_le,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2.trans (le_max_right _ _)⟩
  have hsum_inv2 : ∑ p ∈ Finset.Icc 2 (max 2 ⌊X⌋₊), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
    have htel (N : ℕ) (hN : 2 ≤ N) :
        ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (N : ℝ) := by
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
        have hst : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; rw [div_sub_div _ _ hk0.ne' hk1.ne', one_mul, mul_one,
            div_le_div_iff₀ (sq_pos_of_pos hk1) (mul_pos hk0 hk1)]; nlinarith
        linarith
    have hle1 := htel (max 2 ⌊X⌋₊) (le_max_left _ _)
    have : (0 : ℝ) ≤ 1 / ((max 2 ⌊X⌋₊ : ℕ) : ℝ) := by positivity
    linarith
  calc ∑ p ∈ S, 2 * M / (p : ℝ) ^ 2
      = (2 * M) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (2 * M) * ∑ p ∈ Finset.Icc 2 (max 2 ⌊X⌋₊), (1 : ℝ) / (p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ (2 * M) * 1 := mul_le_mul_of_nonneg_left hsum_inv2 (by positivity)
    _ = 2 * M := mul_one _

/-- **Single-cutoff complex-norm comparison for irreducible characters**: for every irreducible
character `χ` of `Gal(K / ℚ)` and every real `X`,
`‖∑_{p ≤ X} artinLocalLog p 1 - ∑_{p ≤ X} artinFrobAvg p / p‖ ≤ 2 * (χ 1).re`. -/
public theorem norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le_of_mem_irreducibleCharacters
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {χ : (K ≃ₐ[ℚ] K) → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (K ≃ₐ[ℚ] K)) (X : ℝ) :
    ‖(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinLocalLog ℚ K χ (ratPrimeIdeal p hp) 1 else 0) -
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
      2 * (χ 1).re :=
  norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le (norm_irreducibleCharacter_le hχ) X

/-- **Two-cutoff complex-norm comparison** between `∑_{p ≤ X₁} artinLocalLog p 1` and
`∑_{p ≤ X₂} artinFrobAvg p / p` when `2 ≤ X₁` and `2 ≤ X₂`. -/
public theorem norm_sum_artinLocalLog_sub_sum_artinFrobAvg_two_cutoffs_le
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {χ : (K ≃ₐ[ℚ] K) → ℂ} {M : ℝ} (hM : ∀ g, ‖χ g‖ ≤ M)
    {X₁ X₂ : ℝ} (hX₁ : 2 ≤ X₁) (hX₂ : 2 ≤ X₂) :
    ‖(∑ p ∈ (Finset.Icc 1 ⌊X₁⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinLocalLog ℚ K χ (ratPrimeIdeal p hp) 1 else 0) -
      (∑ p ∈ (Finset.Icc 1 ⌊X₂⌋₊).filter Nat.Prime,
        if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
      2 * M + M * (|Real.log (Real.log X₁) - Real.log (Real.log X₂)| + 60) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  set S₁ := (Finset.Icc 1 ⌊X₁⌋₊).filter Nat.Prime
  set S₂ := (Finset.Icc 1 ⌊X₂⌋₊).filter Nat.Prime
  have hstep1 := norm_sum_artinLocalLog_sub_sum_artinFrobAvg_le hM X₁
  have hstep2 :
      ‖(∑ p ∈ S₁, if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0) -
        (∑ p ∈ S₂, if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
        M * (|Real.log (Real.log X₁) - Real.log (Real.log X₂)| + 60) := by
    have hbound_sub {A B : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hAB : A ≤ B) :
        ‖(∑ p ∈ (Finset.Icc 1 ⌊B⌋₊).filter Nat.Prime,
            if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0) -
          (∑ p ∈ (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime,
            if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0)‖ ≤
          M * (|Real.log (Real.log B) - Real.log (Real.log A)| + 60) := by
      set SA := (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime
      set SB := (Finset.Icc 1 ⌊B⌋₊).filter Nat.Prime
      have hsub : SA ⊆ SB := fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hAB)⟩, hp.2⟩
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]; refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ SB \ SA,
          ‖if hp : p.Prime then artinFrobAvg ℚ K χ (ratPrimeIdeal p hp) / (p : ℂ) else 0‖ ≤
            M * (1 / (p : ℝ)) := fun p hpS ↦ by
        have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpS).1).2
        rw [dite_eq_left hp, norm_div, Complex.norm_natCast, div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right
          (by rw [artinFrobAvg_def]; exact norm_artinFrobAvgPow_le ℚ K hM (ratPrimeIdeal p hp) 1)
          (inv_nonneg.mpr (Nat.cast_nonneg p))
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hM0
      have hsum_eq (Z : ℝ) : ∑ p ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
          EulerProduct.mertensSecondSum Z := by
        rw [EulerProduct.mertensSecondSum_eq]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨h2, hp⟩, fun ⟨h2, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩⟩
      rw [show ∑ p ∈ SB \ SA, (1 : ℝ) / (p : ℝ) =
          EulerProduct.mertensSecondSum B - EulerProduct.mertensSecondSum A by
        rw [← hsum_eq B, ← hsum_eq A, ← Finset.sum_sdiff hsub]; ring]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h30 {Z : ℝ} (hZ : 2 ≤ Z) : |EulerProduct.mertensSecondSum Z - Real.log (Real.log Z) -
          EulerProduct.meisselMertensConstant| ≤ 30 :=
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hZ).trans
          ((div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hlog2.trans
            (Real.log_le_log (by norm_num) hZ)))).mpr
            (by linarith [Real.log_le_log (by norm_num) hZ]))
      have hBA := abs_le.mp (h30 hB); have hAA := abs_le.mp (h30 hA)
      linarith [le_abs_self (Real.log (Real.log B) - Real.log (Real.log A))]
    rcases le_total X₁ X₂ with h12 | h21
    · rw [norm_sub_rev]; simpa [abs_sub_comm] using hbound_sub hX₁ hX₂ h12
    · exact hbound_sub hX₂ hX₁ h21
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hstep1 hstep2)

/-- Iterated-logarithm comparison bound for `a₁ * log D ≤ log q ≤ a₂ * log D`. -/
public theorem abs_log_log_log_sub_rpow_le {a₁ a₂ δ D q : ℝ}
    (ha₁_pos : 0 < a₁) (ha₁_le : a₁ ≤ 1) (ha₂_ge : 1 ≤ a₂) (hδ : 0 < δ)
    (hD : Real.exp 2 ≤ D) (hq : Real.exp 2 ≤ q)
    (hlo : a₁ * Real.log D ≤ Real.log q) (hhi : Real.log q ≤ a₂ * Real.log D) :
    |Real.log (Real.log (Real.log D)) - Real.log (Real.log ((Real.log q) ^ δ))| ≤
      |Real.log δ| + 2 * (Real.log a₂ - Real.log a₁) := by
  have hlogD_ge2 : 2 ≤ Real.log D := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hD
  have hlogq_ge2 : 2 ≤ Real.log q := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hq
  have hlogD_pos : 0 < Real.log D := by linarith
  have hlogq_pos : 0 < Real.log q := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hllD_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log D) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) hlogD_ge2)
  have hllq_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log q) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) hlogq_ge2)
  have hllq_pos : 0 < Real.log (Real.log q) := by linarith
  have hdiff_ll : |Real.log (Real.log q) - Real.log (Real.log D)| ≤ Real.log a₂ - Real.log a₁ := by
    have h1 : Real.log (Real.log q) ≤ Real.log a₂ + Real.log (Real.log D) := by
      rw [← Real.log_mul (by linarith) hlogD_pos.ne']; exact Real.log_le_log hlogq_pos hhi
    have h2 : Real.log a₁ + Real.log (Real.log D) ≤ Real.log (Real.log q) := by
      rw [← Real.log_mul ha₁_pos.ne' hlogD_pos.ne']; exact Real.log_le_log (by positivity) hlo
    rw [abs_le]
    constructor <;> linarith [Real.log_nonpos ha₁_pos.le ha₁_le, Real.log_nonneg ha₂_ge]
  have hdiff_lll : |Real.log (Real.log (Real.log D)) - Real.log (Real.log (Real.log q))| ≤
      2 * (Real.log a₂ - Real.log a₁) := by
    have hstep (u v : ℝ) (hu : (1 / 2 : ℝ) ≤ u) (hv : (1 / 2 : ℝ) ≤ v) :
        Real.log u - Real.log v ≤ 2 * |u - v| := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < u / v by positivity)
      have h2 : u / v - 1 = (u - v) / v := by field_simp [show v ≠ 0 by linarith]
      have h3 : (u - v) / v ≤ |u - v| / (1 / 2) :=
        (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hv)
      linarith
    rw [abs_le]; refine ⟨by linarith [hstep _ _ hllq_ge hllD_ge], ?_⟩
    have := hstep _ _ hllD_ge hllq_ge; rw [abs_sub_comm] at this; linarith
  rw [Real.log_rpow hlogq_pos, Real.log_mul hδ.ne' hllq_pos.ne',
    show Real.log (Real.log (Real.log D)) - (Real.log δ + Real.log (Real.log (Real.log q))) =
      (Real.log (Real.log (Real.log D)) - Real.log (Real.log (Real.log q))) + (-Real.log δ) by ring]
  calc |(Real.log (Real.log (Real.log D)) - Real.log (Real.log (Real.log q))) + (-Real.log δ)|
      ≤ |Real.log (Real.log (Real.log D)) - Real.log (Real.log (Real.log q))| + |-Real.log δ| :=
        abs_add_le _ _
    _ = |Real.log (Real.log (Real.log D)) - Real.log (Real.log (Real.log q))| + |Real.log δ| := by
        rw [abs_neg]
    _ ≤ |Real.log δ| + 2 * (Real.log a₂ - Real.log a₁) := by linarith

/-! ### 4. `AlgEquiv`-invariance and fixed-field descent for Artin invariants -/

private theorem mapRingEquiv_autCongr_smul {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) (σ : E₁ ≃ₐ[ℚ] E₁) (y : 𝓞 E₁) :
    (AlgEquiv.autCongr e σ) • NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv y =
      NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv (σ • y) := by
  apply NumberField.RingOfIntegers.ext
  change (AlgEquiv.autCongr e σ) (e (y : E₁)) = e (σ (y : E₁)); simp

private def mapPrimeOverAlgEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) (Q₁ : HeightOneSpectrum (𝓞 E₁)) :
    HeightOneSpectrum (𝓞 E₂) :=
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  ⟨Ideal.map eO.toRingHom Q₁.asIdeal, Ideal.map_isPrime_of_equiv eO, fun hbot ↦ Q₁.ne_bot (by
    rw [← Ideal.comap_map_of_bijective eO.toRingHom eO.bijective (I := Q₁.asIdeal), hbot]
    exact Ideal.comap_bot_of_injective _ eO.injective)⟩

private theorem mapPrimeOverAlgEquiv_liesOver {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) {𝔭 : HeightOneSpectrum (𝓞 ℚ)}
    (Q₁ : HeightOneSpectrum (𝓞 E₁)) [Q₁.asIdeal.LiesOver 𝔭.asIdeal] :
    (mapPrimeOverAlgEquiv e Q₁).asIdeal.LiesOver 𝔭.asIdeal := by
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  rw [Ideal.liesOver_iff, Ideal.under_def]; ext x
  change _ ↔ algebraMap (𝓞 ℚ) (𝓞 E₂) x ∈ Ideal.map eO.toRingHom Q₁.asIdeal
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]; constructor
  · intro hx
    refine ⟨algebraMap (𝓞 ℚ) (𝓞 E₁) x, (Ideal.mem_of_liesOver Q₁.asIdeal 𝔭.asIdeal x).mp hx, ?_⟩
    apply NumberField.RingOfIntegers.ext
    change e (algebraMap ℚ E₁ (x : ℚ)) = algebraMap ℚ E₂ (x : ℚ); exact e.commutes (x : ℚ)
  · rintro ⟨y, hy, hxy⟩
    have hy_eq : y = algebraMap (𝓞 ℚ) (𝓞 E₁) x := eO.injective (by
      rw [show eO y = eO.toRingHom y from rfl, hxy]; apply NumberField.RingOfIntegers.ext
      change algebraMap ℚ E₂ (x : ℚ) = e (algebraMap ℚ E₁ (x : ℚ)); exact (e.commutes (x : ℚ)).symm)
    exact (Ideal.mem_of_liesOver Q₁.asIdeal 𝔭.asIdeal x).mpr (hy_eq ▸ hy)

/-- Transporting `artinFrobAvgPow` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinFrobAvgPow_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂))
    (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ) :
    artinFrobAvgPow ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) 𝔭 m =
      artinFrobAvgPow ℚ E₂ χ 𝔭 m := by
  have hχ1 : (fun σ : E₁ ≃ₐ[ℚ] E₁ ↦ χ (AlgEquiv.autCongr e σ)) ∈
      TauCeti.ClassFunction ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    TauCeti.ClassFunction.mem_iff.mpr fun g x ↦ by
      simp only [map_mul, map_inv]; exact TauCeti.ClassFunction.mem_iff.mp hχ _ _
  obtain ⟨Q₁, hQ₁⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E₁) 𝔭
  have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQ₁).symm⟩
  obtain ⟨φ₁, hφ₁⟩ := NumberField.exists_isArithFrobAt ℚ Q₁.asIdeal Q₁.ne_bot
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q₂ := mapPrimeOverAlgEquiv e Q₁
  have hQ₂_lies : Q₂.asIdeal.LiesOver 𝔭.asIdeal := mapPrimeOverAlgEquiv_liesOver e Q₁
  have hφ₂ : IsArithFrobAt (𝓞 ℚ) (AlgEquiv.autCongr e φ₁) Q₂.asIdeal := fun x ↦ by
    have hcard : Nat.card (𝓞 ℚ ⧸ Q₂.asIdeal.under (𝓞 ℚ)) =
        Nat.card (𝓞 ℚ ⧸ Q₁.asIdeal.under (𝓞 ℚ)) := by
      rw [hQ₂_lies.over.symm, (inferInstance : Q₁.asIdeal.LiesOver 𝔭.asIdeal).over.symm]
    rw [hcard]; obtain ⟨y, rfl⟩ := eO.surjective x
    have hmap : eO (φ₁ • y - y ^ Nat.card (𝓞 ℚ ⧸ Q₁.asIdeal.under (𝓞 ℚ))) ∈ Q₂.asIdeal :=
      Ideal.mem_map_of_mem eO.toRingHom (hφ₁ y)
    rwa [map_sub, map_pow, ← mapRingEquiv_autCongr_smul e φ₁ y] at hmap
  rw [artinFrobAvgPow_eq_of_isArithFrobAt ℚ E₁ hχ1 Q₁ hφ₁ m,
    artinFrobAvgPow_eq_of_isArithFrobAt ℚ E₂ hχ Q₂ hφ₂ m]
  let eI : Q₁.asIdeal.inertia (E₁ ≃ₐ[ℚ] E₁) ≃ Q₂.asIdeal.inertia (E₂ ≃ₐ[ℚ] E₂) :=
    { toFun := fun j ↦ ⟨AlgEquiv.autCongr e j.1, Ideal.mem_inertia.mpr fun x ↦ by
        obtain ⟨y, rfl⟩ := eO.surjective x
        have hmap : eO (j.1 • y - y) ∈ Q₂.asIdeal :=
          Ideal.mem_map_of_mem eO.toRingHom ((Ideal.mem_inertia.mp j.2) y)
        rwa [map_sub, ← mapRingEquiv_autCongr_smul e j.1 y] at hmap⟩
      invFun := fun j ↦ ⟨AlgEquiv.autCongr e.symm j.1, Ideal.mem_inertia.mpr fun y ↦ by
        have hj : j.1 • eO y - eO y ∈ Ideal.map eO.toRingHom Q₁.asIdeal :=
          (Ideal.mem_inertia.mp j.2) (eO y)
        rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hj
        obtain ⟨z, hz, hze⟩ := hj
        have hzy : z = (AlgEquiv.autCongr e.symm j.1) • y - y := eO.injective (by
          rw [show eO z = eO.toRingHom z from rfl, hze, map_sub,
            ← mapRingEquiv_autCongr_smul e (AlgEquiv.autCongr e.symm j.1) y]
          congr 2; ext w; simp)
        rwa [← hzy]⟩
      left_inv := fun j ↦ by ext x; simp
      right_inv := fun j ↦ by ext x; simp }
  let _ : Fintype (Q₁.asIdeal.inertia (E₁ ≃ₐ[ℚ] E₁)) := Fintype.ofFinite _
  let _ : Fintype (Q₂.asIdeal.inertia (E₂ ≃ₐ[ℚ] E₂)) := Fintype.ofFinite _
  rw [Nat.card_congr eI]; congr 1; refine Fintype.sum_equiv eI _ _ fun j ↦ ?_
  change χ (AlgEquiv.autCongr e (φ₁ ^ m * j.1)) =
    χ ((AlgEquiv.autCongr e φ₁) ^ m * AlgEquiv.autCongr e j.1)
  rw [map_mul, map_pow]

/-- Transporting `artinLocalLog` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinLocalLog_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂)) (𝔭 : HeightOneSpectrum (𝓞 ℚ)) (s : ℂ) :
    artinLocalLog ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) 𝔭 s = artinLocalLog ℚ E₂ χ 𝔭 s := by
  rw [artinLocalLog_def, artinLocalLog_def]
  exact tsum_congr fun m ↦ by rw [artinFrobAvgPow_eq_of_algEquiv e hχ 𝔭 (m + 1)]

/-- Transporting `artinLFunction` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinLFunction_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ (E₂ ≃ₐ[ℚ] E₂)) (s : ℂ) :
    artinLFunction ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) s = artinLFunction ℚ E₂ χ s := by
  have hχ1 : (fun σ : E₁ ≃ₐ[ℚ] E₁ ↦ χ (AlgEquiv.autCongr e σ)) ∈
      TauCeti.virtualCharacters ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    TauCeti.comp_mem_virtualCharacters (AlgEquiv.autCongr e).toMonoidHom hχ
  have hχ_cls := TauCeti.virtualCharacters_le_classFunction hχ
  refine congrFun (TauCeti.eq_of_meromorphicNFOn_of_eqOn_halfPlane (σ := 1)
    (artinLFunction_meromorphicNFOn ℚ E₁ _) (artinLFunction_meromorphicNFOn ℚ E₂ χ) fun z hz ↦ ?_) s
  rw [(artinLFunction_eq_exp_tsum_artinLocalLog ℚ E₁ hχ1 hz).2,
    (artinLFunction_eq_exp_tsum_artinLocalLog ℚ E₂ hχ hz).2]
  exact congrArg Complex.exp (tsum_congr fun 𝔭 ↦ artinLocalLog_eq_of_algEquiv e hχ_cls 𝔭 z)

/-- Transporting `artinConductorRatExp` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinConductorRatExp_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂)) (𝔭 : HeightOneSpectrum (𝓞 ℚ)) :
    artinConductorRatExp ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) 𝔭 =
      artinConductorRatExp ℚ E₂ χ 𝔭 := by
  have hχ1 : (fun σ : E₁ ≃ₐ[ℚ] E₁ ↦ χ (AlgEquiv.autCongr e σ)) ∈
      TauCeti.ClassFunction ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    TauCeti.ClassFunction.mem_iff.mpr fun g x ↦ by
      simp only [map_mul, map_inv]; exact TauCeti.ClassFunction.mem_iff.mp hχ _ _
  obtain ⟨Q₁, hQ₁⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 E₁) 𝔭
  have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQ₁).symm⟩
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q₂ := mapPrimeOverAlgEquiv e Q₁
  have _ : Q₂.asIdeal.LiesOver 𝔭.asIdeal := mapPrimeOverAlgEquiv_liesOver e Q₁
  have hmem (i : ℕ) (σ : E₁ ≃ₐ[ℚ] E₁) :
      σ ∈ Q₁.asIdeal.ramificationGroup (E₁ ≃ₐ[ℚ] E₁) i ↔
        AlgEquiv.autCongr e σ ∈ Q₂.asIdeal.ramificationGroup (E₂ ≃ₐ[ℚ] E₂) i := by
    have hpow : Q₂.asIdeal ^ (i + 1) = Ideal.map eO.toRingHom (Q₁.asIdeal ^ (i + 1)) :=
      (Ideal.map_pow eO.toRingHom Q₁.asIdeal (i + 1)).symm
    rw [Ideal.mem_ramificationGroup_iff, Ideal.mem_ramificationGroup_iff, hpow]; constructor
    · intro h x; obtain ⟨y, rfl⟩ := eO.surjective x
      rw [mapRingEquiv_autCongr_smul e σ y, ← map_sub]
      exact Ideal.mem_map_of_mem eO.toRingHom (h y)
    · intro h y; have hm := h (eO y)
      rw [mapRingEquiv_autCongr_smul e σ y, ← map_sub,
        Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hm
      obtain ⟨z, hz, hze⟩ := hm; rwa [← eO.injective hze]
  let eR (i : ℕ) : Q₁.asIdeal.ramificationGroup (E₁ ≃ₐ[ℚ] E₁) i ≃
      Q₂.asIdeal.ramificationGroup (E₂ ≃ₐ[ℚ] E₂) i :=
    { toFun := fun σ ↦ ⟨AlgEquiv.autCongr e σ.1, (hmem i σ.1).mp σ.2⟩
      invFun := fun τ ↦ ⟨AlgEquiv.autCongr e.symm τ.1,
        (hmem i _).mpr (by rw [← AlgEquiv.autCongr_symm, MulEquiv.apply_symm_apply]; exact τ.2)⟩
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  rw [artinConductorRatExp_eq_artinConductorRatExpAt hχ1 𝔭 Q₁,
    artinConductorRatExp_eq_artinConductorRatExpAt hχ 𝔭 Q₂,
    artinConductorRatExpAt_def, artinConductorRatExpAt_def, Nat.card_congr (eR 0)]
  refine congrArg _ (finsum_congr fun i ↦ ?_); rw [← finsum_comp_equiv (eR i)]
  exact finsum_congr fun σ ↦ by rw [map_one]; rfl

/-- Transporting `artinConductor` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinConductor_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂)) :
    artinConductor ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) = artinConductor ℚ E₂ χ := by
  rw [artinConductor_def, artinConductor_def]
  exact finprod_congr fun 𝔭 ↦ by rw [artinConductorRatExp_eq_of_algEquiv e hχ 𝔭]

/-- Transporting `artinLeadingCoeff` along a `ℚ`-algebra equivalence `e : E₁ ≃ₐ[ℚ] E₂`. -/
public theorem artinLeadingCoeff_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [IsGalois ℚ E₁] [IsGalois ℚ E₂]
    (e : E₁ ≃ₐ[ℚ] E₂) {χ : (E₂ ≃ₐ[ℚ] E₂) → ℂ}
    (hχ : χ ∈ TauCeti.virtualCharacters ℂ (E₂ ≃ₐ[ℚ] E₂)) :
    artinLeadingCoeff ℚ E₁ (fun σ ↦ χ (AlgEquiv.autCongr e σ)) = artinLeadingCoeff ℚ E₂ χ := by
  let _ : Fintype (E₁ ≃ₐ[ℚ] E₁) := Fintype.ofFinite _
  let _ : Fintype (E₂ ≃ₐ[ℚ] E₂) := Fintype.ofFinite _
  let χ₁ : (E₁ ≃ₐ[ℚ] E₁) → ℂ := fun σ ↦ χ (AlgEquiv.autCongr e σ)
  have hχ₁ : χ₁ ∈ TauCeti.virtualCharacters ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    TauCeti.comp_mem_virtualCharacters (AlgEquiv.autCongr e).toMonoidHom hχ
  let f₂ : TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂) :=
    ⟨χ, TauCeti.virtualCharacters_le_classFunction hχ⟩
  let f₁ : TauCeti.ClassFunction ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    ⟨χ₁, TauCeti.virtualCharacters_le_classFunction hχ₁⟩
  let c₁ : TauCeti.ClassFunction ℂ (E₁ ≃ₐ[ℚ] E₁) :=
    ⟨fun _ ↦ 1, TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩
  let c₂ : TauCeti.ClassFunction ℂ (E₂ ≃ₐ[ℚ] E₂) :=
    ⟨fun _ ↦ 1, TauCeti.ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩
  obtain ⟨m, hm⟩ := TauCeti.exists_characterPairing_eq_intCast (f₁ := f₂) (f₂ := c₂)
    hχ TauCeti.one_mem_virtualCharacters
  have hm₂ : (m : ℂ) = artinTrivInner ℚ E₂ χ :=
    hm ▸ (artinTrivInner_eq_characterPairing ℚ E₂ f₂).symm
  have hpair_eq : TauCeti.ClassFunction.characterPairing f₁ c₁ =
      TauCeti.ClassFunction.characterPairing f₂ c₂ := by
    rw [TauCeti.ClassFunction.characterPairing_apply, TauCeti.ClassFunction.characterPairing_apply,
      Nat.card_congr (AlgEquiv.autCongr e).toEquiv]
    exact congrArg _ (Fintype.sum_equiv (AlgEquiv.autCongr e).toEquiv _ _ fun σ ↦ by
      simp [f₁, f₂, c₁, c₂, χ₁])
  have hm₁ : (m : ℂ) = artinTrivInner ℚ E₁ χ₁ := by
    rw [← hm, ← hpair_eq]; exact (artinTrivInner_eq_characterPairing ℚ E₁ f₁).symm
  exact tendsto_nhds_unique (tendsto_sub_one_pow_mul_artinLFunction ℚ E₁ hχ₁ hm₁)
    ((tendsto_sub_one_pow_mul_artinLFunction ℚ E₂ hχ hm₂).congr fun s ↦ by
      rw [artinLFunction_eq_of_algEquiv e hχ s])

/-- Descend a nontrivial irreducible character `χ` of `G` to a faithful irreducible character
`χbar` on `G ⧸ N` (`N = ker ρ_χ ⊴ G`, `N ≠ ⊤`) and identify `Gal(K^N / ℚ) ≃* G ⧸ N`. -/
public theorem descend_irreducibleCharacter_to_fixedField {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (e : (K ≃ₐ[ℚ] K) ≃* G)
    {χ : G → ℂ} (hχ : χ ∈ nontrivialIrreducibleCharacters G) :
    ∃ (N : Subgroup G) (_ : N.Normal) (_ : N ≠ ⊤)
      (eQ : (IntermediateField.fixedField (N.comap e.toMonoidHom) ≃ₐ[ℚ]
        IntermediateField.fixedField (N.comap e.toMonoidHom)) ≃* (G ⧸ N))
      (χbar : (G ⧸ N) → ℂ),
      χbar ∈ faithfulIrreducibleCharacters (G ⧸ N) ∧
      (∀ g : G, χ g = χbar (QuotientGroup.mk g)) ∧
      (∀ σ : K ≃ₐ[ℚ] K, χ (e σ) = χbar (eQ (AlgEquiv.restrictNormalHom
        (IntermediateField.fixedField (N.comap e.toMonoidHom)) σ))) := by
  obtain ⟨hχ_irr, hχ_ne1⟩ := mem_nontrivialIrreducibleCharacters_iff.mp hχ
  obtain ⟨d, ρ, hρ_irr, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ_irr
  set N : Subgroup G := ρ.ker
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    have hρ1 (g : G) : ρ g = 1 :=
      MonoidHom.mem_ker.mp (show g ∈ N by rw [htop]; exact Subgroup.mem_top g)
    have hdim1 : Module.finrank ℂ (Fin d → ℂ) = 1 := by
      have _ : Nontrivial (Fin d → ℂ) := by
        by_contra hss; rw [not_nontrivial_iff_subsingleton] at hss
        exact hρ_irr.bot_ne_top (Subrepresentation.ext (Subsingleton.elim _ _))
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
      let W : Subrepresentation ρ :=
        { toSubmodule := Submodule.span ℂ {v}
          apply_mem_toSubmodule := fun g _ hw ↦ by rw [hρ1 g]; simpa using hw }
      have hW_ne : W ≠ ⊥ := fun hbot ↦ by
        have hEq : W.toSubmodule = (⊥ : Submodule ℂ (Fin d → ℂ)) :=
          congrArg Subrepresentation.toSubmodule hbot
        have hmem : v ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) :=
          hEq ▸ Submodule.subset_span (Set.mem_singleton v)
        exact hv (by simpa using hmem)
      have hspan_top : Submodule.span ℂ {v} = ⊤ :=
        congrArg Subrepresentation.toSubmodule ((hρ_irr.eq_bot_or_eq_top W).resolve_left hW_ne)
      rw [← finrank_top (R := ℂ) (M := Fin d → ℂ), ← hspan_top, finrank_span_singleton hv]
    refine hχ_ne1 (funext fun g ↦ ?_)
    simp only [Representation.character, hρ1 g, Pi.one_apply]
    change LinearMap.trace ℂ (Fin d → ℂ) (1 : Module.End ℂ (Fin d → ℂ)) = 1
    rw [LinearMap.trace_one, hdim1, Nat.cast_one]
  let ρbar : Representation ℂ (G ⧸ N) (Fin d → ℂ) :=
    QuotientGroup.lift N ρ (fun _ hg ↦ MonoidHom.mem_ker.mp hg)
  have hρbar_inj : Function.Injective ρbar := by
    rw [injective_iff_map_eq_one]; intro q hq; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr (MonoidHom.mem_ker.mpr hq)
  have hρbar_irr : ρbar.IsIrreducible :=
    (isIrreducible_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      fun _ ↦ rfl).mp hρ_irr
  have hχbar_mem : ρbar.character ∈ faithfulIrreducibleCharacters (G ⧸ N) :=
    mem_faithfulIrreducibleCharacters_iff.mpr
      ⟨TauCeti.mem_irreducibleCharacters_iff.mpr ⟨d, ρbar, hρbar_irr, rfl⟩, fun q hq ↦
        hρbar_inj ((MonoidHom.mem_ker.mp
          ((Representation.mem_ker_iff_char_eq ρbar (isOfFinOrder_of_finite q)).mpr hq)).trans
          (map_one ρbar).symm)⟩
  let NK : Subgroup (K ≃ₐ[ℚ] K) := N.comap e.toMonoidHom
  have _ : NK.Normal := inferInstance
  let _ : IsGalois ℚ (IntermediateField.fixedField NK) := IsGalois.of_fixedField_normal_subgroup NK
  let π_res := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) (IntermediateField.fixedField NK)
  have hker_res : π_res.ker = NK := by
    have hfix : π_res.ker = IntermediateField.fixingSubgroup (IntermediateField.fixedField NK) := by
      ext σ; rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.ext_iff]
      exact ⟨fun h x hx ↦ by
          simpa [π_res, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using
            congrArg Subtype.val (h ⟨x, hx⟩),
        fun h ⟨x, hx⟩ ↦ Subtype.ext (by
          simpa [π_res, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using
            h x hx)⟩
    rw [hfix, IntermediateField.fixingSubgroup_fixedField]
  let φ_quot : (K ≃ₐ[ℚ] K) →* (G ⧸ N) := (QuotientGroup.mk' N).comp e.toMonoidHom
  have hker_φ : φ_quot.ker = NK := by ext σ; exact QuotientGroup.eq_one_iff (e σ)
  let e1 := (QuotientGroup.quotientMulEquivOfEq hker_res.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π_res (AlgEquiv.restrictNormalHom_surjective K))
  let e2 := (QuotientGroup.quotientMulEquivOfEq hker_φ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ_quot
      ((QuotientGroup.mk'_surjective N).comp e.surjective))
  let eQ := e1.symm.trans e2
  have heQ_comm (σ : K ≃ₐ[ℚ] K) : eQ (π_res σ) = QuotientGroup.mk (e σ) := by
    have h1 : e1 (QuotientGroup.mk σ) = π_res σ := rfl
    rw [← h1]; change e2 (e1.symm (e1 (QuotientGroup.mk σ))) = _; rw [e1.symm_apply_apply]; rfl
  exact ⟨N, inferInstance, hN_ne_top, eQ, ρbar.character, hχbar_mem, fun _ ↦ rfl, fun σ ↦ by
    rw [heQ_comm σ]; rfl⟩

/-- For any subgroup `NK ≤ Gal(K / ℚ)`, `|d_{K^{NK}}| ≤ |d_K|` by discriminant tower
divisibility. -/
public theorem natAbs_discr_fixedField_le {K : Type*} [Field K] [NumberField K]
    (NK : Subgroup (K ≃ₐ[ℚ] K)) :
    (NumberField.discr (IntermediateField.fixedField NK)).natAbs ≤
      (NumberField.discr K).natAbs := by
  let L := IntermediateField.fixedField NK
  refine Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) ?_
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) K (𝓞 K)]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (Module.finrank_pos (R := L) (M := K)).ne') _

/-- **Unified Artin-invariant transfer across fixed-field descent and `AlgEquiv`**: transfers
`|d_{Llift}| ≤ |d_K|`, `artinLFunction` at `1`, `artinLeadingCoeff`, `artinConductor`, all local
logarithms `artinLocalLog`, and conductor–discriminant log bounds between `K` and `Llift`. -/
public theorem transfer_artin_and_discr_of_algEquiv {G : Type*} [Group G] [Finite G]
    {K Llift : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field Llift] [NumberField Llift] [IsGalois ℚ Llift]
    (e : (K ≃ₐ[ℚ] K) ≃* G) (N : Subgroup G) [N.Normal]
    (eQ : (IntermediateField.fixedField (N.comap e.toMonoidHom) ≃ₐ[ℚ]
      IntermediateField.fixedField (N.comap e.toMonoidHom)) ≃* (G ⧸ N))
    {χ : G → ℂ} {χbar : (G ⧸ N) → ℂ}
    (hχbar_faith : χbar ∈ faithfulIrreducibleCharacters (G ⧸ N))
    (hχ_eq_res : ∀ σ : K ≃ₐ[ℚ] K, χ (e σ) = χbar (eQ (AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField (N.comap e.toMonoidHom)) σ)))
    (eLift : IntermediateField.fixedField (N.comap e.toMonoidHom) ≃ₐ[ℚ] Llift) :
    let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
    let χL : (Llift ≃ₐ[ℚ] Llift) → ℂ := fun τ ↦ χbar (eQ (AlgEquiv.autCongr eLift.symm τ))
    (NumberField.discr Llift).natAbs ≤ (NumberField.discr K).natAbs ∧
    artinLFunction ℚ K χK 1 = artinLFunction ℚ Llift χL 1 ∧
    artinLeadingCoeff ℚ K χK = artinLeadingCoeff ℚ Llift χL ∧
    artinConductor ℚ K χK = artinConductor ℚ Llift χL ∧
    (∀ (p : ℕ) (hp : p.Prime), artinLocalLog ℚ K χK (ratPrimeIdeal p hp) 1 =
      artinLocalLog ℚ Llift χL (ratPrimeIdeal p hp) 1) ∧
    (Nat.card G : ℝ)⁻¹ * Real.log ((NumberField.discr Llift).natAbs : ℝ) ≤
      Real.log (artinConductor ℚ K χK) ∧
    Real.log (artinConductor ℚ K χK) ≤ Real.log ((NumberField.discr Llift).natAbs : ℝ) := by
  obtain ⟨hχbar_irr, hχbar_f⟩ := mem_faithfulIrreducibleCharacters_iff.mp hχbar_faith
  let NK : Subgroup (K ≃ₐ[ℚ] K) := N.comap e.toMonoidHom
  have _ : NK.Normal := inferInstance
  let Fsub := IntermediateField.fixedField NK
  let _ : IsGalois ℚ Fsub := IsGalois.of_fixedField_normal_subgroup NK
  let _ : IsScalarTower ℚ Fsub K := Fsub.isScalarTower_mid'
  let χK : (K ≃ₐ[ℚ] K) → ℂ := fun σ ↦ χ (e σ)
  let χF : (Fsub ≃ₐ[ℚ] Fsub) → ℂ := fun τ ↦ χbar (eQ τ)
  let χL : (Llift ≃ₐ[ℚ] Llift) → ℂ := fun τ ↦ χbar (eQ (AlgEquiv.autCongr eLift.symm τ))
  have hχF_eq : χK = χF ∘ AlgEquiv.restrictNormalHom Fsub := funext hχ_eq_res
  have hχF_irr := comp_mem_irreducibleCharacters eQ hχbar_irr
  have hχF_virt := mem_virtualCharacters_of_mem_representationCharacters
    (irreducibleCharacters_subset_representationCharacters _ hχF_irr)
  have hχF_cls := TauCeti.virtualCharacters_le_classFunction hχF_virt
  have hχL_virt : χL ∈ TauCeti.virtualCharacters ℂ (Llift ≃ₐ[ℚ] Llift) :=
    TauCeti.comp_mem_virtualCharacters (AlgEquiv.autCongr eLift.symm).toMonoidHom hχF_virt
  have hχL_cls : χL ∈ TauCeti.ClassFunction ℂ (Llift ≃ₐ[ℚ] Llift) :=
    TauCeti.virtualCharacters_le_classFunction hχL_virt
  have hχF_from_L : χF = fun τ ↦ χL (AlgEquiv.autCongr eLift τ) := funext fun τ ↦ by
    dsimp only [χF, χL]; rw [← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply]
  have hDL_eq_DF : (NumberField.discr Llift).natAbs = (NumberField.discr Fsub).natAbs := by
    rw [NumberField.discr_eq_discr_of_algEquiv _ eLift.symm]
  have hcond_eq : artinConductor ℚ K χK = artinConductor ℚ Fsub χF :=
    (congrArg (artinConductor ℚ K) hχF_eq).trans
      (artinConductor_comp_restrictNormalHom_fixedField NK hχF_cls)
  have hχF_faith : ∀ τ : Fsub ≃ₐ[ℚ] Fsub, χF τ = χF 1 → τ = 1 := fun τ hτ ↦
    eQ.injective (by
      rw [map_one]; exact hχbar_f (eQ τ) (by dsimp only [χF] at hτ; rwa [map_one] at hτ))
  have hcardF_le : Nat.card (Fsub ≃ₐ[ℚ] Fsub) ≤ Nat.card G := by
    rw [Nat.card_congr eQ.toEquiv, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  refine ⟨by rw [hDL_eq_DF]; exact natAbs_discr_fixedField_le NK, ?_, ?_, ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · exact (congrArg (fun f ↦ artinLFunction ℚ K f 1) hχF_eq).trans
      ((artinLFunction_inflate ℚ K NK hχF_virt 1).trans
        ((congrArg (fun f ↦ artinLFunction ℚ Fsub f 1) hχF_from_L).trans
          (artinLFunction_eq_of_algEquiv eLift hχL_virt 1)))
  · exact (congrArg (artinLeadingCoeff ℚ K) hχF_eq).trans
      ((artinLeadingCoeff_inflate ℚ K NK hχF_virt).trans
        ((congrArg (artinLeadingCoeff ℚ Fsub) hχF_from_L).trans
          (artinLeadingCoeff_eq_of_algEquiv eLift hχL_virt)))
  · exact hcond_eq.trans ((congrArg (artinConductor ℚ Fsub) hχF_from_L).trans
      (artinConductor_eq_of_algEquiv eLift hχL_cls))
  · exact (congrArg (fun f ↦ artinLocalLog ℚ K f (ratPrimeIdeal p hp) 1) hχF_eq).trans
      ((artinLocalLog_inflate ℚ K NK hχF_cls (ratPrimeIdeal p hp) 1).trans
        ((congrArg (fun f ↦ artinLocalLog ℚ Fsub f (ratPrimeIdeal p hp) 1) hχF_from_L).trans
          (artinLocalLog_eq_of_algEquiv eLift hχL_cls (ratPrimeIdeal p hp) 1)))
  · rw [hcond_eq, hDL_eq_DF]
    have hD_nn : 0 ≤ Real.log ((NumberField.discr Fsub).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero Fsub)))
    exact (mul_le_mul_of_nonneg_right
        (inv_anti₀ (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hcardF_le)) hD_nn).trans
      (card_inv_mul_log_natAbs_discr_le_log_artinConductor_of_faithful_irreducible
        hχF_irr hχF_faith)
  · rw [hcond_eq, hDL_eq_DF]; exact log_artinConductor_le_log_natAbs_discr hχF_irr

end PaperLib
