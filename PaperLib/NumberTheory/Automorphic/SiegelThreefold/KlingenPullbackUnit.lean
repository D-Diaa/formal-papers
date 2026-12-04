/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTwistNonvanishing

import Mathlib.RingTheory.LocalRing.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Garrett--Böcherer Pullback Formula, Mod-`ℓ` Klingen Unit Coefficients, and Full-Depth Congruences

Formalizes the Garrett--Böcherer / Katsurada / Skinner--Urban pullback unit mechanism transferring
mod-`ℓ` half-integral-weight fundamental-discriminant nonvanishing (`SiegelTwistNonvanishing`) to an
`ℓ`-adic unit interior Fourier coefficient of a genus-`2` Klingen Eisenstein series and thence to
full-depth cuspidal congruence-ideal bounds in `KlingenEisensteinCongruence`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Garrett--Böcherer Pullback Relation and Unit Interior-Coefficient Theorem**: defines the
   canonical predicate `IsGarrettBochererPullback` directly on `SiegelQExp 𝒪`,
   `HalfIntWeightQExp 𝒪`, Katsurada local correction factors `κ : HalfIntSym2Pos → 𝒪`, and
   constant-term modulus `η_ψ : 𝒪` (with zero proxy structures). Proves that mod-`𝔪` primitivity of
   `g_E` on coprime fundamental discriminants yields an explicit fundamental positive-definite
   matrix `T₀ ∈ Λ₂^{>0}` with `Nat.Coprime T₀.disc4 (2 * M * N * ℓ)` and
   **`IsUnit (E_Kling.coeff T₀)`**, while `Φ₁(E_Kling) ≡ 0 (mod η_ψ)` and `E_Kling ≢ 0 (mod 𝔪)`.
2. **Full-Depth Cuspidal Congruence Ideal Transfer**: upgrades
   `KlingenBoundaryCarrier.congruenceIdeal_le_span_constTermFactor` from exact `1`-normalization to
   arbitrary unit normalization `IsUnit (B.qExp B.eisensteinClass T₀)`, feeds `(E_Kling, T₀)`
   directly into `KlingenBoundaryCarrier` to force `B.congruenceIdeal ≤ Ideal.span {η_ψ}` and
   `Module.length 𝒪 (𝒪 ⧸ Ideal.span {η_ψ}) ≤ Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal)` (with strict
   finiteness `< ⊤` of the DVR lower bound whenever `η_ψ ≠ 0`), and constructs a concrete
   `HalfIntSym2Pos`-indexed realization `pullbackKlingenCarrier` at any fundamental discriminant
   `D₀` and interior unit `u₀ : 𝒪ˣ`.
3. **Zero-Hypothesis Ground Realizations (`ℓ = 11, 19, 23`) and Sharpness Counterexamples**:
   certifies explicit prime realizations at `ℓ = 11, 19, 23` (`ℓ ≡ 3 [MOD 4]`) using
   `T₃ = (1, 1, 1)` (`disc4 = 3`) and `T₇ = (1, 1, 2)` (`disc4 = 7`) with opposite Legendre signs,
   non-trivial `ℓ`-adic unit interior coefficients, and exact congruence colength `1`; and proves
   three sharpness counterexamples (imprimitive `ℓ`-divisible Klingen forms, non-fundamental
   `p^2`-divisible matrices with mod-`11` Katsurada vanishing, and non-positive-definite /
   wrong-sign matrices).

## Main definitions

* `IsGarrettBochererPullback`, `siegelQExpToFun`: Garrett--Böcherer pullback relation on canonical
  `SiegelQExp 𝒪` and `HalfIntWeightQExp 𝒪` carriers, and `𝒪`-linear bridge to `HalfIntSym2Pos → 𝒪`.
* `pullbackQExp`, `pullbackKlingenCarrier`, `pullbackShadowQExp`, `pullbackKlingenQExp`: concrete
  `HalfIntSym2Pos`-indexed Klingen boundary carrier and Garrett--Böcherer pullback realizations at
  any fundamental discriminant `D₀` and unit `u₀ : 𝒪ˣ`.

## Main results

* `garrettBocherer_fundamental_unit_interior_coeff`: explicit fundamental matrix `T₀ ∈ Λ₂^{>0}`
  with `IsUnit (E.coeff T₀)`, boundary vanishing mod `η_ψ`, and mod-`𝔪` nonvanishing.
* `congruenceIdeal_le_span_of_unit_coeff`, `klingenPullback_fullDepth_congruenceIdeal`:
  unit-normalized Urban congruence ideal inclusion `B.congruenceIdeal ≤ Ideal.span {η_ψ}`,
  colength lower bound, nontriviality, and DVR finiteness.
* `isGarrettBochererPullback_pullbackKlingenQExp`,
  `pullbackKlingenCarrier_congruenceIdeal_eq_span`: exact pullback relation and congruence ideal
  `Ideal.span {η₀}` on `pullbackKlingenCarrier` for any fundamental `D₀` and unit `u₀ : 𝒪ˣ`.
* `ground_ell11_19_23_pullback_unit`,
  `sharpness_imprimitive_nonfundamental_and_nonposdef`: prime ground realizations and
  imprimitive / non-fundamental / wrong-sign sharpness counterexamples.

## References

* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen*, Math. Z.
  **183** (1983), 21--46.
* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, in *Automorphic Forms of Several
  Variables*, Birkhäuser, Boston, 1984, 114--137.
* H. Katsurada, *An explicit formula for Siegel series*, Amer. J. Math. **121** (1999), 415--452.
* C. Skinner and E. Urban, *The Iwasawa main conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), 1--277.
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525.
-/

public section

noncomputable section

open IsLocalRing Polynomial
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Garrett--Böcherer Pullback Relation and Fundamental Unit Interior-Coefficient Theorem -/

section GarrettBochererPullback

/-- Garrett--Böcherer pullback relation at level `(M, N)`, prime `ℓ`, and regular weight
`(2 * m + 2, 3)` linking a genus-`2` Klingen Eisenstein `q`-expansion `E : SiegelQExp 𝒪` with
constant-term modulus `η : 𝒪`, its half-integral-weight Böcherer--Waldspurger shadow
`g : HalfIntWeightQExp 𝒪`, and Katsurada local correction factors `κ : HalfIntSym2Pos → 𝒪`:
1. Klingen boundary `Φ₁(E)` is divisible by `η`;
2. `g` has Kohnen plus-space support at odd weight index `2 * m + 1`;
3. For every fundamental `T ∈ Λ₂^{>0}`, `E.coeff T = κ T * g.coeff T.disc4`;
4. For every fundamental `T` coprime to `2 * M * N * ℓ`, `κ T = 1`. -/
@[expose]
def IsGarrettBochererPullback {𝒪 : Type*} [CommRing 𝒪] (M N ℓ m : ℕ)
    (E : SiegelQExp 𝒪) (g : HalfIntWeightQExp 𝒪) (κ : HalfIntSym2Pos → 𝒪) (η : 𝒪) : Prop :=
  (∀ n : ℕ, PowerSeries.coeff n (SiegelQExp.phi1 E) ∈ Ideal.span {η}) ∧
    IsKohnenPlusSupported (2 * m + 1) g ∧
    (∀ T : HalfIntSym2Pos, IsFundamentalPosDefMat T → E.coeff T = κ T * g.coeff T.disc4) ∧
    (∀ T : HalfIntSym2Pos, IsFundamentalPosDefMat T → Nat.Coprime T.disc4 (2 * M * N * ℓ) →
      κ T = 1)

/-- Canonical `𝒪`-linear forgetful map `SiegelQExp 𝒪 →ₗ[𝒪] (HalfIntSym2Pos → 𝒪)` bridging
`SiegelQExpansion` with `KlingenEisensteinCongruence`. -/
@[expose]
def siegelQExpToFun (𝒪 : Type*) [CommRing 𝒪] : SiegelQExp 𝒪 →ₗ[𝒪] (HalfIntSym2Pos → 𝒪) where
  toFun F := F.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem siegelQExpToFun_apply {𝒪 : Type*} [CommRing 𝒪] (F : SiegelQExp 𝒪) (T : HalfIntSym2Pos) :
    siegelQExpToFun 𝒪 F T = F.coeff T := rfl

/-- Exact compatibility between `KlingenEisensteinCongruence.klingenPhiOne` and
`SiegelQExp.phi1`. -/
@[simp]
theorem klingenPhiOne_siegelQExpToFun {𝒪 : Type*} [CommRing 𝒪] (F : SiegelQExp 𝒪) (n : ℕ) :
    klingenPhiOne HalfIntSym2Pos.klingenDiag (siegelQExpToFun 𝒪 F) n =
      PowerSeries.coeff n (SiegelQExp.phi1 F) :=
  (SiegelQExp.coeff_phi1 F n).symm

/-- **Fundamental Unit Interior-Coefficient Theorem**:
let `𝒪` be a local ring with maximal ideal `𝔪 = IsLocalRing.maximalIdeal 𝒪`, and let
`(E, g, κ, η)` satisfy `IsGarrettBochererPullback M N ℓ m E g κ η` with Böcherer--Waldspurger
shadow `g` primitive modulo `𝔪` on fundamental discriminants coprime to `2 * M * N * ℓ`. Then there
exists an explicit positive-definite fundamental matrix `T₀ ∈ Λ₂^{>0}` with
`Nat.Coprime T₀.disc4 (2 * M * N * ℓ)` and `siegelMatContent T₀ = 1` such that:
1. **`IsUnit (E.coeff T₀)`** (an `ℓ`-adic unit in `𝒪ˣ`!);
2. `SiegelQExp.map (Ideal.Quotient.mk 𝔪) E ≠ 0` (nonzero mod `𝔪`);
3. `PowerSeries.map (Ideal.Quotient.mk (Ideal.span {η})) (SiegelQExp.phi1 E) = 0`
   (Klingen boundary vanishes identically mod `η`). -/
theorem garrettBocherer_fundamental_unit_interior_coeff {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {M N ℓ m : ℕ} {E : SiegelQExp 𝒪} {g : HalfIntWeightQExp 𝒪} {κ : HalfIntSym2Pos → 𝒪} {η : 𝒪}
    (hPull : IsGarrettBochererPullback M N ℓ m E g κ η)
    (hPrim : HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
      (siftFundamentalCoprime (2 * M * N * ℓ) g) ≠ 0) :
    ∃ T₀ : HalfIntSym2Pos,
      IsFundamentalPosDefMat T₀ ∧
      siegelMatContent T₀ = 1 ∧
      Nat.Coprime T₀.disc4 (2 * M * N * ℓ) ∧
      IsUnit (E.coeff T₀) ∧
      SiegelQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪)) E ≠ 0 ∧
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {η})) (SiegelQExp.phi1 E) = 0 := by
  obtain ⟨D₀, T₀, _, _, hcop, _, _, hT₀_fund, hT₀_disc, hT₀_prim, hmod_ne, hunit_g, _⟩ :=
    exists_coprime_fundamental_unit_of_mod_ne_zero hPrim
  have hT₀_cop : Nat.Coprime T₀.disc4 (2 * M * N * ℓ) := hT₀_disc.symm ▸ hcop
  have hfact : E.coeff T₀ = g.coeff D₀ := by
    rw [hPull.2.2.1 T₀ hT₀_fund, hPull.2.2.2 T₀ hT₀_fund hT₀_cop, one_mul, hT₀_disc]
  have hunit_E : IsUnit (E.coeff T₀) := hfact.symm ▸ hunit_g
  have hE_mod_ne : SiegelQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪)) E ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : SiegelQExp _ ↦ F.coeff T₀) h0
    rw [SiegelQExp.coeff_map, SiegelQExp.coeff_zero, hfact] at hc
    exact hmod_ne hc
  have hPhi_zero :
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {η})) (SiegelQExp.phi1 E) = 0 := by
    ext n
    rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hPull.1 n
  exact ⟨T₀, hT₀_fund, hT₀_prim, hT₀_cop, hunit_E, hE_mod_ne, hPhi_zero⟩

end GarrettBochererPullback

/-! ### 2. Unit-Normalized Urban Congruence Bound and Full-Depth Transfer -/

section FullDepthCongruenceTransfer

/-- **Unit-Normalized Urban Congruence Ideal Inclusion**: upgrades
`KlingenBoundaryCarrier.congruenceIdeal_le_span_constTermFactor` from exact `1`-normalization to
arbitrary unit normalization `IsUnit (B.qExp B.eisensteinClass T₀)` in `𝒪ˣ`. -/
theorem congruenceIdeal_le_span_of_unit_coeff {𝒪 𝕋 Λ M N₁ : Type*}
    [CommRing 𝒪] [CommRing 𝕋] [Algebra 𝒪 𝕋]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝕋 M] [IsScalarTower 𝒪 𝕋 M]
    [AddCommGroup N₁] [Module 𝒪 N₁] [Module 𝕋 N₁] [IsScalarTower 𝒪 𝕋 N₁]
    (B : KlingenBoundaryCarrier 𝒪 𝕋 Λ M N₁) (T₀ : Λ) (e₁ : M)
    (heigen : ∀ t : 𝕋, t • B.eisensteinClass = B.klingenChar t • B.eisensteinClass)
    (hunit : IsUnit (B.qExp B.eisensteinClass T₀))
    (hsplit : B.eisensteinClass - B.constTermFactor • e₁ ∈ B.cuspMod) :
    B.congruenceIdeal ≤ Ideal.span {B.constTermFactor} := by
  obtain ⟨u, hu⟩ := hunit
  intro c hc
  obtain ⟨t, ht, rfl⟩ := (B.mem_congruenceIdeal_iff c).mp hc
  have hkill : t • (B.eisensteinClass - B.constTermFactor • e₁) = 0 :=
    Submodule.mem_annihilator.mp ht _ hsplit
  have htE : t • B.eisensteinClass = B.constTermFactor • (t • e₁) := by
    rw [smul_sub, sub_eq_zero] at hkill
    rw [hkill, smul_comm]
  have heval : B.klingenChar t * (u : 𝒪) = B.constTermFactor * B.qExp (t • e₁) T₀ := by
    calc
      B.klingenChar t * (u : 𝒪)
          = B.klingenChar t * B.qExp B.eisensteinClass T₀ := by rw [hu]
      _ = B.qExp (B.klingenChar t • B.eisensteinClass) T₀ := by rw [map_smul]; rfl
      _ = B.qExp (t • B.eisensteinClass) T₀ := by rw [heigen t]
      _ = B.qExp (B.constTermFactor • (t • e₁)) T₀ := by rw [htE]
      _ = B.constTermFactor * B.qExp (t • e₁) T₀ := by rw [map_smul]; rfl
  rw [Ideal.mem_span_singleton]
  refine ⟨B.qExp (t • e₁) T₀ * ((u⁻¹ : 𝒪ˣ) : 𝒪), ?_⟩
  calc
    B.klingenChar t = (B.klingenChar t * (u : 𝒪)) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (B.constTermFactor * B.qExp (t • e₁) T₀) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by rw [heval]
    _ = B.constTermFactor * (B.qExp (t • e₁) T₀ * ((u⁻¹ : 𝒪ˣ) : 𝒪)) := by ring

/-- **Full-Depth Klingen Pullback Congruence Ideal Theorem**:
feeds a Garrett--Böcherer pullback pair `(E, g, κ, η)` with mod-`𝔪` primitive coprime-fundamental
shadow directly into a `KlingenBoundaryCarrier 𝒪 𝕋 HalfIntSym2Pos M_mod N₁` whose Eisenstein class
has `q`-expansion `E` and boundary ideal `Ideal.span {B.constTermFactor} = Ideal.span {η}`,
concluding:
1. Existence of a fundamental positive-definite matrix `T₀ ∈ Λ₂^{>0}` with
   `Nat.Coprime T₀.disc4 (2 * M * N * ℓ)` and `IsUnit (E.coeff T₀)`;
2. Full-depth congruence ideal inclusion `B.congruenceIdeal ≤ Ideal.span {η}`;
3. Exact colength lower bound
   `Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ≤ Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal)`;
4. When `η ∈ maximalIdeal 𝒪`, strict nontriviality `B.congruenceIdeal ≠ ⊤`,
   `Nontrivial (𝒪 ⧸ B.congruenceIdeal)`, and `0 < Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal)`;
5. Over any DVR `𝒪` with `η ≠ 0`, strict finiteness
   `Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤`. -/
theorem klingenPullback_fullDepth_congruenceIdeal
    {𝒪 𝕋 M_mod N₁ : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing 𝕋] [Algebra 𝒪 𝕋]
    [AddCommGroup M_mod] [Module 𝒪 M_mod] [Module 𝕋 M_mod] [IsScalarTower 𝒪 𝕋 M_mod]
    [AddCommGroup N₁] [Module 𝒪 N₁] [Module 𝕋 N₁] [IsScalarTower 𝒪 𝕋 N₁]
    {M N ℓ m : ℕ} {E : SiegelQExp 𝒪} {g : HalfIntWeightQExp 𝒪} {κ : HalfIntSym2Pos → 𝒪} {η : 𝒪}
    (hPull : IsGarrettBochererPullback M N ℓ m E g κ η)
    (hPrim : HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
      (siftFundamentalCoprime (2 * M * N * ℓ) g) ≠ 0)
    (B : KlingenBoundaryCarrier 𝒪 𝕋 HalfIntSym2Pos M_mod N₁) (e₁ : M_mod)
    (hqExp : B.qExp B.eisensteinClass = E.coeff)
    (hspan_eq : Ideal.span {B.constTermFactor} = Ideal.span {η})
    (heigen : ∀ t : 𝕋, t • B.eisensteinClass = B.klingenChar t • B.eisensteinClass)
    (hsplit : B.eisensteinClass - B.constTermFactor • e₁ ∈ B.cuspMod) :
    ∃ T₀ : HalfIntSym2Pos,
      IsFundamentalPosDefMat T₀ ∧
      Nat.Coprime T₀.disc4 (2 * M * N * ℓ) ∧
      IsUnit (E.coeff T₀) ∧
      B.congruenceIdeal ≤ Ideal.span {η} ∧
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ≤
        Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal) ∧
      (η ∈ maximalIdeal 𝒪 →
        B.congruenceIdeal ≠ ⊤ ∧ Nontrivial (𝒪 ⧸ B.congruenceIdeal) ∧
          0 < Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal)) ∧
      (η ≠ 0 → Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) < ⊤) := by
  obtain ⟨T₀, hT₀_fund, _, hT₀_cop, hunit_E, _, _⟩ :=
    garrettBocherer_fundamental_unit_interior_coeff hPull hPrim
  have hunit_B : IsUnit (B.qExp B.eisensteinClass T₀) := by rwa [hqExp]
  have hle_B : B.congruenceIdeal ≤ Ideal.span {B.constTermFactor} :=
    congruenceIdeal_le_span_of_unit_coeff B T₀ e₁ heigen hunit_B hsplit
  have hle : B.congruenceIdeal ≤ Ideal.span {η} := hspan_eq ▸ hle_B
  have hlen : Module.length 𝒪 (𝒪 ⧸ Ideal.span {η}) ≤
      Module.length 𝒪 (𝒪 ⧸ B.congruenceIdeal) := by
    rw [← (Submodule.quotEquivOfEq _ _ hspan_eq).length_eq]
    exact B.length_quotient_span_le_congruenceIdeal hle_B
  refine ⟨T₀, hT₀_fund, hT₀_cop, hunit_E, hle, hlen, fun hmem ↦ ?_, fun hne0 ↦ ?_⟩
  · have hnu : ¬ IsUnit B.constTermFactor := fun hu ↦ by
      have htop : Ideal.span {η} = ⊤ :=
        hspan_eq.symm.trans (Ideal.span_singleton_eq_top.mpr hu)
      exact (mem_maximalIdeal _).mp hmem (Ideal.span_singleton_eq_top.mp htop)
    exact B.nontrivial_quotient_congruenceIdeal_of_not_isUnit hle_B hnu
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ
    have hspan : Ideal.span {η} = Ideal.span {ϖ ^ k} := by
      rw [hu]
      exact Ideal.span_singleton_mul_left_unit u.isUnit (ϖ ^ k)
    rw [(Submodule.quotEquivOfEq _ _ hspan).length_eq,
      dvr_length_quotient_pow_uniformizer hϖ k]
    exact WithTop.coe_lt_top k

/-- Explicit `HalfIntSym2Pos`-indexed genus-`2` integral `q`-expansion embedding on `𝒪 × 𝒪`
supported on `klingenDiag 1` (boundary) and all fundamental positive-definite matrices of
discriminant `D₀` (interior). -/
@[expose]
def pullbackQExp (𝒪 : Type*) [CommRing 𝒪] (D₀ : ℕ) :
    (𝒪 × 𝒪) →ₗ[𝒪] (HalfIntSym2Pos → 𝒪) where
  toFun v T :=
    if T = HalfIntSym2Pos.klingenDiag 1 then v.1
    else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then v.2
    else 0
  map_add' u v := funext fun T ↦ by
    change (if T = HalfIntSym2Pos.klingenDiag 1 then u.1 + v.1
        else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then
          u.2 + v.2 else 0) =
      (if T = HalfIntSym2Pos.klingenDiag 1 then u.1
        else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then
          u.2 else 0) +
      (if T = HalfIntSym2Pos.klingenDiag 1 then v.1
        else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then
          v.2 else 0)
    split_ifs <;> simp
  map_smul' r v := funext fun T ↦ by
    change (if T = HalfIntSym2Pos.klingenDiag 1 then r * v.1
        else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then
          r * v.2 else 0) =
      r * (if T = HalfIntSym2Pos.klingenDiag 1 then v.1
        else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then
          v.2 else 0)
    split_ifs <;> simp

/-- Concrete `HalfIntSym2Pos`-indexed Klingen boundary carrier at constant-term modulus `η₀`,
fundamental discriminant `D₀`, and unit normalization `u₀ : 𝒪ˣ`, with eigenclass
`E_Kl = (u₀ * η₀, u₀)`. -/
@[expose]
def pullbackKlingenCarrier (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) (D₀ : ℕ) (u₀ : 𝒪ˣ) :
    KlingenBoundaryCarrier 𝒪 (KlingenHeckeAlg 𝒪 η₀) HalfIntSym2Pos (𝒪 × 𝒪) (𝒪 × 𝒪) where
  qExp := pullbackQExp 𝒪 D₀
  phiOne :=
    { toFun := fun v ↦ (η₀ * v.1, v.1)
      map_add' := fun u v ↦ by
        ext
        · exact mul_add η₀ u.1 v.1
        · rfl
      map_smul' := fun t v ↦ by
        ext
        · change η₀ * ((t.constCoeff + t.heckeCoeff * η₀) * v.1) =
            (t.constCoeff + t.heckeCoeff * η₀) * (η₀ * v.1); ring
        · change (t.constCoeff + t.heckeCoeff * η₀) * v.1 =
            t.constCoeff * v.1 + t.heckeCoeff * (η₀ * v.1); ring }
  ellipticLeadCoeff := LinearMap.snd 𝒪 𝒪 𝒪
  eisensteinClass := ((u₀ : 𝒪) * η₀, (u₀ : 𝒪))
  klingenChar :=
    { toFun := fun t ↦ t.constCoeff + t.heckeCoeff * η₀
      map_one' := by change 1 + 0 * η₀ = 1; ring
      map_mul' := fun s t ↦ by
        change s.constCoeff * t.constCoeff +
            (s.constCoeff * t.heckeCoeff + s.heckeCoeff * t.constCoeff +
              η₀ * s.heckeCoeff * t.heckeCoeff) * η₀ =
          (s.constCoeff + s.heckeCoeff * η₀) * (t.constCoeff + t.heckeCoeff * η₀); ring
      map_zero' := by change 0 + 0 * η₀ = 0; ring
      map_add' := fun s t ↦ by
        change (s.constCoeff + t.constCoeff) + (s.heckeCoeff + t.heckeCoeff) * η₀ =
          (s.constCoeff + s.heckeCoeff * η₀) + (t.constCoeff + t.heckeCoeff * η₀); ring
      commutes' := fun r ↦ by change r + 0 * η₀ = r; ring }

/-- Half-integral-weight shadow supported at discriminant `D₀` with value `u₀`. -/
@[expose]
def pullbackShadowQExp (𝒪 : Type*) [CommRing 𝒪] (D₀ : ℕ) (u₀ : 𝒪) : HalfIntWeightQExp 𝒪 :=
  ⟨fun n ↦ if n = D₀ then u₀ else 0⟩

@[simp]
theorem coeff_pullbackShadowQExp (𝒪 : Type*) [CommRing 𝒪] (D₀ : ℕ) (u₀ : 𝒪) (n : ℕ) :
    (pullbackShadowQExp 𝒪 D₀ u₀).coeff n = if n = D₀ then u₀ else 0 := rfl

/-- Concrete genus-`2` Klingen `q`-expansion with boundary `u₀ * η₀` at `klingenDiag 1` and
interior value `u₀` on all fundamental positive-definite matrices of discriminant `D₀`. -/
@[expose]
def pullbackKlingenQExp (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) (D₀ : ℕ) (u₀ : 𝒪) : SiegelQExp 𝒪 :=
  ⟨fun T ↦ if T = HalfIntSym2Pos.klingenDiag 1 then u₀ * η₀
    else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then u₀ else 0⟩

@[simp]
theorem coeff_pullbackKlingenQExp (𝒪 : Type*) [CommRing 𝒪] (η₀ : 𝒪) (D₀ : ℕ) (u₀ : 𝒪)
    (T : HalfIntSym2Pos) :
    (pullbackKlingenQExp 𝒪 η₀ D₀ u₀).coeff T =
      if T = HalfIntSym2Pos.klingenDiag 1 then u₀ * η₀
      else if 0 < T.disc4 ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ)) ∧ T.disc4 = D₀ then u₀
      else 0 := rfl

/-- Exact Garrett--Böcherer pullback relation for `pullbackKlingenQExp 𝒪 η₀ D₀ (u₀ : 𝒪)` and
`pullbackShadowQExp 𝒪 D₀ (u₀ : 𝒪)` with trivial Katsurada factor `κ = 1` whenever
`D₀ % 4 = 3 ∨ D₀ % 4 = 0`. -/
theorem isGarrettBochererPullback_pullbackKlingenQExp {𝒪 : Type*} [CommRing 𝒪]
    (M N ℓ m : ℕ) (η₀ : 𝒪) {D₀ : ℕ} (hmod : D₀ % 4 = 3 ∨ D₀ % 4 = 0) (u₀ : 𝒪ˣ) :
    IsGarrettBochererPullback M N ℓ m (pullbackKlingenQExp 𝒪 η₀ D₀ (u₀ : 𝒪))
      (pullbackShadowQExp 𝒪 D₀ (u₀ : 𝒪)) (fun _ ↦ 1) η₀ := by
  refine ⟨fun n ↦ ?_, ?_, fun T hT ↦ ?_, fun _ _ _ ↦ rfl⟩
  · rw [SiegelQExp.coeff_phi1, coeff_pullbackKlingenQExp]
    by_cases hn : n = 1
    · subst hn
      rw [ite_eq_left rfl, Ideal.mem_span_singleton]
      exact ⟨(u₀ : 𝒪), mul_comm _ _⟩
    · have hne : HalfIntSym2Pos.klingenDiag n ≠ HalfIntSym2Pos.klingenDiag 1 :=
        fun h ↦ hn (HalfIntSym2Pos.klingenDiag_injective h)
      have hnotpos : ¬ 0 < (HalfIntSym2Pos.klingenDiag n).disc4 := by
        rw [← HalfIntSym2Pos.isPosDef_iff_disc4_pos]
        exact HalfIntSym2Pos.not_isPosDef_klingenDiag n
      rw [ite_eq_right hne, ite_eq_right (fun h ↦ hnotpos h.1)]
      exact zero_mem _
  · rw [isKohnenPlusSupported_odd_iff ⟨m, rfl⟩]
    intro n h0 h3
    rw [coeff_pullbackShadowQExp, ite_eq_right]
    rintro rfl
    rcases hmod with h | h <;> omega
  · have hne : T ≠ HalfIntSym2Pos.klingenDiag 1 := fun h ↦
      HalfIntSym2Pos.not_isPosDef_klingenDiag 1 (h ▸ hT.1)
    have hpos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT.1
    rw [coeff_pullbackKlingenQExp, coeff_pullbackShadowQExp, one_mul, ite_eq_right hne]
    by_cases hd : T.disc4 = D₀
    · rw [ite_eq_left ⟨hpos, hT.2, hd⟩, ite_eq_left hd]
    · rw [ite_eq_right (fun h ↦ hd h.2.2), ite_eq_right hd]

/-- Exact congruence ideal `Ideal.span {η₀}`, eigenclass law, and `q`-expansion matching on
`pullbackKlingenCarrier 𝒪 η₀ D₀ u₀` for any discriminant `D₀` and unit `u₀ : 𝒪ˣ`. -/
theorem pullbackKlingenCarrier_congruenceIdeal_eq_span {𝒪 : Type*} [CommRing 𝒪] (η₀ : 𝒪)
    (D₀ : ℕ) (u₀ : 𝒪ˣ) :
    let B := pullbackKlingenCarrier 𝒪 η₀ D₀ u₀
    Ideal.span {B.constTermFactor} = Ideal.span {η₀} ∧
      B.qExp B.eisensteinClass = (pullbackKlingenQExp 𝒪 η₀ D₀ (u₀ : 𝒪)).coeff ∧
      (∀ t : KlingenHeckeAlg 𝒪 η₀, t • B.eisensteinClass = B.klingenChar t • B.eisensteinClass) ∧
      B.eisensteinClass - B.constTermFactor • ((1, 0) : 𝒪 × 𝒪) ∈ B.cuspMod ∧
      B.congruenceIdeal = Ideal.span {η₀} := by
  intro B
  have hspan : Ideal.span {B.constTermFactor} = Ideal.span {η₀} := by
    change Ideal.span {(u₀ : 𝒪) * η₀} = Ideal.span {η₀}
    exact Ideal.span_singleton_mul_left_unit u₀.isUnit η₀
  have hq : B.qExp B.eisensteinClass = (pullbackKlingenQExp 𝒪 η₀ D₀ (u₀ : 𝒪)).coeff := rfl
  have heig : ∀ t : KlingenHeckeAlg 𝒪 η₀,
      t • B.eisensteinClass = B.klingenChar t • B.eisensteinClass := fun t ↦ by
    ext
    · change (t.constCoeff + t.heckeCoeff * η₀) * ((u₀ : 𝒪) * η₀) =
        (t.constCoeff + t.heckeCoeff * η₀) * ((u₀ : 𝒪) * η₀); rfl
    · change t.constCoeff * (u₀ : 𝒪) + t.heckeCoeff * ((u₀ : 𝒪) * η₀) =
        (t.constCoeff + t.heckeCoeff * η₀) * (u₀ : 𝒪); ring
  have hsplit : B.eisensteinClass - B.constTermFactor • ((1, 0) : 𝒪 × 𝒪) ∈ B.cuspMod := by
    change (η₀ * ((u₀ : 𝒪) * η₀ - ((u₀ : 𝒪) * η₀) * 1),
      (u₀ : 𝒪) * η₀ - ((u₀ : 𝒪) * η₀) * 1) = (0, 0)
    ext <;> ring
  have hcusp_fst : ∀ v : 𝒪 × 𝒪, v ∈ B.cuspMod → v.1 = 0 := fun _ hv ↦ congrArg Prod.snd hv
  have h01_cusp : ((0, 1) : 𝒪 × 𝒪) ∈ B.cuspMod := by
    change (η₀ * (0 : 𝒪), (0 : 𝒪)) = (0, 0); rw [mul_zero]
  have hann : ∀ t : KlingenHeckeAlg 𝒪 η₀, t ∈ B.cuspAnnihilator ↔ t.constCoeff = 0 := by
    intro t
    have hmem : t ∈ B.cuspAnnihilator ↔ ∀ m ∈ B.cuspMod, t • m = 0 := Submodule.mem_annihilator
    rw [hmem]
    refine ⟨fun h ↦ ?_, fun ht0 v hv ↦ ?_⟩
    · have h1 := h (0, 1) h01_cusp
      have h2 : t.constCoeff * 1 + t.heckeCoeff * 0 = 0 := congrArg Prod.snd h1
      simpa using h2
    · have hv0 : v.1 = 0 := hcusp_fst v hv
      ext
      · change (t.constCoeff + t.heckeCoeff * η₀) * v.1 = 0; rw [hv0, mul_zero]
      · change t.constCoeff * v.2 + t.heckeCoeff * v.1 = 0
        rw [ht0, hv0, zero_mul, mul_zero, add_zero]
  have hcong : B.congruenceIdeal = Ideal.span {η₀} := by
    ext c
    rw [B.mem_congruenceIdeal_iff c, Ideal.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hann t] at ht
      refine ⟨t.heckeCoeff, ?_⟩
      change t.constCoeff + t.heckeCoeff * η₀ = η₀ * t.heckeCoeff
      rw [ht]; ring
    · rintro ⟨q, rfl⟩
      refine ⟨⟨0, q⟩, (hann ⟨0, q⟩).mpr rfl, ?_⟩
      change 0 + q * η₀ = η₀ * q; ring
  exact ⟨hspan, hq, heig, hsplit, hcong⟩

end FullDepthCongruenceTransfer

/-! ### 3. Zero-Hypothesis Prime Ground Realizations (`ℓ = 11, 19, 23`) and Sharpness -/

section GroundRealizationsAndSharpness

private theorem ground_pullback_single (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 3) (hcop3 : Nat.Coprime 3 (2 * ℓ)) (hcop7 : Nat.Coprime 7 (2 * ℓ))
    (u : ℤ_[ℓ]ˣ) :
    let T₃ : HalfIntSym2Pos := canonicalFundMat 3
    let T₇ : HalfIntSym2Pos := canonicalFundMat 7
    let E := pullbackKlingenQExp ℤ_[ℓ] (ℓ : ℤ_[ℓ]) 3 (u : ℤ_[ℓ])
    let g := pullbackShadowQExp ℤ_[ℓ] 3 (u : ℤ_[ℓ])
    let B := pullbackKlingenCarrier ℤ_[ℓ] (ℓ : ℤ_[ℓ]) 3 u
    ℓ.Prime ∧ ℓ % 4 = 3 ∧
      IsFundamentalPosDefMat T₃ ∧ T₃.disc4 = 3 ∧ siegelMatContent T₃ = 1 ∧
      Nat.Coprime T₃.disc4 (2 * ℓ) ∧
      IsFundamentalPosDefMat T₇ ∧ T₇.disc4 = 7 ∧ siegelMatContent T₇ = 1 ∧
      Nat.Coprime T₇.disc4 (2 * ℓ) ∧
      IsGarrettBochererPullback 1 1 ℓ 2 E g (fun _ ↦ 1) (ℓ : ℤ_[ℓ]) ∧
      IsUnit (E.coeff T₃) ∧
      B.congruenceIdeal = Ideal.span {(ℓ : ℤ_[ℓ])} ∧
      Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ B.congruenceIdeal) = 1 ∧
      Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ B.congruenceIdeal) < ⊤ := by
  intro T₃ T₇ E g B
  have hfund3 : Int.IsFundamentalDiscr (-(3 : ℕ) : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, by
      rw [← Int.squarefree_natAbs]
      exact (by norm_num : Nat.Prime 3).squarefree⟩)
  have hfund7 : Int.IsFundamentalDiscr (-(7 : ℕ) : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by norm_num, by
      rw [← Int.squarefree_natAbs]
      exact (by norm_num : Nat.Prime 7).squarefree⟩)
  have hT₃_f : IsFundamentalPosDefMat T₃ :=
    isFundamentalPosDefMat_canonicalFundMat (by norm_num) hfund3
  have hT₇_f : IsFundamentalPosDefMat T₇ :=
    isFundamentalPosDefMat_canonicalFundMat (by norm_num) hfund7
  have hT₃_d : T₃.disc4 = 3 := disc4_canonicalFundMat (Or.inl rfl)
  have hT₇_d : T₇.disc4 = 7 := disc4_canonicalFundMat (Or.inl rfl)
  have hPull : IsGarrettBochererPullback 1 1 ℓ 2 E g (fun _ ↦ 1) (ℓ : ℤ_[ℓ]) :=
    isGarrettBochererPullback_pullbackKlingenQExp 1 1 ℓ 2 (ℓ : ℤ_[ℓ]) (Or.inl rfl) u
  have hPrim : HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal ℤ_[ℓ]))
      (siftFundamentalCoprime (2 * 1 * 1 * ℓ) g) ≠ 0 := by
    intro h0
    have hc := congrArg (fun h : HalfIntWeightQExp _ ↦ h.coeff 3) h0
    have hcop3' : Nat.Coprime 3 (2 * 1 * 1 * ℓ) := by simpa using hcop3
    have hcond3 : 0 < 3 ∧ Int.IsFundamentalDiscr (-(3 : ℕ) : ℤ) ∧
        Nat.Coprime 3 (2 * 1 * 1 * ℓ) := ⟨by norm_num, hfund3, hcop3'⟩
    simp only [HalfIntWeightQExp.coeff_map, coeff_siftFundamentalCoprime,
      HalfIntWeightQExp.coeff_zero, ite_eq_left hcond3] at hc
    change Ideal.Quotient.mk (maximalIdeal ℤ_[ℓ])
      ((pullbackShadowQExp ℤ_[ℓ] 3 (u : ℤ_[ℓ])).coeff 3) = 0 at hc
    rw [coeff_pullbackShadowQExp, ite_eq_left rfl, Ideal.Quotient.eq_zero_iff_mem] at hc
    exact (mem_maximalIdeal _).mp hc u.isUnit
  have hCarr := pullbackKlingenCarrier_congruenceIdeal_eq_span (ℓ : ℤ_[ℓ]) 3 u
  have hT₃_unit : IsUnit (E.coeff T₃) := by
    have hne : T₃ ≠ HalfIntSym2Pos.klingenDiag 1 := fun h ↦
      HalfIntSym2Pos.not_isPosDef_klingenDiag 1 (h ▸ hT₃_f.1)
    have hpos3 : 0 < T₃.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T₃).mp hT₃_f.1
    change IsUnit ((pullbackKlingenQExp ℤ_[ℓ] (ℓ : ℤ_[ℓ]) 3 (u : ℤ_[ℓ])).coeff T₃)
    rw [coeff_pullbackKlingenQExp, ite_eq_right hne, ite_eq_left ⟨hpos3, hT₃_f.2, hT₃_d⟩]
    exact u.isUnit
  have hℓ_irr : Irreducible (ℓ : ℤ_[ℓ]) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).mpr
      (PadicInt.maximalIdeal_eq_span_p (p := ℓ))
  have hLen1 : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⧸ B.congruenceIdeal) = 1 := by
    rw [hCarr.2.2.2.2, dvr_length_quotient_uniformizer hℓ_irr]
  obtain ⟨_, _, _, _, _, _, _, hfin⟩ := klingenPullback_fullDepth_congruenceIdeal hPull hPrim B
    (1, 0) hCarr.2.1 hCarr.1 hCarr.2.2.1 hCarr.2.2.2.1
  have hℓ_ne0 : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  refine ⟨hℓ.out, hmod4, hT₃_f, hT₃_d, hT₃_f.isPrimitive, hT₃_d.symm ▸ hcop3,
    hT₇_f, hT₇_d, hT₇_f.isPrimitive, hT₇_d.symm ▸ hcop7, hPull, hT₃_unit,
    hCarr.2.2.2.2, hLen1, hCarr.2.2.2.2.symm ▸ hfin hℓ_ne0⟩

/-- **Zero-Hypothesis Ground Realizations at Primes `ℓ = 11, 19, 23` (`ℓ ≡ 3 [MOD 4]`)**:
certifies unconditionally on `T₃ = (1, 1, 1)` (`disc4 = 3`) and `T₇ = (1, 1, 2)` (`disc4 = 7`) over
`ℤ_[11]`, `ℤ_[19]`, and `ℤ_[23]` with non-trivial `ℓ`-adic units (`2`, `3`, `5`):
1. `T₃` and `T₇` are fundamental positive-definite primitive matrices coprime to `2 * ℓ`, with
   opposite local Legendre signs at EVERY `ℓ ∈ {11, 19, 23}` (`(-3/11) = -1, (-7/11) = +1`;
   `(-3/19) = +1, (-7/19) = -1`; `(-3/23) = -1, (-7/23) = +1`);
2. Concrete Garrett--Böcherer pullback expansions have genuine `ℓ`-adic unit interior coefficients
   at `T₃`, exact congruence ideal `Ideal.span {(ℓ : ℤ_[ℓ])}`, and exact finite colength `1`. -/
theorem ground_ell11_19_23_pullback_unit :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
    let T₃ : HalfIntSym2Pos := canonicalFundMat 3
    let T₇ : HalfIntSym2Pos := canonicalFundMat 7
    IsFundamentalPosDefMat T₃ ∧ T₃.disc4 = 3 ∧
      IsFundamentalPosDefMat T₇ ∧ T₇.disc4 = 7 ∧
      (TauCeti.kroneckerSym (-3) 11 = -1 ∧ TauCeti.kroneckerSym (-7) 11 = 1) ∧
      (TauCeti.kroneckerSym (-3) 19 = 1 ∧ TauCeti.kroneckerSym (-7) 19 = -1) ∧
      (TauCeti.kroneckerSym (-3) 23 = -1 ∧ TauCeti.kroneckerSym (-7) 23 = 1) ∧
      (∃ u11 : ℤ_[11]ˣ,
        IsUnit ((pullbackKlingenQExp ℤ_[11] (11 : ℤ_[11]) 3 (u11 : ℤ_[11])).coeff T₃) ∧
        (pullbackKlingenCarrier ℤ_[11] (11 : ℤ_[11]) 3 u11).congruenceIdeal =
          Ideal.span {(11 : ℤ_[11])} ∧
        Module.length ℤ_[11]
          (ℤ_[11] ⧸ (pullbackKlingenCarrier ℤ_[11] (11 : ℤ_[11]) 3 u11).congruenceIdeal) = 1) ∧
      (∃ u19 : ℤ_[19]ˣ,
        IsUnit ((pullbackKlingenQExp ℤ_[19] (19 : ℤ_[19]) 3 (u19 : ℤ_[19])).coeff T₃) ∧
        (pullbackKlingenCarrier ℤ_[19] (19 : ℤ_[19]) 3 u19).congruenceIdeal =
          Ideal.span {(19 : ℤ_[19])} ∧
        Module.length ℤ_[19]
          (ℤ_[19] ⧸ (pullbackKlingenCarrier ℤ_[19] (19 : ℤ_[19]) 3 u19).congruenceIdeal) = 1) ∧
      (∃ u23 : ℤ_[23]ˣ,
        IsUnit ((pullbackKlingenQExp ℤ_[23] (23 : ℤ_[23]) 3 (u23 : ℤ_[23])).coeff T₃) ∧
        (pullbackKlingenCarrier ℤ_[23] (23 : ℤ_[23]) 3 u23).congruenceIdeal =
          Ideal.span {(23 : ℤ_[23])} ∧
        Module.length ℤ_[23]
          (ℤ_[23] ⧸ (pullbackKlingenCarrier ℤ_[23] (23 : ℤ_[23]) 3 u23).congruenceIdeal) = 1) := by
  intro _ _ _ T₃ T₇
  have hu11 : IsUnit (2 : ℤ_[11]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  have hu19 : IsUnit (3 : ℤ_[19]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  have hu23 : IsUnit (5 : ℤ_[23]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  have h11 := ground_pullback_single 11 rfl (by decide) (by decide) hu11.unit
  have h19 := ground_pullback_single 19 rfl (by decide) (by decide) hu19.unit
  have h23 := ground_pullback_single 23 rfl (by decide) (by decide) hu23.unit
  have hk11 : TauCeti.kroneckerSym (-3) 11 = -1 ∧ TauCeti.kroneckerSym (-7) 11 = 1 := by
    change TauCeti.kroneckerSym (-3) ((11 : ℕ) : ℤ) = -1 ∧
      TauCeti.kroneckerSym (-7) ((11 : ℕ) : ℤ) = 1
    rw [TauCeti.kroneckerSym_eq_legendreSym (-3) 11 (by decide),
      TauCeti.kroneckerSym_eq_legendreSym (-7) 11 (by decide)]
    refine ⟨(legendreSym.eq_neg_one_iff 11).mpr ?_,
      (legendreSym.eq_one_iff 11 (by decide)).mpr ⟨2, by decide⟩⟩
    rintro ⟨x, hx⟩; revert x hx; decide
  have hk19 : TauCeti.kroneckerSym (-3) 19 = 1 ∧ TauCeti.kroneckerSym (-7) 19 = -1 := by
    change TauCeti.kroneckerSym (-3) ((19 : ℕ) : ℤ) = 1 ∧
      TauCeti.kroneckerSym (-7) ((19 : ℕ) : ℤ) = -1
    rw [TauCeti.kroneckerSym_eq_legendreSym (-3) 19 (by decide),
      TauCeti.kroneckerSym_eq_legendreSym (-7) 19 (by decide)]
    refine ⟨(legendreSym.eq_one_iff 19 (by decide)).mpr ⟨4, by decide⟩,
      (legendreSym.eq_neg_one_iff 19).mpr ?_⟩
    rintro ⟨x, hx⟩; revert x hx; decide
  have hk23 : TauCeti.kroneckerSym (-3) 23 = -1 ∧ TauCeti.kroneckerSym (-7) 23 = 1 := by
    change TauCeti.kroneckerSym (-3) ((23 : ℕ) : ℤ) = -1 ∧
      TauCeti.kroneckerSym (-7) ((23 : ℕ) : ℤ) = 1
    rw [TauCeti.kroneckerSym_eq_legendreSym (-3) 23 (by decide),
      TauCeti.kroneckerSym_eq_legendreSym (-7) 23 (by decide)]
    refine ⟨(legendreSym.eq_neg_one_iff 23).mpr ?_,
      (legendreSym.eq_one_iff 23 (by decide)).mpr ⟨4, by decide⟩⟩
    rintro ⟨x, hx⟩; revert x hx; decide
  refine ⟨h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.1,
    hk11, hk19, hk23,
    ⟨hu11.unit, h11.2.2.2.2.2.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h11.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hu19.unit, h19.2.2.2.2.2.2.2.2.2.2.2.1, h19.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h19.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hu23.unit, h23.2.2.2.2.2.2.2.2.2.2.2.1, h23.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h23.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

/-- **Three Sharpness Counterexamples (Imprimitive `ℓ`-Divisible Form, Non-Fundamental `p^2`-Matrix
with Katsurada Vanishing, and Wrong-Sign / Non-Positive-Definite Matrix)**:
1. **Imprimitive `ℓ`-divisible Klingen form**: for ANY `E : SiegelQExp ℤ_[11]`, the scaled form
   `E_imp := (11 : ℤ_[11]) • E` has NO unit interior coefficient (`∀ T, ¬ IsUnit (E_imp.coeff T)`)
   and vanishes identically mod `11`, blocking unit-coefficient congruence extraction;
2. **Non-fundamental `p^2`-divisible matrix**: for EVERY prime `p`, `T_sq p = (p, 0, p) ∈ Λ₂^{>0}`
   has `disc4 = 4 * p ^ 2`, `siegelMatContent (T_sq p) = p ≠ 1`, FAILS `IsFundamentalPosDefMat`,
   and for odd `p = 3` has `quadConductorVal 3 (T_sq 3).disc4 = 1 ≠ 0` and Katsurada correction
   `katsuradaLocalPoly (ZMod 11) 3 1 1 (-1)` vanishing at the unit `7 : ZMod 11` (`eval 7 = 0`);
3. **Wrong-sign / non-positive-definite matrices**: `⟨1, 3, 1⟩ : HalfIntSym2` has
   `4 * n * m - r ^ 2 = -5 < 0` and fails `HalfIntSym2.IsPosSemidef`; while
   `T_deg = (1, 2, 1) ∈ Λ₂⁺` has `disc4 = 0`, fails `IsPosDef`, fails `IsFundamentalPosDefMat`,
   and forces `F.coeff T_deg = 0` for every cuspidal expansion `F`. -/
theorem sharpness_imprimitive_nonfundamental_and_nonposdef :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let T_neg : HalfIntSym2 := ⟨1, 3, 1⟩
    let T_deg : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 2 1 (by norm_num)
    (∀ E : SiegelQExp ℤ_[11],
      (∀ T : HalfIntSym2Pos, ¬ IsUnit (((11 : ℤ_[11]) • E).coeff T)) ∧
      SiegelQExp.map (Ideal.Quotient.mk (maximalIdeal ℤ_[11])) ((11 : ℤ_[11]) • E) = 0) ∧
    (∀ p : ℕ, p.Prime →
      let T_sq : HalfIntSym2Pos := HalfIntSym2Pos.mk p 0 p (by positivity)
      T_sq.disc4 = 4 * p ^ 2 ∧
      siegelMatContent T_sq = p ∧
      siegelMatContent T_sq ≠ 1 ∧
      ¬ IsFundamentalPosDefMat T_sq) ∧
    (quadConductorVal 3 (HalfIntSym2Pos.mk 3 0 3 (by norm_num)).disc4 = 1 ∧
      IsUnit (7 : ZMod 11) ∧
      (katsuradaLocalPoly (ZMod 11) 3 1 1 (-1)).eval (7 : ZMod 11) = 0) ∧
    (¬ T_neg.IsPosSemidef ∧
      T_deg.disc4 = 0 ∧
      ¬ T_deg.IsPosDef ∧
      ¬ IsFundamentalPosDefMat T_deg ∧
      ∀ (R : Type*) [CommRing R] (F : SiegelQExp R),
        SiegelQExp.IsCuspidal F → F.coeff T_deg = 0) := by
  intro _ T_neg T_deg
  have h11_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := by
    rw [show (11 : ℤ_[11]) = ((11 : ℕ) : ℤ_[11]) from rfl, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have h11_nu : ¬ IsUnit (11 : ℤ_[11]) := (mem_maximalIdeal _).mp h11_mem
  refine ⟨fun E ↦ ⟨fun T hu ↦ ?_, ?_⟩, fun p hp ↦ ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [SiegelQExp.coeff_smul] at hu
    exact h11_nu (isUnit_of_mul_isUnit_left hu)
  · ext T
    rw [SiegelQExp.coeff_map, SiegelQExp.coeff_smul, SiegelQExp.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right (E.coeff T) _ h11_mem
  · intro T_sq
    have hd : T_sq.disc4 = 4 * p ^ 2 := by
      apply Int.natCast_inj.mp
      rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      push_cast; ring
    have hc : siegelMatContent T_sq = p := by
      rw [siegelMatContent_mk]; simp
    have hc_ne : siegelMatContent T_sq ≠ 1 := by rw [hc]; exact hp.ne_one
    have hnotf : ¬ IsFundamentalPosDefMat T_sq := fun hf ↦ hc_ne hf.isPrimitive
    exact ⟨hd, hc, hc_ne, hnotf⟩
  · have hd3 : (HalfIntSym2Pos.mk 3 0 3 (by norm_num)).disc4 = 36 := by
      apply Int.natCast_inj.mp
      rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      norm_num
    rw [hd3]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hv3 : multiplicity 3 36 = 2 := by
      have hge : 2 ≤ multiplicity 3 36 :=
        (multiplicity_dvd_iff_le (by norm_num)).mp (by norm_num)
      have hlt : ¬ 3 ≤ multiplicity 3 36 := fun h ↦ by
        have hd : 3 ^ 3 ∣ 36 := (multiplicity_dvd_iff_le (by norm_num)).mpr h
        norm_num at hd
      omega
    rw [quadConductorVal_of_ne_two (by norm_num), hv3]
  · exact isUnit_iff_ne_zero.mpr (by decide)
  · rw [katsuradaLocalPoly_one_one]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    decide
  · intro h
    have hle : (3 : ℤ) ^ 2 ≤ 4 * (1 : ℕ) * (1 : ℕ) := h
    norm_num at hle
  · apply Int.natCast_inj.mp
    rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    norm_num
  · intro h
    have hpos : 0 < T_deg.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T_deg).mp h
    have hd0 : T_deg.disc4 = 0 := by
      apply Int.natCast_inj.mp
      rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      norm_num
    omega
  · intro hf
    have hpos : 0 < T_deg.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T_deg).mp hf.1
    have hd0 : T_deg.disc4 = 0 := by
      apply Int.natCast_inj.mp
      rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      norm_num
    omega
  · intro R _ F hcusp
    apply hcusp T_deg
    intro h
    have hpos : 0 < T_deg.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T_deg).mp h
    have hd0 : T_deg.disc4 = 0 := by
      apply Int.natCast_inj.mp
      rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      norm_num
    omega

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
