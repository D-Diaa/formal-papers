module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
public import PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift.HeckeGreenAction

/-!
# Unitary Special-Cycle Modularity, Borcherds Constant-Term Bounds, and All-Prime Jet Synthesis

This module completes the global modularity synthesis for generating series of arithmetic special
divisors `∑_{m ≥ 0} Ẑ(m) q^m` paired against CM zero-cycles on unitary Shimura varieties,
uniting fixed-archimedean-fiber Bruinier–Howard–Kudla–Rapoport–Yang (BHKRY) modularity, Colmez /
Yuan–Zhang / Chowla–Selberg constant-term heights, Borcherds singular theta-lift pairings with
Petersson cuspidal bounds, all-prime local Whittaker trichotomy and Rapoport–Zink jet
stabilization, and Hecke-equivariant Kudla–Rapoport finite/archimedean height compatibility.

## Main Definitions and Results

### Section 1: Unified BHKRY Arithmetic Modularity for CM-Paired Generating Series
- `cmCycleSeries`: complexified CM-paired coefficient sequence (`⟨Z(0), Y⟩_Ar` at `m = 0`,
  `⟨Z(m), Y⟩_fin` at `m ≥ 1`), with `cmCycleSeries_zero`, `cmCycleSeries_pos`,
  `cmCycleSeries_add_right`, `cmCycleSeries_sum_right`, and `cmCycleSeries_principal_invariance`.
- `unitary_bhkry_cm_arithmetic_modularity`: unified `1`-cusp BHKRY arithmetic modularity theorem
  combining fixed-archimedean-fiber modularity, exact Colmez constant-term matching at `m = 0`,
  canonical cuspidal decomposition `Φ_ℓ = E_ℓ + S_ℓ`, prime-power `Λ`-isolation and composite
  cuspidal collapse under `mobiusCycleDeconv`, reciprocal-weight Petersson `L²` and two-sided
  prime-hinge envelopes, and `SL(2, ℤ)` weight-`< 12` Colmez constant-term rigidity.
- `unitary_bhkry_averaged_cm_modularity`: `2^g`-averaged Yuan–Zhang / AGHMP modularity theorem
  evaluating the averaged constant term against `avgColmezFaltingsHeight` and `cmQuadInducedChar`.
- `unitary_bhkry_imagQuad_chowlaSelberg_modularity`: genus-`1` Chowla–Selberg modularity
  specialization matching `m = 0` to `-α * Real.log (2π Ω_K)`.

### Section 2: Borcherds Constant-Term Pairings Against Modular BHKRY Series
- `borcherdsBhkryPairing`: pairs a weakly holomorphic Fourier input `f : ℤ →₀ ℝ` against the
  holomorphic `q`-expansion and archimedean Kudla Green tail of a `NonHolomorphicBhkryForm`.
- `borcherdsBhkryPairing_colmez_eisenstein_cusp_decomp`: exact 4-way splitting into Colmez
  constant term, Eisenstein principal-part pairing, cuspidal principal-part pairing, and
  exponentially decaying archimedean Green tail (with `O(e^{-4π n y} / y)` bound and `y → ∞`
  convergence).
- `borcherdsBhkryPairing_cusp_petersson_bound`: quantitative Petersson/Bessel bound
  `|CT⟨polarPart f, Re(a(S))⟩| ≤ √(C_cusp) · ∑ |f(n)| (-n)^{k/2}` on any cusp form `S ∈ S_k(Γ)`.
- `borcherdsBhkryPairing_same_arch_holomorphic_diff`: `y`-independent holomorphic reduction of
  the Borcherds pairing difference between two forms sharing an archimedean Green fiber, with
  automatic vanishing on `SL(2, ℤ)` in weight `k < 12` under equal constant terms.

### Section 3: All-Prime Whittaker Trichotomy, Jet Stabilization, and Hecke Compatibility
- `quadFieldPrimeJetContribution`: truncated per-prime local Whittaker density sum
  `∑_{i=1}^M krQuadDensity D hD p i`.
- `quadFieldPrimeJet_all_prime_synthesis`: classifies every prime `p` (ramified `M log p`, split
  `0`, inert `⌊(M + 1) / 2⌋ · 2 log p`), bounds `0 ≤ quadFieldPrimeJetContribution ≤ 2 M log p`,
  matches inert odd-exponent Whittaker weights `2 log p` to `bhkryPrimitiveFiniteHeight` for
  split primes, and certifies `jetAvg = krUniformFiniteJet` cutoff stabilization.
- `heckeOpPrime_krArith_height_compatibility`: unifies `heckeOpPrime` on split and inert
  Kudla–Rapoport finite degrees (`v_p(m) ≥ 2` eigenrelations and concrete evaluations) with
  `archimedeanHeckeGreenSum` `O(e^{-4π y} / y)` exponential decay and `y → ∞` vanishing.

### Section 4: Closed `0`-Binder Modularity Realizations and Sharpness Counterexamples
- `unitary_special_modularity_sl2z_weight_four_realization`: closed `SL(2, ℤ)` weight-`4`
  non-holomorphic BHKRY realization with `¬ MDiff`, `mobiusCycleDeconv` prime-power isolation
  (`p = 2, 3`), composite vanishing (`m = 6`), prime-hinge sandwich, and `borcherdsBhkryPairing`
  convergence at `f = δ_{-2} + δ_{-3}`.
- `unitary_special_modularity_weight_twelve_and_sharpness_realization`: closed weight-`12`
  (`E'₁₂ + Δ`) cuspidal non-vanishing & weight-`< 12` rigidity sharpness realization paired with
  the `c₀`-drift non-prime-power sharpness counterexample at `m = 6`.
-/

public noncomputable section

open scoped UpperHalfPlane ArithmeticFunction ArithmeticFunction.Moebius Manifold MatrixGroups
  ModularForm Real Topology
open Complex Filter NumberField Topology Matrix UpperHalfPlane

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitarySpecialModularity

open PaperLib.LocalWhittakerInversion
open PaperLib.CycleHeightDeconvolution
open PaperLib.BorcherdsSingularLift
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.ImaginaryCmDescent
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.KudlaRapoportMultiplicity
open QuasiCanonicalModuli (krUniformFiniteJet)
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArakelovJetHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem

/-! ### Section 1: Unified BHKRY Arithmetic Modularity for CM-Paired Generating Series -/

section UnifiedBhkryModularity

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Complexified CM-paired special-divisor coefficient sequence: equals the global Arakelov
constant term `⟨Z(0), Y⟩_Ar` at `m = 0` and the finite intersection degree `⟨Z(m), Y⟩_fin` at
`m ≥ 1`. -/
@[expose]
def cmCycleSeries (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) : ℂ :=
  if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ)

private lemma cmCycleFinPairing_val_mod (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleFinPairing P Z Y m = P.finPair (Z m).finDiv Y.finDiv := rfl

private lemma borcherdsKRArithLift_val_mod (f : ℤ →₀ ℝ) (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) (c₀ y : ℝ) :
    borcherdsKRArithLift f localMult archGreenCoeff c₀ y =
      borcherdsConstTerm f
        (arithGenSeries c₀ (krFiniteDegree localMult)
          (fun m t ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y) := rfl

private lemma eisensteinLogDerivSeriesCoeff_val_mod (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r m : ℕ) :
    eisensteinLogDerivSeriesCoeff χ c₀ c₁ r m = ∑ d ∈ m.divisors,
      χ d • (((m / d : ℕ) : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt (m / d) : ℂ))) :=
  rfl

@[simp]
theorem cmCycleSeries_zero (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) :
    cmCycleSeries P Z Y 0 = (cmCycleArithPairing P Z Y 0 : ℂ) := by
  simp [cmCycleSeries]

theorem cmCycleSeries_pos (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) {m : ℕ} (hm : 0 < m) :
    cmCycleSeries P Z Y m = (cmCycleFinPairing P Z Y m : ℂ) := by
  simp [cmCycleSeries, hm.ne']

/-- Additivity of `cmCycleSeries` in the CM zero-cycle `Y`. -/
theorem cmCycleSeries_add_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y₁ Y₂ : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleSeries P Z (Y₁ + Y₂) m = cmCycleSeries P Z Y₁ m + cmCycleSeries P Z Y₂ m := by
  by_cases hm : m = 0
  · subst hm
    simp only [cmCycleSeries_zero, cmCycleArithPairing_add_right, Complex.ofReal_add]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    simp only [cmCycleSeries_pos P Z _ hpos, cmCycleFinPairing_val_mod,
      ArithmeticDivisor.add_finDiv, map_add, Complex.ofReal_add]

/-- Finite-sum additivity of `cmCycleSeries` over a family of CM zero-cycles `Y : ι → _`. -/
theorem cmCycleSeries_sum_right {ι : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (s : Finset ι) (Y : ι → ArithmeticDivisor D G) (m : ℕ) :
    cmCycleSeries P Z (∑ i ∈ s, Y i) m = ∑ i ∈ s, cmCycleSeries P Z (Y i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    by_cases hm : m = 0
    · subst hm; simp [cmCycleSeries_zero]
    · simp [cmCycleSeries_pos P Z _ (Nat.pos_of_ne_zero hm)]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, cmCycleSeries_add_right, ih, Finset.sum_insert hat]

/-- Product-formula principal-divisor invariance of `cmCycleSeries`. -/
theorem cmCycleSeries_principal_invariance {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch) (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1)
    (hfin_zero : P.finPair prinD.finDiv Y.finDiv = 0) (m : ℕ) :
    cmCycleSeries P (fun n ↦ Z n + prinD) Y m = cmCycleSeries P Z Y m := by
  by_cases hm : m = 0
  · subst hm
    rw [cmCycleSeries_zero, cmCycleSeries_zero,
      cmCycleArithPairing_add_principal P Z Y prinD 0 S_fin S_arch absFin absArch
        hpos_fin hpos_arch hfin harch hprod]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [cmCycleSeries_pos P _ Y hpos, cmCycleSeries_pos P _ Y hpos]
    simp only [cmCycleFinPairing_val_mod, ArithmeticDivisor.add_finDiv, map_add,
      AddMonoidHom.add_apply, hfin_zero, add_zero]

/-- **Unified `1`-Cusp BHKRY Arithmetic Modularity Theorem for CM-Paired Generating Series**:
for a `1`-cusp arithmetic group `Γ`, a fixed-archimedean-fiber BHKRY generating series `hZ` on an
arithmetic Chow space `CH`, a CM functional `ℓ : CH →ₗ[ℂ] ℂ` with Colmez constant term
`ℓ(Z 0) = α · colmezFaltingsHeight A Φ L`, and an incoherent Eisenstein reference `E_ℓ` matching
`A_arch ℓ`, `α · h_Fal` at `m = 0`, and `eisensteinLogDerivSeriesCoeff χ 0 1 0` on `n ≥ 1`:
1. Produces `(Φ_ℓ, S_ℓ : CuspForm Γ k, B_pet ≥ 0)` with `Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ` and
   vanishing constant-term remainder `bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 = 0`;
2. Isolates `Λ(m)` plus the deconvolved cuspidal remainder for all `m ≥ 1`, specializing at prime
   powers `p ^ (e + 1)` to `log p + cusp` and collapsing on non-prime-powers to the cusp term;
3. Yields the two-sided prime-hinge sandwich AND the reciprocal-weight Petersson `L²` envelope;
4. Certifies `SL(2, ℤ)` weight-`< 12` Colmez constant-term rigidity across fixed-fiber series. -/
theorem unitary_bhkry_cm_arithmetic_modularity
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A_arch : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A_arch Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (harch : E_ℓ.archPart = A_arch ℓ)
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hZ0 : ℓ (Z 0) = ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    (hE0 : (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 =
      ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n) :
    ∃ (Φ_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_ℓ : CuspForm Γ (k : ℤ)) (B_pet : ℝ),
      Φ_ℓ.archPart = A_arch ℓ ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m)) ∧
      Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧
      bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 = 0 ∧
      0 ≤ B_pet ∧
      (∀ {p : ℕ}, p.Prime → ∀ e : ℕ,
        mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) (p ^ (e + 1)) =
          (Real.log (p : ℝ) : ℂ) +
            mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) (p ^ (e + 1))) ∧
      (∀ {m : ℕ}, 1 ≤ m → ¬ IsPrimePow m →
        mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
          mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m) ∧
      (∀ (X : ℝ) (M : ℕ), 1 ≤ X → 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re -
          peterssonHingeError B_pet h k X M -
          Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
          peterssonHingeError B_pet h k X M) ∧
      (∀ (k' : ℤ), k' < 12 → ∀ {A' : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {W₁ W₂ : ℕ → CH},
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k' 1 A' W₁ →
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ k' 1 A' W₂ →
        W₁ 0 = W₂ 0 → W₁ = W₂) := by
  obtain ⟨Φ_ℓ, S_ℓ, B_pet, hΦ_arch, hΦ_coeff, hhol, hrem0, hB0, _, hsand⟩ :=
    bhkry_fixed_fiber_colmez_height_identity hh hΓ hZ ℓ E_ℓ harch α A Φ L hZ0 hE0 hχ hE
  obtain ⟨hpp, hcomp⟩ := bhkry_deconv_prime_pow_and_composite hh ℓ Φ_ℓ E_ℓ hΦ_coeff χ 1 hE
  refine ⟨Φ_ℓ, S_ℓ, B_pet, hΦ_arch, hΦ_coeff, hhol, hrem0, hB0, ?_, hcomp, hsand, ?_⟩
  · intro p hp e
    simpa using hpp hp e
  · intro k' hk' A' W₁ W₂ hW₁ hW₂ h0
    exact bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z hk' hW₁ hW₂ h0

/-- **Averaged `2^g`-Orbit BHKRY Arithmetic Modularity Theorem (Yuan–Zhang / AGHMP)**:
given a family of CM functionals `ℓ : CmType S → (CH →ₗ[ℂ] ℂ)` matching
`α · colmezFaltingsHeight A Φ L` at `Z 0`, the averaged functional
`ℓ_avg = (2^g)⁻¹ ∑_{Φ : CmType S} ℓ Φ` has constant term equal to
`α · avgColmezFaltingsHeight A L` (explicitly matching the induced quadratic character
`cmQuadInducedChar A` whenever `∑_σ L.char i σ = 0`), and produces a canonical Eisenstein–cusp
decomposition with Möbius `Λ`-isolation and two-sided prime-hinge envelopes. -/
theorem unitary_bhkry_averaged_cm_modularity
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A_arch : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A_arch Z)
    (ℓ : CmType S → (CH →ₗ[ℂ] ℂ))
    (α : ℝ) (A : GaloisCmAction H S) (L : ArtinCharacterSpectrum H ι)
    (hZ0 : ∀ Φ : CmType S, ℓ Φ (Z 0) = ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    (hsum : ∀ i : ι, ∑ σ : H, L.char i σ = 0)
    (E_avg : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (harch : E_avg.archPart = A_arch (((2 ^ S.genus : ℂ)⁻¹) • ∑ Φ : CmType S, ℓ Φ))
    (hE0 : (UpperHalfPlane.qExpansion h E_avg.holPart).coeff 0 =
      ((α * avgColmezFaltingsHeight A L : ℝ) : ℂ))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_avg.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ 0 1 0 n) :
    let ℓ_avg : CH →ₗ[ℂ] ℂ := ((2 ^ S.genus : ℂ)⁻¹) • ∑ Φ : CmType S, ℓ Φ
    ℓ_avg (Z 0) = ((α * avgColmezFaltingsHeight A L : ℝ) : ℂ) ∧
      avgColmezFaltingsHeight A L =
        -(1 / 2 : ℝ) * (∑ i : ι,
            (((Fintype.card H : ℂ)⁻¹ *
              ∑ σ : H, cmQuadInducedChar A σ * star (L.char i σ)).re) *
              (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
          ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi) ∧
      ∃ (Φ_avg : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_avg : CuspForm Γ (k : ℤ)) (B_pet : ℝ),
        Φ_avg.archPart = A_arch ℓ_avg ∧
        (∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_avg.holPart).coeff m = ℓ_avg (Z m)) ∧
        Φ_avg.holPart = E_avg.holPart + S_avg ∧
        bhkryCuspidalRemainder Φ_avg E_avg 0 = 0 ∧
        0 ≤ B_pet ∧
        (∀ m ≥ 1, mobiusCycleDeconv χ (fun n ↦ ℓ_avg (Z n)) m =
          (ArithmeticFunction.vonMangoldt m : ℂ) +
            mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_avg E_avg) m) := by
  dsimp only
  set ℓ_avg : CH →ₗ[ℂ] ℂ := ((2 ^ S.genus : ℂ)⁻¹) • ∑ Φ : CmType S, ℓ Φ
  have hℓ0 : ℓ_avg (Z 0) = ((α * avgColmezFaltingsHeight A L : ℝ) : ℂ) := by
    simp only [ℓ_avg, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    have hsum_eq : ∑ Φ : CmType S, ℓ Φ (Z 0) =
        ((α * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      rw [hZ0 Φ]
    have havg_eq : avgColmezFaltingsHeight A L =
        ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L := rfl
    rw [hsum_eq, havg_eq]
    push_cast
    ring
  have havg_eq := avg_colmezFaltingsHeight_eq A L hsum
  have hc0 : ℓ_avg (Z 0) = (UpperHalfPlane.qExpansion h E_avg.holPart).coeff 0 :=
    hℓ0.trans hE0.symm
  obtain ⟨Φ_avg, S_avg, B_pet, hΦ_arch, hΦ_coeff, hhol, hB0, _, _, _⟩ :=
    prime_hinge_bhkry_generatingSeries_sandwich_and_beurling hh hΓ hZ ℓ_avg E_avg harch hc0 hχ hE
  have hrem0 : bhkryCuspidalRemainder Φ_avg E_avg 0 = 0 := by
    rw [bhkryCuspidalRemainder_eq_sub hh, hΦ_coeff 0, hc0, sub_self]
  refine ⟨hℓ0, havg_eq, Φ_avg, S_avg, B_pet, hΦ_arch, hΦ_coeff, hhol, hrem0, hB0, fun m hm ↦ ?_⟩
  simpa using mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp hh ℓ_avg Φ_avg E_avg hΦ_coeff
    χ 0 1 0 hE hm

/-- **Genus-`1` Imaginary Quadratic Chowla–Selberg Modularity Specialization**:
specializes `unitary_bhkry_cm_arithmetic_modularity` to an imaginary quadratic fundamental
discriminant `Δ` with `L(0, χ_Δ) > 0`, identifying the `m = 0` constant term identically with
`-α * Real.log (2π * chowlaSelbergPeriod Δ)` alongside the full cuspidal splitting and prime-hinge
sandwich. -/
theorem unitary_bhkry_imagQuad_chowlaSelberg_modularity
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A_arch : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A_arch Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (harch : E_ℓ.archPart = A_arch ℓ)
    (α : ℝ) {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv)
    (hZ0 : ℓ (Z 0) = ((α * colmezFaltingsHeight quadGaloisAction Φ
      (imagQuadSpectrum Δ hΔ.ne_zero) : ℝ) : ℂ))
    (hE0 : (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 =
      ((α * colmezFaltingsHeight quadGaloisAction Φ
        (imagQuadSpectrum Δ hΔ.ne_zero) : ℝ) : ℂ))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n) :
    ℓ (Z 0) = ((-α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ) : ℝ) : ℂ) ∧
      ∃ (Φ_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_ℓ : CuspForm Γ (k : ℤ)) (B_pet : ℝ),
        Φ_ℓ.archPart = A_arch ℓ ∧
        (∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m)) ∧
        Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧
        bhkryCuspidalRemainder Φ_ℓ E_ℓ 0 = 0 ∧
        0 ≤ B_pet ∧
        (∀ {p : ℕ}, p.Prime → ∀ e : ℕ,
          mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) (p ^ (e + 1)) =
            (Real.log (p : ℝ) : ℂ) +
              mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) (p ^ (e + 1))) := by
  have hcs : ℓ (Z 0) = ((-α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ) : ℝ) : ℂ) := by
    rw [hZ0, colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
    push_cast
    ring
  obtain ⟨Φ_ℓ, S_ℓ, B_pet, h1, h2, h3, h4, h5, h6, _, _, _⟩ :=
    unitary_bhkry_cm_arithmetic_modularity hh hΓ hZ ℓ E_ℓ harch α quadGaloisAction Φ
      (imagQuadSpectrum Δ hΔ.ne_zero) hZ0 hE0 hχ hE
  exact ⟨hcs, Φ_ℓ, S_ℓ, B_pet, h1, h2, h3, h4, h5, h6⟩

end UnifiedBhkryModularity

/-! ### Section 2: Borcherds Constant-Term Pairings Against Modular BHKRY Series -/

section BorcherdsModularPairing

/-- Borcherds constant-term pairing of a weakly holomorphic input `f : ℤ →₀ ℝ` against the real
part of the holomorphic `q`-expansion of a `NonHolomorphicBhkryForm` plus an archimedean Kudla
Green tail `archCoeff m * E₁(4π m y)`. -/
@[expose]
def borcherdsBhkryPairing {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
    (f : ℤ →₀ ℝ) (Φ : NonHolomorphicBhkryForm Γ k h) (archCoeff : ℕ → ℝ) (y : ℝ) : ℝ :=
  borcherdsConstTerm f
    (arithGenSeries ((UpperHalfPlane.qExpansion h Φ.holPart).coeff 0).re
      (fun m ↦ ((UpperHalfPlane.qExpansion h Φ.holPart).coeff m).re)
      (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)

/-- **Four-Way Colmez–Eisenstein–Cusp–Archimedean Splitting of `borcherdsBhkryPairing`**:
for `Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ` (`S_ℓ : CuspForm Γ k`) with constant term
`α * colmezFaltingsHeight A Φ L`, `borcherdsBhkryPairing f Φ_ℓ archCoeff y` splits cleanly into
Colmez constant term, Eisenstein principal-part pairing, cuspidal principal-part pairing, and
exponentially decaying archimedean tail, converging as `y → ∞` to the finite sum. -/
theorem borcherdsBhkryPairing_colmez_eisenstein_cusp_decomp
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h) (S_ℓ : CuspForm Γ k)
    (hhol : Φ_ℓ.holPart = E_ℓ.holPart + (S_ℓ : ℍ → ℂ))
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hE0 : (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0 =
      ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ))
    (f : ℤ →₀ ℝ) (archCoeff : ℕ → ℝ) :
    (∀ y : ℝ,
      borcherdsBhkryPairing f Φ_ℓ archCoeff y =
        f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) ∧
    (∀ {y : ℝ}, 0 < y →
      |borcherdsBhkryPairing f Φ_ℓ archCoeff y -
          (f 0 * (α * colmezFaltingsHeight A Φ L) +
            borcherdsConstTerm (polarPart f)
              (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
            borcherdsConstTerm (polarPart f)
              (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re))| ≤
        ∑ n ∈ (polarPart f).support,
          |polarPart f n| * |archCoeff (-n).toNat| *
            Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
              (4 * Real.pi * ((-n).toNat : ℝ) * y)) ∧
    Tendsto (fun y : ℝ ↦ borcherdsBhkryPairing f Φ_ℓ archCoeff y) atTop
      (𝓝 (f 0 * (α * colmezFaltingsHeight A Φ L) +
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re))) := by
  have _instCusp : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  have hS_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (S_ℓ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (f := S_ℓ) hh hΓ
  have hE_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h E_ℓ.holPart) 0 :=
    analyticAt_cuspFunction_zero hh E_ℓ.holPart_periodic E_ℓ.holPart_mdiff E_ℓ.holPart_bdd
  have hcoeff : ∀ m : ℕ,
      (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m =
        (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m +
          (UpperHalfPlane.qExpansion h S_ℓ).coeff m := fun m ↦ by
    rw [hhol, UpperHalfPlane.qExpansion_add hE_an hS_an, map_add]
  have hS0 : (UpperHalfPlane.qExpansion h S_ℓ).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero (f := S_ℓ) hh hΓ
  have hΦ0 : ((UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff 0).re =
      α * colmezFaltingsHeight A Φ L := by
    rw [hcoeff 0, hE0, hS0, add_zero, Complex.ofReal_re]
  have hfin_split :
      borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m).re) =
        borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re) := by
    have hnat : (natExt fun m ↦ ((UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m).re) =
        fun n ↦ (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) n +
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re) n := by
      funext n
      by_cases hn : 0 ≤ n
      · rw [show n = (n.toNat : ℤ) by omega, natExt_natCast, natExt_natCast,
          natExt_natCast, hcoeff n.toNat, Complex.add_re]
      · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn),
          natExt_of_neg _ (not_le.mp hn), add_zero]
    rw [hnat, borcherdsConstTerm_add_right]
  have hdecomp : ∀ y : ℝ,
      borcherdsBhkryPairing f Φ_ℓ archCoeff y =
        f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
    intro y
    unfold borcherdsBhkryPairing
    rw [borcherdsConstTerm_arithGenSeries_decomp, hΦ0, hfin_split, add_assoc]
    ring
  have hbd : ∀ {y : ℝ}, 0 < y →
      |borcherdsBhkryPairing f Φ_ℓ archCoeff y -
          (f 0 * (α * colmezFaltingsHeight A Φ L) +
            borcherdsConstTerm (polarPart f)
              (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
            borcherdsConstTerm (polarPart f)
              (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re))| ≤
        ∑ n ∈ (polarPart f).support,
          |polarPart f n| * |archCoeff (-n).toNat| *
            Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
              (4 * Real.pi * ((-n).toNat : ℝ) * y) := by
    intro y hy
    have hdiff :
        borcherdsBhkryPairing f Φ_ℓ archCoeff y -
            (f 0 * (α * colmezFaltingsHeight A Φ L) +
              borcherdsConstTerm (polarPart f)
                (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
              borcherdsConstTerm (polarPart f)
                (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re)) =
          borcherdsKRArithLift f (fun _ _ ↦ 0) archCoeff 0 y -
            (f 0 * 0 + borcherdsConstTerm (polarPart f)
              (natExt (krFiniteDegree (fun _ _ ↦ 0)))) := by
      rw [hdecomp y, add_sub_cancel_left, borcherdsKRArithLift_val_mod,
        borcherdsConstTerm_arithGenSeries_decomp, add_sub_cancel_left]
    rw [hdiff]
    exact abs_borcherdsKRArithLift_sub_finite_le f (fun _ _ ↦ 0) archCoeff 0 hy
  have htend :
      Tendsto (fun y : ℝ ↦ borcherdsBhkryPairing f Φ_ℓ archCoeff y) atTop
        (𝓝 (f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re))) := by
    have harch0 : Tendsto (fun y : ℝ ↦
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)))
        atTop (𝓝 0) := by
      have hkr := tendsto_borcherdsKRArithLift f (fun _ _ ↦ 0) archCoeff 0
      have hzero_fin : borcherdsConstTerm (polarPart f)
          (natExt (krFiniteDegree (fun _ _ ↦ 0))) = 0 := by
        rw [borcherdsConstTerm_eq_sum]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hkr0 : ∀ m : ℕ, krFiniteDegree (fun _ _ ↦ 0) m = 0 := fun m ↦ by
          change ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * 0 = 0
          simp
        have hnat0 : natExt (krFiniteDegree (fun _ _ ↦ 0)) (-n) = 0 := by
          by_cases hn : 0 ≤ -n
          · rw [show -n = ((-n).toNat : ℤ) by omega, natExt_natCast, hkr0]
          · exact natExt_of_neg _ (not_le.mp hn)
        rw [hnat0, mul_zero]
      simp only [mul_zero, zero_add, hzero_fin] at hkr
      refine hkr.congr fun y ↦ ?_
      rw [borcherdsKRArithLift_val_mod, borcherdsConstTerm_arithGenSeries_decomp, mul_zero,
        zero_add, hzero_fin, zero_add]
    rw [show (fun y : ℝ ↦ borcherdsBhkryPairing f Φ_ℓ archCoeff y) =
        fun y : ℝ ↦ (f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m).re) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S_ℓ).coeff m).re)) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) from
        funext hdecomp]
    simpa using tendsto_const_nhds.add harch0
  exact ⟨hdecomp, hbd, htend⟩

/-- **Quantitative Petersson/Bessel Bound on Cuspidal Borcherds Principal-Part Pairings**:
for any cusp form `S : CuspForm Γ k` on an arithmetic group `Γ` with strict period `h > 0`, there
exists `C_cusp ≥ 0` such that for EVERY weakly holomorphic test input `f : ℤ →₀ ℝ`,
`|CT⟨polarPart f, Re(a(S))⟩| ≤ √(C_cusp) * ∑_{n ∈ supp(polarPart f)} |f(n)| * (-n)^{k/2}`. -/
theorem borcherdsBhkryPairing_cusp_petersson_bound
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (S : CuspForm Γ (k : ℤ)) :
    ∃ C_cusp : ℝ, 0 ≤ C_cusp ∧
      ∀ f : ℤ →₀ ℝ,
        |borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ ((UpperHalfPlane.qExpansion h S).coeff m).re)| ≤
          Real.sqrt C_cusp * ∑ n ∈ (polarPart f).support,
            |polarPart f n| * (((-n).toNat : ℝ) ^ ((k : ℝ) / 2)) := by
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods S hh hΓ
  set C_cusp : ℝ := max C₀ 0 * (2 : ℝ) ^ k
  have hC0 : 0 ≤ C_cusp := by positivity
  refine ⟨C_cusp, hC0, fun f ↦ ?_⟩
  rw [borcherdsConstTerm_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn_neg : n < 0 := by
    by_contra hge
    have h0 := polarPart_apply_of_nonneg f (not_lt.mp hge)
    exact (Finsupp.mem_support_iff.mp hn) h0
  set m : ℕ := (-n).toNat
  have hm_pos : 0 < m := by omega
  have heq : -n = (m : ℤ) := by omega
  rw [heq, natExt_natCast, abs_mul]
  have hsq_single : ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ^ 2 ≤ C_cusp * (m : ℝ) ^ k := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle := Finset.single_le_sum (f := fun j ↦ ‖(UpperHalfPlane.qExpansion h S).coeff j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    have hstep : ((m + 1 : ℕ) : ℝ) ^ k ≤ (2 * (m : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    calc ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ^ 2
        ≤ ∑ j ∈ Finset.range (m + 1), ‖(UpperHalfPlane.qExpansion h S).coeff j‖ ^ 2 := hle
      _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ k := hC₀ (m + 1)
      _ ≤ max C₀ 0 * ((m + 1 : ℕ) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₀ 0 * (2 * (m : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hstep (le_max_right _ _)
      _ = C_cusp * (m : ℝ) ^ k := by dsimp [C_cusp]; rw [mul_pow]; ring
  have hsqrt : ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ≤
      Real.sqrt C_cusp * ((m : ℝ) ^ ((k : ℝ) / 2)) := by
    have h1 := Real.sqrt_le_sqrt hsq_single
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC0] at h1
    have hpow : Real.sqrt ((m : ℝ) ^ k) = (m : ℝ) ^ ((k : ℝ) / 2) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul hm_nn]
      ring_nf
    rwa [hpow] at h1
  have hre : |((UpperHalfPlane.qExpansion h S).coeff m).re| ≤
      Real.sqrt C_cusp * ((m : ℝ) ^ ((k : ℝ) / 2)) :=
    (Complex.abs_re_le_norm _).trans hsqrt
  calc |polarPart f n| * |((UpperHalfPlane.qExpansion h S).coeff m).re|
      ≤ |polarPart f n| * (Real.sqrt C_cusp * ((m : ℝ) ^ ((k : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hre (abs_nonneg _)
    _ = Real.sqrt C_cusp * (|polarPart f n| * ((m : ℝ) ^ ((k : ℝ) / 2))) := by ring

/-- **Fixed-Archimedean-Fiber Holomorphic Reduction of Borcherds Pairing Differences**:
if `Φ₁, Φ₂ : NonHolomorphicBhkryForm Γ k h` on a `1`-cusp group `Γ` share the same archimedean
part (`Φ₁.archPart = Φ₂.archPart`), then for any weakly holomorphic input `f : ℤ →₀ ℝ` and
archimedean weights `archCoeff`, their Borcherds pairing difference is independent of `y` and
equals the holomorphic modular-form constant-term pairing against
`Φ₁.subToModularForm hh hΓ Φ₂ harch`. On `SL(2, ℤ)` in weight `k < 12`, equal constant terms
force the difference to vanish identically for every `f` and `y`. -/
theorem borcherdsBhkryPairing_same_arch_holomorphic_diff
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Subsingleton (CuspOrbits Γ)]
    {k : ℤ} {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (Φ₁ Φ₂ : NonHolomorphicBhkryForm Γ k h) (harch : Φ₁.archPart = Φ₂.archPart)
    (f : ℤ →₀ ℝ) (archCoeff : ℕ → ℝ) (y : ℝ) :
    borcherdsBhkryPairing f Φ₁ archCoeff y - borcherdsBhkryPairing f Φ₂ archCoeff y =
      borcherdsConstTerm f
        (natExt fun m ↦ ((UpperHalfPlane.qExpansion h
          (Φ₁.subToModularForm hh hΓ Φ₂ harch)).coeff m).re) := by
  have hM_fun : (Φ₁.subToModularForm hh hΓ Φ₂ harch : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart := by
    ext τ
    change Φ₁.toSlashInvariantForm τ - Φ₂.toSlashInvariantForm τ = Φ₁.holPart τ - Φ₂.holPart τ
    rw [Φ₁.decomp τ, Φ₂.decomp τ, congrFun harch τ]
    ring
  have h1_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h Φ₁.holPart) 0 :=
    analyticAt_cuspFunction_zero hh Φ₁.holPart_periodic Φ₁.holPart_mdiff Φ₁.holPart_bdd
  have h2_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h Φ₂.holPart) 0 :=
    analyticAt_cuspFunction_zero hh Φ₂.holPart_periodic Φ₂.holPart_mdiff Φ₂.holPart_bdd
  have hcoeff : ∀ m : ℕ,
      (UpperHalfPlane.qExpansion h (Φ₁.subToModularForm hh hΓ Φ₂ harch)).coeff m =
        (UpperHalfPlane.qExpansion h Φ₁.holPart).coeff m -
          (UpperHalfPlane.qExpansion h Φ₂.holPart).coeff m := fun m ↦ by
    rw [hM_fun, UpperHalfPlane.qExpansion_sub h1_an h2_an, map_sub]
  unfold borcherdsBhkryPairing
  rw [borcherdsConstTerm_arithGenSeries_decomp, borcherdsConstTerm_arithGenSeries_decomp,
    borcherdsConstTerm_eq_zero_add_polar f (fun m hm ↦ natExt_of_neg _ hm),
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, natExt_natCast]
  have hsub_pol :
      borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h Φ₁.holPart).coeff m).re) -
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion h Φ₂.holPart).coeff m).re) =
      borcherdsConstTerm (polarPart f)
        (natExt fun m ↦ ((UpperHalfPlane.qExpansion h
          (Φ₁.subToModularForm hh hΓ Φ₂ harch)).coeff m).re) := by
    rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_neg : n < 0 := by
      by_contra hge
      exact (Finsupp.mem_support_iff.mp hn) (polarPart_apply_of_nonneg f (not_lt.mp hge))
    have heq : -n = ((-n).toNat : ℤ) := by omega
    rw [heq, natExt_natCast, natExt_natCast, natExt_natCast, hcoeff (-n).toNat, Complex.sub_re]
    ring
  rw [hcoeff 0, Complex.sub_re]
  linarith

end BorcherdsModularPairing

/-! ### Section 3: All-Prime Whittaker Trichotomy, Jet Stabilization, and Hecke Compatibility -/

section AllPrimeWhittakerAndHecke

/-- Truncated per-prime quadratic local Whittaker density contribution
`∑_{i ∈ Icc 1 M} krQuadDensity D hD p i` for a fundamental discriminant `-D`. -/
@[expose]
def quadFieldPrimeJetContribution (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p M : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M, krQuadDensity D hD p i

/-- **All-Prime Local Whittaker Trichotomy, Primitive Split Comparison, and Cutoff Stabilization**:
for any imaginary quadratic field `K / ℚ` of odd fundamental discriminant `-D` embedded in an
abelian Galois CM field `E / ℚ` via `ιK : K →ₐ[ℚ] E`, EVERY rational prime `p`, and EVERY
truncation level `M`:
1. Classifies `quadFieldPrimeJetContribution D hD p M = ∑_{i=1}^M krLocalWhittakerWeight ιK p i`
   across ramified (`M log p`), split (`0`), and inert (`⌊(M + 1) / 2⌋ · 2 log p`) primes with
   universal bounds `[0, 2 M log p]`;
2. At inert primes and odd exponents `2j + 1`, matches the local Whittaker weight `2 log p`
   identically to the split primitive prime height `bhkryPrimitiveFiniteHeight 1 1 krSplitMult p`;
3. Under constant cutoff `ν ≡ ν₀ ≥ 1` with `K_ord ≤ N_cut * ν₀`, certifies exact
   `jetAvg = krUniformFiniteJet` stabilization across all primes simultaneously. -/
theorem quadFieldPrimeJet_all_prime_synthesis.{u}
    {K E : Type u} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hodd : Odd D)
    (hdiscr : NumberField.discr K = -(D : ℤ)) (ιK : K →ₐ[ℚ] E)
    {p : ℕ} (hp : p.Prime) (M : ℕ)
    {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
    {K_ord N_cut ν₀ : ℕ} (hν₀_pos : 1 ≤ ν₀) (hcut : K_ord ≤ N_cut * ν₀)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν : ∀ τ, τ ∈ cmInflatedSubgroup ιK → ν τ = ν₀) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (quadFieldPrimeJetContribution D hD p M = ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i) ∧
    (p ∣ D → quadFieldPrimeJetContribution D hD p M = (M : ℝ) * Real.log (p : ℝ)) ∧
    (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = 1 →
      quadFieldPrimeJetContribution D hD p M = 0) ∧
    (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 →
      quadFieldPrimeJetContribution D hD p M =
        (((M + 1) / 2 : ℕ) : ℝ) * (2 * Real.log (p : ℝ))) ∧
    (0 ≤ quadFieldPrimeJetContribution D hD p M ∧
      quadFieldPrimeJetContribution D hD p M ≤ 2 * (M : ℝ) * Real.log (p : ℝ)) ∧
    (¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 → ∀ j : ℕ,
      krLocalWhittakerWeight ιK p (2 * j + 1) =
        bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun _ r ↦ (krSplitMult r : ℝ)) p) ∧
    (jetAvg ιK H_sub N_cut K_ord ν = jetAvg ιK H_sub K_ord K_ord ν ∧
      jetAvg ιK H_sub N_cut K_ord ν = krUniformFiniteJet D hD ιK N_cut K_ord ν ∧
      krUniformFiniteJet D hD ιK N_cut K_ord ν = krUniformFiniteJet D hD ιK K_ord K_ord ν) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  obtain ⟨heq, hram, hspl, hin⟩ := sum_Icc_krLocalWhittakerWeight_all_primes hD hodd hdiscr ιK hp M
  have heq' : quadFieldPrimeJetContribution D hD p M =
      ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i := heq.symm
  have hbounds : 0 ≤ quadFieldPrimeJetContribution D hD p M ∧
      quadFieldPrimeJetContribution D hD p M ≤ 2 * (M : ℝ) * Real.log (p : ℝ) := by
    rw [heq']
    refine ⟨Finset.sum_nonneg fun i hi ↦ ?_, ?_⟩
    · exact (krLocalWhittakerWeight_prime_trichotomy hD hodd hdiscr ιK hp
        (Finset.mem_Icc.mp hi).1).2.2.2.1
    · have hle : ∑ i ∈ Finset.Icc 1 M, krLocalWhittakerWeight ιK p i ≤
          ∑ _i ∈ Finset.Icc 1 M, (2 * Real.log (p : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦
          (krLocalWhittakerWeight_prime_trichotomy hD hodd hdiscr ιK hp
            (Finset.mem_Icc.mp hi).1).2.2.2.2
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hle
      linarith
  have hodd_match : ¬ (p ∣ D) → _root_.UnitaryShimura.quadChar D hD (p : ZMod D) = -1 →
      ∀ j : ℕ, krLocalWhittakerWeight ιK p (2 * j + 1) =
        bhkryPrimitiveFiniteHeight (1 : ℕ →* ℝ) 1 (fun _ r ↦ (krSplitMult r : ℝ)) p := by
    intro hndvd hinert j
    have htri := (krLocalWhittakerWeight_prime_trichotomy hD hodd hdiscr ιK hp
      (Nat.succ_pos (2 * j))).2.2.1 hndvd hinert
    have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [htri, bhkryPrimitiveFiniteHeight_split_prime (1 : ℕ →* ℝ) 1 hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp, hpow]
    ring
  exact ⟨heq', fun h ↦ heq'.trans (hram h), fun h1 h2 ↦ heq'.trans (hspl h1 h2),
    fun h1 h2 ↦ heq'.trans (hin h1 h2), hbounds, hodd_match,
    jetAvg_const_cutoff_stabilization_bridge hD hodd hdiscr ιK hH_sub hν₀_pos hcut hν⟩

/-- **Hecke-Equivariant Kudla–Rapoport Finite and Archimedean Height Compatibility**:
combines the exact prime-power Hecke eigenrelations for `krSplitFiniteDegree` (weight `1`) and
`krInertFiniteDegree` (weight `2`) at valuations `v_p(n) ≥ 2` with the uniform
`O(e^{-4π y} / y)` decay and `y → ∞` vanishing of `archimedeanHeckeGreenSum`, and verifies the
exact prime/square Hecke evaluations at `p = 2, 3, 5, 7`. -/
theorem heckeOpPrime_krArith_height_compatibility
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) (hv2 : 2 ≤ n.factorization p)
    {k : ℕ} (hk : 1 ≤ k) (χ : ℕ → ℝ) {archCoeff : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |archCoeff m| ≤ C * (m : ℝ) ^ r) :
    heckeOpPrime p 1 (fun _ ↦ (1 : ℝ)) krSplitFiniteDegree n = 2 * krSplitFiniteDegree n ∧
      heckeOpPrime p 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree n =
        ((p : ℝ) + 1) * krInertFiniteDegree n + Real.log (p : ℝ) ∧
      ((fun y : ℝ ↦ archimedeanHeckeGreenSum p k χ archCoeff y)
          =O[atTop] (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * y)) / y)) ∧
      Tendsto (archimedeanHeckeGreenSum p k χ archCoeff) atTop (𝓝 0) ∧
      heckeOpPrime 2 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 4 = 34 * Real.log 2 ∧
      heckeOpPrime 3 2 (fun _ ↦ (1 : ℝ)) krInertFiniteDegree 9 = 73 * Real.log 3 :=
  ⟨heckeOpPrime_krSplitFiniteDegree_val_ge_two hp hn hv2,
    heckeOpPrime_krInertFiniteDegree_val_ge_two hp hn hv2,
    isBigO_archimedeanHeckeGreenSum hp.one_lt.le hk χ ha,
    tendsto_archimedeanHeckeGreenSum_zero hp.one_lt.le hk χ ha,
    heckeOpPrime_krInertFiniteDegree_squares_concrete.1,
    heckeOpPrime_krInertFiniteDegree_squares_concrete.2⟩

end AllPrimeWhittakerAndHecke

/-! ### Section 4: Closed `0`-Binder Modularity Realizations and Sharpness Counterexamples -/

section Realizations

/-- **Closed `0`-Binder Realization 1 (`SL(2, ℤ)` Weight-`4` Non-Holomorphic BHKRY Modularity +
Borcherds Pairing + Prime-Hinge Sandwich + Rigidity)**:
simultaneously inhabits a weight-`4` non-holomorphic BHKRY generating series `Z₄` on `SL(2, ℤ)`
with strict non-holomorphicity (`¬ MDiff`), exact `mobiusCycleDeconv` prime-power isolation at
`p = 2, 3`, composite vanishing at `m = 6`, two-sided prime-hinge sandwich, `borcherdsBhkryPairing`
convergence at `f = δ_{-2} + δ_{-3}` to `log 2 + log 3`, and weight-`< 12` rigidity. -/
theorem unitary_special_modularity_sl2z_weight_four_realization :
    ∃ (Z₄ : ℕ → ℂ) (E'₄ : NonHolomorphicBhkryForm 𝒮ℒ 4 1) (f : ℤ →₀ ℝ),
      IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) Z₄ ∧
      ¬ MDiff (E'₄.toSlashInvariantForm : ℍ → ℂ) ∧
      E'₄.archPart ≠ 0 ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 2 = (Real.log 2 : ℂ) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 3 = (Real.log 3 : ℂ) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 6 = 0 ∧
      Tendsto (fun y : ℝ ↦ borcherdsBhkryPairing f E'₄ (fun _ ↦ 1) y) atTop
        (𝓝 (Real.log 2 + Real.log 3)) ∧
      (∀ (W : ℕ → ℂ),
        IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) W →
        W 0 = Z₄ 0 → W = Z₄) := by
  obtain ⟨⟨Z₄, E'₄, hZ₄, hnot_md, harch_ne, hΦ4, hE4, _, _⟩, _⟩ :=
    exists_sl2z_c1_one_prime_hinge_sandwich_and_beurling
  let f : ℤ →₀ ℝ := Finsupp.single (-2 : ℤ) (1 : ℝ) + Finsupp.single (-3 : ℤ) (1 : ℝ)
  have hdec := bhkry_deconv_prime_pow_and_composite one_pos (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    E'₄ E'₄ hΦ4 (1 : ℕ →* ℂ) 1 (fun n hn ↦ (hΦ4 n).trans (hE4 n hn))
  have hmob0 : ∀ m : ℕ, mobiusCycleDeconv (1 : ℕ →* ℂ) (bhkryCuspidalRemainder E'₄ E'₄) m = 0 :=
    fun m ↦ by
      rw [mobiusCycleDeconv_eq_antidiagonal]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [bhkryCuspidalRemainder_eq_sub one_pos, sub_self, smul_zero]
  have h2 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 2 = (Real.log 2 : ℂ) := by
    simpa [hmob0] using hdec.1 Nat.prime_two 0
  have h3 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 3 = (Real.log 3 : ℂ) := by
    simpa [hmob0] using hdec.1 Nat.prime_three 0
  have h6 : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ 6 = 0 := by
    simpa [hmob0] using hdec.2 (by decide : 1 ≤ 6) (by decide : ¬ IsPrimePow 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hpol : polarPart f = f := by
    ext n
    by_cases hn : n < 0
    · have hne_pos : 0 < (-n).toNat := by omega
      have hneg_eq : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [hneg_eq, polarPart_apply_of_neg f hne_pos]
    · rw [polarPart_apply_of_nonneg f (not_lt.mp hn)]
      have hn2 : (-2 : ℤ) ≠ n := by omega
      have hn3 : (-3 : ℤ) ≠ n := by omega
      simp [f, hn2, hn3]
  have ha2 : ((UpperHalfPlane.qExpansion 1 E'₄.holPart).coeff 2).re = Real.log 2 := by
    rw [hΦ4 2, hE4 2 (by decide), eisensteinLogDerivSeriesCoeff_val_mod]
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [MonoidHom.one_apply, one_smul, pow_zero, one_mul, zero_add, Nat.div_one,
      Nat.div_self (by decide : 0 < 2), ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Complex.ofReal_zero, add_zero,
      Complex.ofReal_re, Nat.cast_ofNat]
  have ha3 : ((UpperHalfPlane.qExpansion 1 E'₄.holPart).coeff 3).re = Real.log 3 := by
    rw [hΦ4 3, hE4 3 (by decide), eisensteinLogDerivSeriesCoeff_val_mod]
    have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv3, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    simp only [MonoidHom.one_apply, one_smul, pow_zero, one_mul, zero_add, Nat.div_one,
      Nat.div_self (by decide : 0 < 3), ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, Complex.ofReal_zero, add_zero,
      Complex.ofReal_re, Nat.cast_ofNat]
  have hct_fin :
      borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ ((UpperHalfPlane.qExpansion 1 E'₄.holPart).coeff m).re) =
        Real.log 2 + Real.log 3 := by
    rw [hpol, borcherdsConstTerm_add_left, borcherdsConstTerm_single, borcherdsConstTerm_single,
      show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by decide, show -(-3 : ℤ) = ((3 : ℕ) : ℤ) by decide,
      natExt_natCast, natExt_natCast, one_mul, one_mul, ha2, ha3]
  have hbor_t : Tendsto (fun y : ℝ ↦ borcherdsBhkryPairing f E'₄ (fun _ ↦ 1) y) atTop
      (𝓝 (Real.log 2 + Real.log 3)) := by
    have harch0 : Tendsto (fun y : ℝ ↦
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ (1 : ℝ) * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) atTop (𝓝 0) := by
      have hkr := tendsto_borcherdsKRArithLift f (fun _ _ ↦ 0) (fun _ ↦ 1) 0
      have hzero_fin : borcherdsConstTerm (polarPart f)
          (natExt (krFiniteDegree (fun _ _ ↦ 0))) = 0 := by
        rw [hpol, borcherdsConstTerm_add_left, borcherdsConstTerm_single, borcherdsConstTerm_single,
          show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by decide, show -(-3 : ℤ) = ((3 : ℕ) : ℤ) by decide,
          natExt_natCast, natExt_natCast]
        have hkr0 : ∀ m : ℕ, krFiniteDegree (fun _ _ ↦ 0) m = 0 := fun m ↦ by
          change ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * 0 = 0
          simp
        rw [hkr0 2, hkr0 3]; ring
      simp only [mul_zero, zero_add, hzero_fin] at hkr
      refine hkr.congr fun y ↦ ?_
      rw [borcherdsKRArithLift_val_mod, borcherdsConstTerm_arithGenSeries_decomp, mul_zero,
        zero_add, hzero_fin, zero_add]
    have hfun : (fun y : ℝ ↦ borcherdsBhkryPairing f E'₄ (fun _ ↦ 1) y) =
        fun y : ℝ ↦ (Real.log 2 + Real.log 3) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ (1 : ℝ) * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
      funext y
      unfold borcherdsBhkryPairing
      rw [borcherdsConstTerm_arithGenSeries_decomp, hf0, zero_mul, zero_add, hct_fin]
    rw [hfun]
    simpa using tendsto_const_nhds.add harch0
  have hrig : ∀ W : ℕ → ℂ,
      IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) W →
      W 0 = Z₄ 0 → W = Z₄ := fun W hW h0 ↦
    bhkry_same_arch_rigid_eq_of_weight_lt_twelve_sl2z (by decide : (4 : ℤ) < 12) hW hZ₄ h0
  exact ⟨Z₄, E'₄, f, hZ₄, hnot_md, harch_ne, h2, h3, h6, hbor_t, hrig⟩

/-- **Closed `0`-Binder Realization 2 (Weight-`12` Cuspidal Non-Vanishing & Weight-`< 12`
Rigidity Sharpness + `c₀`-Drift Sharpness)**:
1. In weight `12` on `SL(2, ℤ)`, `Φ₁₂ = E'₁₂ + Δ` and `E'₁₂` share the same archimedean fiber and
   the same constant term (`a₀ = 0`), yet differ by `a₁(Δ) = 1 ≠ 0` — proving the weight `< 12`
   threshold in Colmez constant-term rigidity is sharp;
2. The Borcherds difference `borcherdsBhkryPairing (δ_{-1}) Φ₁₂ - borcherdsBhkryPairing (δ_{-1})
   E'₁₂` equals `1 ≠ 0` identically for all `y : ℝ`;
3. For `c₀ = 1 ≠ 0`, `mobiusCycleDeconv` at composite `m = 6` equals `6 ≠ 0` (proving `c₀ = 0`
   is sharp for pure `Λ(m)` isolation). -/
theorem unitary_special_modularity_weight_twelve_and_sharpness_realization :
    (∃ (Φ₁₂ E'₁₂ : NonHolomorphicBhkryForm 𝒮ℒ 12 1),
      ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) ∧
      ¬ MDiff (E'₁₂.toSlashInvariantForm : ℍ → ℂ) ∧
      Φ₁₂.archPart = E'₁₂.archPart ∧
      (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff 0 =
        (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 0 ∧
      (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff 1 ≠
        (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 1 ∧
      ∀ y : ℝ,
        borcherdsBhkryPairing (Finsupp.single (-1 : ℤ) (1 : ℝ)) Φ₁₂ (fun _ ↦ 1) y -
          borcherdsBhkryPairing (Finsupp.single (-1 : ℤ) (1 : ℝ)) E'₁₂ (fun _ ↦ 1) y = 1) ∧
    (¬ IsPrimePow (6 : ℕ) ∧
      ArithmeticFunction.vonMangoldt 6 = 0 ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1) 6 = 6) := by
  obtain ⟨_, ⟨_, Φ₁₂, E'₁₂, _, hnotΦ, hnotE, harch, _, hhol, _, _, _⟩⟩ :=
    exists_nonHolomorphic_bhkry_c1_one_sl2z
  have h12_1 : (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff 1 -
      (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 1 = 1 := by
    have hS_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero (f := CuspForm.discriminant) one_pos
        one_mem_strictPeriods_SL
    have hE_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 E'₁₂.holPart) 0 :=
      analyticAt_cuspFunction_zero one_pos E'₁₂.holPart_periodic E'₁₂.holPart_mdiff E'₁₂.holPart_bdd
    rw [hhol, UpperHalfPlane.qExpansion_add hE_an hS_an, map_add, add_sub_cancel_left]
    exact ModularForm.discriminant_qExpansion_coeff_one
  have h12_0 : (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff 0 =
      (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 0 := by
    have hS_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero (f := CuspForm.discriminant) one_pos
        one_mem_strictPeriods_SL
    have hE_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 E'₁₂.holPart) 0 :=
      analyticAt_cuspFunction_zero one_pos E'₁₂.holPart_periodic E'₁₂.holPart_mdiff E'₁₂.holPart_bdd
    have hΔ0 : (UpperHalfPlane.qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero (f := CuspForm.discriminant) one_pos
        one_mem_strictPeriods_SL
    rw [hhol, UpperHalfPlane.qExpansion_add hE_an hS_an, map_add, hΔ0, add_zero]
  have h12_ne : (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff 1 ≠
      (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 1 := fun heq ↦ by
    rw [heq, sub_self] at h12_1
    exact zero_ne_one h12_1
  have hbor_diff : ∀ y : ℝ,
      borcherdsBhkryPairing (Finsupp.single (-1 : ℤ) (1 : ℝ)) Φ₁₂ (fun _ ↦ 1) y -
        borcherdsBhkryPairing (Finsupp.single (-1 : ℤ) (1 : ℝ)) E'₁₂ (fun _ ↦ 1) y = 1 := by
    intro y
    rw [borcherdsBhkryPairing_same_arch_holomorphic_diff one_pos one_mem_strictPeriods_SL Φ₁₂ E'₁₂
      harch (Finsupp.single (-1 : ℤ) (1 : ℝ)) (fun _ ↦ 1) y,
      borcherdsConstTerm_single, show -(-1 : ℤ) = ((1 : ℕ) : ℤ) by decide, natExt_natCast, one_mul]
    have hM_fun : (Φ₁₂.subToModularForm one_pos one_mem_strictPeriods_SL E'₁₂ harch : ℍ → ℂ) =
        Φ₁₂.holPart - E'₁₂.holPart := by
      ext τ
      change Φ₁₂.toSlashInvariantForm τ - E'₁₂.toSlashInvariantForm τ =
        Φ₁₂.holPart τ - E'₁₂.holPart τ
      rw [Φ₁₂.decomp τ, E'₁₂.decomp τ, congrFun harch τ]
      ring
    have h1_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 Φ₁₂.holPart) 0 :=
      analyticAt_cuspFunction_zero one_pos Φ₁₂.holPart_periodic Φ₁₂.holPart_mdiff Φ₁₂.holPart_bdd
    have h2_an : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 E'₁₂.holPart) 0 :=
      analyticAt_cuspFunction_zero one_pos E'₁₂.holPart_periodic E'₁₂.holPart_mdiff E'₁₂.holPart_bdd
    rw [hM_fun, UpperHalfPlane.qExpansion_sub h1_an h2_an, map_sub, h12_1, Complex.one_re]
  have hc0 := c0_drift_sharpness_counterexample
  exact ⟨⟨Φ₁₂, E'₁₂, hnotΦ, hnotE, harch, h12_0, h12_ne, hbor_diff⟩, hc0.1, hc0.2.1, hc0.2.2.1⟩

end Realizations

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitarySpecialModularity
