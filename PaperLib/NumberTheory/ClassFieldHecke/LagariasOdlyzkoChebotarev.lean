module

public import PaperLib.NumberTheory.ClassFieldHecke.StarkExceptionalZero
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.ArchimedeanDigammaPositivity
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.ZeroFreeWidth
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.StarkResidueTower
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.ZetaExplicitFormula
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.DeuringClassReduction
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.LogIntegralAbel
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.MellinWindowBracketing
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.AbelianCharacterAverage
public import PaperLib.NumberTheory.ClassFieldHecke.StarkLagarias.EffectiveChebotarevBounds

import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples

/-!
# Lagarias–Odlyzko Smoothed Explicit Formula and Effective Chebotarev Prime Bounds

Synthesizes the two-scale Mellin-smoothed explicit formula for `-ζ_L'(s) / ζ_L(s)`, Deuring's
cyclic fixed-field reduction to `E = L^⟨g⟩`, abelian character orthogonality, Stark's exceptional
zero simplicity and quadratic-character dichotomy, and Abel–Mellin window bracketing to prove
unconditional effective Chebotarev prime bounds for arbitrary finite Galois extensions `L / K`
(Lagarias–Odlyzko 1977, Stark 1974).

## References

- J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*, in
  *Algebraic Number Fields* (Durham Symposium, 1975), Academic Press, London, 1977, pp. 409–464.
- H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152.
-/

open Complex Filter IntermediateField IsDedekindDomain MeasureTheory NumberField Set Topology
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators ComplexConjugate Cyclotomic Interval IsMulCommutative NumberField
open scoped nonZeroDivisors

namespace NumberField.StarkLagarias

@[expose] public section

noncomputable section

/-! ### 1. Unified Dedekind Zeta Explicit Formula, Stark Simplicity, and Siegel Positivity -/

section UnifiedZetaExplicit

/-- Conductor pinch `H_L ≤ ℒ_L(0) ≤ B(L) ≤ 2 * H_L` (`\label{thm:lo-cheb-zeta-explicit}`). -/
theorem lagariasOdlyzko_conductor_pinch (L : Type) [Field L] [NumberField L] :
    (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ) ≤
        logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ∧
      logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤ loAbelianConductorBound L ∧
      loAbelianConductorBound L ≤
        2 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) := by
  have hge := loZeta_logConductorHeight_zero_ge L
  have hle := loAbelian_logConductorHeight_le_conductorBound L
  have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  rw [loAbelian_conductorBound_def]
  exact ⟨by linarith, by rwa [← loAbelian_conductorBound_def], by linarith⟩

/-- Contour-shift and degree-1 splitting (`\label{thm:lo-cheb-zeta-explicit}`). -/
theorem lagariasOdlyzko_zeta_contour_and_splitting (L : Type) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    loZetaSmoothedSum L ω₁ 4 4 m₂ =
        loZetaDegOneSmoothedSum L ω₁ m₂ + loZetaNonDegOneSmoothedSum L ω₁ m₂ ∧
      (loZetaDegOneSmoothedSum L ω₁ m₂).im = 0 ∧ 0 ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re ∧
      ‖loZetaNonDegOneSmoothedSum L ω₁ m₂‖ ≤
        30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) ∧
      ‖loZetaSmoothedSum L ω₁ 4 4 m₂ - (1 - ∑' ρ : ℂ,
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)‖ ≤
        4402 * loAbelianConductorBound L * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) := by
  intro X
  obtain ⟨_, him, hre⟩ := loZeta_degOneSmoothedSum_eq_sum_log_absNorm L hω₁ m₂
  have hcont := loZeta_contourExplicitFormula_one L hω₁ (by norm_num : (0 : ℝ) < 4)
    (by decide : 4 ≤ 4) hm₂
  have hX_rew : -(((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4) = -X := by
    dsimp only [X]
    push_cast
    ring
  rw [hX_rew, ← loAbelian_conductorBound_def] at hcont
  exact ⟨loZeta_smoothedSum_eq_degOne_add_nonDegOne L hω₁ m₂, him, hre,
    loZeta_norm_nonDegOneSmoothedSum_le L hω₁ hm₂, hcont⟩

/-- Isolated exceptional-zero decay for `-ζ_L' / ζ_L` (`\label{thm:lo-cheb-zeta-explicit}`). -/
theorem lagariasOdlyzko_zeta_isolated_expDecay (L : Type) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ) (hω₁ : 2232 * loAbelianConductorBound L + (m₂ : ℝ) ≤ ω₁) (hm₂ : 1 ≤ m₂) :
    ‖loZetaDegOneSmoothedSum L ω₁ m₂ -
        (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β)‖ ≤
      15 * Real.exp (-(m₂ : ℝ) / (20000 * loAbelianConductorBound L)) := by
  set H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
  obtain ⟨hH_le, hle_B, _⟩ := lagariasOdlyzko_conductor_pinch L
  have hH_le_B : H ≤ loAbelianConductorBound L := hH_le.trans hle_B
  have hH_pos : 0 < H := by
    have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
    have hd : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
    linarith
  have hB_pos : 0 < loAbelianConductorBound L := lt_of_lt_of_le hH_pos hH_le_B
  have hbase := loZeta_isolatedExplicitFormula_expDecay L ω₁ m₂ (by linarith) hm₂
  refine hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hdiv : (m₂ : ℝ) / (20000 * loAbelianConductorBound L) ≤ (m₂ : ℝ) / (20000 * H) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m₂) (by positivity) (by linarith)
  rw [neg_div, neg_div]
  linarith

/-- Exceptional-zero uniqueness and zero-free gap (`\label{thm:lo-cheb-zeta-siegel}`). -/
theorem lagariasOdlyzko_zeta_exceptional_uniqueness (L : Type) [Field L] [NumberField L] :
    (loZetaExceptionalZeros L).card ≤ 1 ∧ (∀ β ∈ loZetaExceptionalZeros L,
        β.im = 0 ∧ 0 < β.re ∧ β.re < 1 ∧ heckeZeroMult (1 : PrimitiveRayClassCharacter L) β = 1) ∧
      ∀ ρ : ℂ, heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ ≠ 0 →
        ρ ∉ loZetaExceptionalZeros L → ‖(1 : ℂ) - ρ‖ ≤ 2 →
          1 / (80000 * loAbelianConductorBound L) ≤ 1 - ρ.re := by
  refine ⟨loZeta_exceptionalZeros_card_le_one L, fun _ hβ ↦ loZeta_exceptionalZeros_properties L hβ,
    fun ρ hm hnot hd ↦ ?_⟩
  obtain ⟨hH_le, hle_B, _⟩ := lagariasOdlyzko_conductor_pinch L
  have hH_le_B := hH_le.trans hle_B
  have hH_pos : 0 < (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ) := by
    have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
    have hd0 : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
    linarith
  have hgap := (loZeta_zeroFree_gap_of_notMem_exceptionalZeros L hm hnot hd).2
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hgap

/-- Stark simplicity and `starkWidthThresh` uniqueness (`\label{thm:lo-cheb-zeta-siegel}`). -/
theorem lagariasOdlyzko_stark_quarter_uniqueness (L : Type) [Field L] [NumberField L]
    (hdeg : 1 < Module.finrank ℚ L) :
    (∀ β : ℝ, 1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) ≤ β → β < 1 →
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) ≠ 0 →
        heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) = 1) ∧ (∀ β₁ β₂ : ℝ,
      1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ β₁ → β₁ < 1 →
      1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ β₂ → β₂ < 1 →
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) ≠ 0 →
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) ≠ 0 → β₁ = β₂) := by
  have hhad := starkWidth_hadamardBound_heckeZeroMult_one L hdeg
  exact ⟨fun β hge hlt hnz ↦ starkWidth_heckeZeroMult_simple_quarter L hdeg ⟨hge, hlt⟩ hnz,
    fun β₁ β₂ hge₁ hlt₁ hge₂ hlt₂ hnz₁ hnz₂ ↦
      starkWidth_real_zero_unique hhad starkWidth_thresh_pos.le le_rfl
        ⟨hge₁, hlt₁⟩ hnz₁ ⟨hge₂, hlt₂⟩ hnz₂⟩

/-- Siegel positivity and split prime in `[e^X, e^{2X}]` (`\label{thm:lo-cheb-zeta-siegel}`). -/
theorem lagariasOdlyzko_zeta_siegel_positivity_and_prime (L : Type) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ) (hm₂ : 120000 * loAbelianConductorBound L ≤ (m₂ : ℝ))
    (hω₁ : max (2232 * loAbelianConductorBound L + (m₂ : ℝ))
        (Real.exp (120000050 * loAbelianConductorBound L)) ≤ ω₁) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    (1 / 4 : ℝ) ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re ∧
      ∃ 𝔓 : HeightOneSpectrum (𝓞 L), (Ideal.absNorm 𝔓.asIdeal).Prime ∧
        Real.exp X ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧
        (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ Real.exp (2 * X) := by
  intro X
  set H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
  obtain ⟨hH_le, hle_B, _⟩ := lagariasOdlyzko_conductor_pinch L
  have hH_le_B : H ≤ loAbelianConductorBound L := hH_le.trans hle_B
  have hm₂_H : 120000 * H ≤ (m₂ : ℝ) := by linarith
  have hω₁_H : max (2232 * H + (m₂ : ℝ)) (Real.exp (120000050 * H)) ≤ ω₁ :=
    (max_le_max (by linarith) (Real.exp_le_exp.mpr (by linarith))).trans hω₁
  exact ⟨loZeta_siegelSmoothedPositivity L ω₁ m₂ hm₂_H hω₁_H,
    loZeta_exists_degOne_prime_in_window L ω₁ m₂ hm₂_H hω₁_H⟩

end UnifiedZetaExplicit

/-! ### 2. Non-Abelian Conjugacy-Class Prime Counting Functions and Degree-One Reduction -/

section ClassCountingFunctions

/-- Conjugacy-class density `|C| / |Gal(L / K)|` (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoClassDensity (K L : Type) [Field K] [Field L] [Algebra K L]
    (C : ConjClasses (L ≃ₐ[K] L)) : ℝ :=
  (C.carrier.ncard : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)

/-- Unramified primes of `𝓞 K` (`N 𝔭 ≤ x`) in class `C` (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoClassFinset (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (loDeuringPrimesUpTo K x).filter fun 𝔭 ↦
    @decide (𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C) (Classical.propDecidable _)

/-- Higher-degree primes of `𝓞 K` in class `C` (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoHigherDegClassFinset (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (loDeuringHigherDegFinset K x).filter fun 𝔭 ↦
    @decide (𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C) (Classical.propDecidable _)

/-- Class prime-counting function `π_C(x, L / K)` (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoClassPi (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : ℝ := ((lagariasOdlyzkoClassFinset K L C x).card : ℝ)

/-- Conjugacy-class Chebyshev function `θ_C(x, L / K)` (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoClassTheta (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : ℝ :=
  ∑ 𝔭 ∈ lagariasOdlyzkoClassFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal)

/-- Conjugacy-class smoothed degree-1 prime sum (`\label{def:lo-cheb-class-functions}`). -/
def lagariasOdlyzkoClassSmoothedSum (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (ω₁ : ℝ) (m₂ : ℕ) : ℝ :=
  ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ)))),
    Real.log (Ideal.absNorm 𝔭.asIdeal) * pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔭.asIdeal))

/-- Membership in `lagariasOdlyzkoClassFinset` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_mem_classFinset {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {C : ConjClasses (L ≃ₐ[K] L)} {x : ℝ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ lagariasOdlyzkoClassFinset K L C x ↔
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C := by
  unfold lagariasOdlyzkoClassFinset
  simp [loDeuring_mem_primesUpTo, decide_eq_true_eq]

/-- Membership in `lagariasOdlyzkoHigherDegClassFinset` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_mem_higherDegClassFinset {K L : Type}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {C : ConjClasses (L ≃ₐ[K] L)} {x : ℝ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ lagariasOdlyzkoHigherDegClassFinset K L C x ↔
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧ ¬ Nat.Prime (Ideal.absNorm 𝔭.asIdeal) ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C := by
  unfold lagariasOdlyzkoHigherDegClassFinset
  simp only [Finset.mem_filter, loDeuring_mem_higherDegFinset, decide_eq_true_eq, and_assoc]

private theorem lagariasOdlyzko_two_le_absNorm {F : Type} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm 𝔭.asIdeal := by
  have hpN : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
    simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔭) (n := 1)
      (Ideal.inertiaDeg_pos _ _)
  exact (TauCeti.prime_rationalPrimeBelow 𝔭).two_le.trans hpN

/-- Over `ℚ / ℚ`, every conjugacy class has density `1` (`\label{lem:lo-cheb-class-basic}`). -/
@[simp]
theorem lagariasOdlyzko_classDensity_rat (C : ConjClasses (ℚ ≃ₐ[ℚ] ℚ)) :
    lagariasOdlyzkoClassDensity ℚ ℚ C = 1 := by
  rw [lagariasOdlyzkoClassDensity, IsGalois.card_aut_eq_finrank ℚ ℚ, Module.finrank_self]
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have huniq : ∀ x : ℚ ≃ₐ[ℚ] ℚ, x = g := fun x ↦ AlgEquiv.ext fun q ↦ by simp
  have hcar : (ConjClasses.mk g).carrier = ({g} : Set (ℚ ≃ₐ[ℚ] ℚ)) := by
    ext x
    exact ⟨fun _ ↦ Set.mem_singleton_iff.mpr (huniq x),
      fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ConjClasses.mem_carrier_mk⟩
  rw [hcar, Set.ncard_singleton]
  norm_num

/-- Vanishing of class prime counts for `x < 2` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_classFinset_of_lt_two (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ} (hx : x < 2) :
    lagariasOdlyzkoClassFinset K L C x = ∅ ∧ lagariasOdlyzkoClassPi K L C x = 0 ∧
      lagariasOdlyzkoClassTheta K L C x = 0 := by
  have hemp : lagariasOdlyzkoClassFinset K L C x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ ?_
    have hle := (lagariasOdlyzko_mem_classFinset.mp h𝔭).1
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
      exact_mod_cast lagariasOdlyzko_two_le_absNorm 𝔭
    linarith
  exact ⟨hemp, by simp [lagariasOdlyzkoClassPi, hemp], by simp [lagariasOdlyzkoClassTheta, hemp]⟩

/-- Empty class finset at `x = 0` (`\label{def:lo-cheb-class-functions}`). -/
@[simp]
theorem lagariasOdlyzko_classFinset_zero (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) : lagariasOdlyzkoClassFinset K L C 0 = ∅ :=
  (lagariasOdlyzko_classFinset_of_lt_two K L C (by norm_num)).1

/-- Zero prime count at `x = 0` (`\label{def:lo-cheb-class-functions}`). -/
@[simp]
theorem lagariasOdlyzko_classPi_zero (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) : lagariasOdlyzkoClassPi K L C 0 = 0 :=
  (lagariasOdlyzko_classFinset_of_lt_two K L C (by norm_num)).2.1

/-- Zero Chebyshev sum at `x = 0` (`\label{def:lo-cheb-class-functions}`). -/
@[simp]
theorem lagariasOdlyzko_classTheta_zero (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) : lagariasOdlyzkoClassTheta K L C 0 = 0 :=
  (lagariasOdlyzko_classFinset_of_lt_two K L C (by norm_num)).2.2

/-- Enclosure `0 < 1 / [L : K] ≤ δ_C ≤ 1` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_classDensity_bounds (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    0 < lagariasOdlyzkoClassDensity K L C ∧
      1 / (Module.finrank K L : ℝ) ≤ lagariasOdlyzkoClassDensity K L C ∧
      lagariasOdlyzkoClassDensity K L C ≤ 1 := by
  rw [lagariasOdlyzkoClassDensity, IsGalois.card_aut_eq_finrank K L]
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  have h1_le : 1 ≤ (ConjClasses.mk g).carrier.ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨g, ConjClasses.mem_carrier_mk⟩)
  have hle_G : (ConjClasses.mk g).carrier.ncard ≤ Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank K L, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hd_pos : (0 : ℝ) < (Module.finrank K L : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := K) (M := L))
  have hge_inv : 1 / (Module.finrank K L : ℝ) ≤
      ((ConjClasses.mk g).carrier.ncard : ℝ) / (Module.finrank K L : ℝ) :=
    div_le_div_of_nonneg_right (Nat.one_le_cast.mpr h1_le) hd_pos.le
  exact ⟨lt_of_lt_of_le (one_div_pos.mpr hd_pos) hge_inv, hge_inv,
    (div_le_one hd_pos).mpr (Nat.cast_le.mpr hle_G)⟩

/-- Monotonicity and `θ_C(x) ≤ π_C(x) * log x` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_classPi_theta_mono_and_bound (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    (∀ x : ℝ, 0 ≤ lagariasOdlyzkoClassPi K L C x) ∧ Monotone (lagariasOdlyzkoClassPi K L C) ∧
      (∀ x : ℝ, 0 ≤ lagariasOdlyzkoClassTheta K L C x) ∧
      Monotone (lagariasOdlyzkoClassTheta K L C) ∧
      ∀ x : ℝ, lagariasOdlyzkoClassTheta K L C x ≤ lagariasOdlyzkoClassPi K L C x * Real.log x := by
  have hsub : ∀ {x y : ℝ}, x ≤ y →
      lagariasOdlyzkoClassFinset K L C x ⊆ lagariasOdlyzkoClassFinset K L C y := fun hxy _ h𝔭 ↦
    lagariasOdlyzko_mem_classFinset.mpr
      ⟨(lagariasOdlyzko_mem_classFinset.mp h𝔭).1.trans hxy,
        (lagariasOdlyzko_mem_classFinset.mp h𝔭).2⟩
  have hnn : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 0 ≤ Real.log (Ideal.absNorm 𝔭.asIdeal) := fun 𝔭 ↦
    Real.log_nonneg (Nat.one_le_cast.mpr (le_trans (by decide) (lagariasOdlyzko_two_le_absNorm 𝔭)))
  refine ⟨fun _ ↦ Nat.cast_nonneg _, fun _ _ hxy ↦ Nat.cast_le.mpr (Finset.card_le_card (hsub hxy)),
    fun _ ↦ Finset.sum_nonneg fun 𝔭 _ ↦ hnn 𝔭,
    fun _ _ hxy ↦ Finset.sum_le_sum_of_subset_of_nonneg (hsub hxy) (fun 𝔭 _ _ ↦ hnn 𝔭), fun x ↦ ?_⟩
  rw [lagariasOdlyzkoClassTheta, lagariasOdlyzkoClassPi]
  calc ∑ 𝔭 ∈ lagariasOdlyzkoClassFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal)
      ≤ ∑ _𝔭 ∈ lagariasOdlyzkoClassFinset K L C x, Real.log x :=
        Finset.sum_le_sum fun 𝔭 h𝔭 ↦ Real.log_le_log
          (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (lagariasOdlyzko_two_le_absNorm 𝔭)))
          (lagariasOdlyzko_mem_classFinset.mp h𝔭).1
    _ = ((lagariasOdlyzkoClassFinset K L C x).card : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Nonnegativity of `lagariasOdlyzkoClassSmoothedSum` (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_classSmoothedSum_nonneg (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    0 ≤ lagariasOdlyzkoClassSmoothedSum K L C ω₁ m₂ := Finset.sum_nonneg fun _ h𝔭 ↦ mul_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (loDeuring_mem_degOneFrobFinset.mp h𝔭).2.1.pos))
    (pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ _)

/-- Conjugation invariance of smoothed class sum (`\label{lem:lo-cheb-class-basic}`). -/
theorem lagariasOdlyzko_classSmoothedSum_congr_conj (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {g₁ g₂ : L ≃ₐ[K] L} (hconj : IsConj g₁ g₂) (ω₁ : ℝ) (m₂ : ℕ) :
    lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g₁) ω₁ m₂ =
      lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g₂) ω₁ m₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hconj]

/-- Disjoint degree-1 vs. higher-degree partition (`\label{prop:lo-cheb-higher-deg-decomp}`). -/
theorem lagariasOdlyzko_classFinset_eq_degOne_union_higherDeg (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    (∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∈ loDeuringDegOneFrobFinset K L C x →
        𝔭 ∉ lagariasOdlyzkoHigherDegClassFinset K L C x) ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭 ∈ lagariasOdlyzkoClassFinset K L C x ↔
        𝔭 ∈ loDeuringDegOneFrobFinset K L C x ∨
          𝔭 ∈ lagariasOdlyzkoHigherDegClassFinset K L C x := by
  refine ⟨fun 𝔭 h1 h2 ↦ (lagariasOdlyzko_mem_higherDegClassFinset.mp h2).2.1
    (loDeuring_mem_degOneFrobFinset.mp h1).2.1, fun 𝔭 ↦ ?_⟩
  simp only [lagariasOdlyzko_mem_classFinset, loDeuring_mem_degOneFrobFinset,
    lagariasOdlyzko_mem_higherDegClassFinset]
  by_cases hp : Nat.Prime (Ideal.absNorm 𝔭.asIdeal)
  · simp [hp]
  · simp [hp]

/-- Higher-degree prime-count bound `[K : ℚ] * √x` (`\label{prop:lo-cheb-higher-deg-decomp}`). -/
theorem lagariasOdlyzko_classPi_sub_degOne_le (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    0 ≤ lagariasOdlyzkoClassPi K L C x - ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ∧
      lagariasOdlyzkoClassPi K L C x - ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  classical
  obtain ⟨hdisj_el, hiff⟩ := lagariasOdlyzko_classFinset_eq_degOne_union_higherDeg K L C x
  have hunion : lagariasOdlyzkoClassFinset K L C x =
      loDeuringDegOneFrobFinset K L C x ∪ lagariasOdlyzkoHigherDegClassFinset K L C x := by
    ext 𝔭
    simpa only [Finset.mem_union] using hiff 𝔭
  have hdiff : lagariasOdlyzkoClassPi K L C x - ((loDeuringDegOneFrobFinset K L C x).card : ℝ) =
      ((lagariasOdlyzkoHigherDegClassFinset K L C x).card : ℝ) := by
    rw [lagariasOdlyzkoClassPi, hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdisj_el), Nat.cast_add]
    ring
  rw [hdiff]
  exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
    (loDeuring_card_higherDegFinset_le K x)⟩

/-- Higher-degree log-sum bound (`\label{prop:lo-cheb-higher-deg-decomp}`). -/
theorem lagariasOdlyzko_classTheta_sub_degOne_le (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ} (hx : 1 ≤ x) :
    let θ₁ : ℝ := ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal)
    0 ≤ lagariasOdlyzkoClassTheta K L C x - θ₁ ∧ lagariasOdlyzkoClassTheta K L C x - θ₁ ≤
        (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
  classical
  intro θ₁
  obtain ⟨hdisj_el, hiff⟩ := lagariasOdlyzko_classFinset_eq_degOne_union_higherDeg K L C x
  have hunion : lagariasOdlyzkoClassFinset K L C x =
      loDeuringDegOneFrobFinset K L C x ∪ lagariasOdlyzkoHigherDegClassFinset K L C x := by
    ext 𝔭
    simpa only [Finset.mem_union] using hiff 𝔭
  have hdiff : lagariasOdlyzkoClassTheta K L C x - θ₁ =
      ∑ 𝔭 ∈ lagariasOdlyzkoHigherDegClassFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal) := by
    rw [lagariasOdlyzkoClassTheta, hunion, Finset.sum_union (Finset.disjoint_left.mpr hdisj_el)]
    dsimp only [θ₁]
    ring
  rw [hdiff]
  have hnn : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 0 ≤ Real.log (Ideal.absNorm 𝔭.asIdeal) := fun 𝔭 ↦
    Real.log_nonneg (Nat.one_le_cast.mpr (le_trans (by decide) (lagariasOdlyzko_two_le_absNorm 𝔭)))
  exact ⟨Finset.sum_nonneg fun 𝔭 _ ↦ hnn 𝔭,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun 𝔭 _ _ ↦ hnn 𝔭).trans
      (loDeuring_sum_log_higherDegFinset_le K hx)⟩

end ClassCountingFunctions

/-! ### 3. Non-Abelian Deuring–Lagarias–Odlyzko Smoothed Explicit Formula -/

section NonAbelianSmoothedFormula

attribute [local instance] loDeuring_isAbelianGalois_fixedField

/-- Degree-1 finset equality on `L^⟨g⟩` (`\label{lem:lo-cheb-deuring-smoothed-transfer}`). -/
theorem lagariasOdlyzko_fixedField_degOneFinset_eq (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (g : L ≃ₐ[K] L) {x : ℝ} (hx : 0 ≤ x) :
    loDeuringDegOneFrobFinset ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
        (ConjClasses.mk g.toFixedFieldAlgEquiv) x =
      loAbelianFrobeniusPrimeFinset ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
        g.toFixedFieldAlgEquiv (Nat.floor x) := by
  ext 𝔓
  simp only [loDeuring_mem_degOneFrobFinset, loAbelian_mem_frobeniusPrimeFinset]
  exact ⟨fun ⟨hle, hp, hf⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hle, hp, hf⟩,
    fun ⟨hle, hp, hf⟩ ↦ ⟨(Nat.le_floor_iff hx).mp hle, hp, hf⟩⟩

/-- Zero-defect Deuring transfer (`B(L) ≤ ω₁`, `\label{lem:lo-cheb-deuring-smoothed-transfer}`). -/
theorem lagariasOdlyzko_deuring_smoothed_transfer_eq (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) {ω₁ : ℝ} (hω₁ : loAbelianConductorBound L ≤ ω₁)
    (m₂ : ℕ) :
    loAbelianFrobeniusSmoothedSum ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
        g.toFixedFieldAlgEquiv ω₁ m₂ = (loDeuringFiberMult g : ℝ) *
        lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g) ω₁ m₂ := by
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hω₁_pos : 0 < ω₁ := by linarith
  have hlogD_lt : Real.log ((NumberField.discr L).natAbs : ℝ) < 4 * ω₁ + 4 * (m₂ : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
      Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
    have hD_le_B : Real.log ((NumberField.discr L).natAbs : ℝ) + 2 ≤ loAbelianConductorBound L := by
      rw [loAbelian_conductorBound_def]
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) m₂]
  let w : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))
  have hsupp : ∀ n : ℕ, n ≤ (NumberField.discr L).natAbs → w n = 0 := by
    intro n hn
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [w]
    · have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hn_pos) (Nat.cast_le.mpr hn)
      have hnot : Real.log (n : ℝ) ∉ Set.Icc (((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4)
          (2 * ((4 : ℕ) : ℝ) * ω₁ + 2 * (m₂ : ℝ) * 4) := fun hm ↦ by
        have hleft := hm.1
        push_cast at hleft
        linarith
      dsimp only [w]
      rw [pairWeight_eq_zero_of_notMem hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot, mul_zero]
  rw [loAbelian_frobeniusSmoothedSum_def,
    ← lagariasOdlyzko_fixedField_degOneFinset_eq K L g (Real.exp_pos _).le,
    lagariasOdlyzkoClassSmoothedSum]
  exact loDeuring_weighted_transfer_eq_of_support_gt_discr g
    (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ)))) w hsupp

/-- Deuring density factorization (`\label{lem:lo-cheb-deuring-smoothed-transfer}`). -/
theorem lagariasOdlyzko_classDensity_eq_inv_fiberMult_mul (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) :
    lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) = (loDeuringFiberMult g : ℝ)⁻¹ *
        (1 / (Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L : ℝ)) := by
  classical
  rw [lagariasOdlyzkoClassDensity, Nat.card_eq_fintype_card]
  have hncard : ((ConjClasses.mk g).carrier.ncard : ℝ) =
      ((ConjClasses.mk g).carrier.toFinset.card : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [hncard, loDeuring_conjClass_density_div_fiberMult g,
    ← loDeuring_finrank_fixedField_eq g, div_eq_inv_mul]

/-- **Non-Abelian Signed Smoothed Chebotarev** (`\label{thm:lo-cheb-nonabelian-smoothed}`). -/
theorem lagariasOdlyzko_nonabelian_signed_smoothed_chebotarev (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) {ω₁ : ℝ}
    (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    ‖(lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g) ω₁ m₂ : ℂ) -
        ((lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) : ℂ) - (loDeuringFiberMult g : ℂ)⁻¹ *
          loAbelianExceptionalTerm (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂)‖ ≤
      (loDeuringFiberMult g : ℝ)⁻¹ * loAbelianExplicitRemainder L ω₁ m₂ ∧
    (loDeuringFiberMult g : ℝ)⁻¹ * loAbelianExplicitRemainder L ω₁ m₂ ≤
      loAbelianExplicitRemainder L ω₁ m₂ := by
  intro E
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hω₁_le : loAbelianConductorBound L ≤ ω₁ := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (loDeuringFiberMult g : ℝ) :=
    Nat.one_le_cast.mpr (loDeuring_fiberMult_pos g)
  have hm_inv_le1 : (loDeuringFiberMult g : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
  have hm_neR : (loDeuringFiberMult g : ℝ) ≠ 0 := by linarith
  have hrem_pos := loAbelian_explicitRemainder_pos L (ω₁ := ω₁) (by linarith) m₂
  have htrans := lagariasOdlyzko_deuring_smoothed_transfer_eq K L g hω₁_le m₂
  have hdens := lagariasOdlyzko_classDensity_eq_inv_fiberMult_mul K L g
  have hab := loAbelian_signed_smoothed_chebotarev (↥E) L g.toFixedFieldAlgEquiv hω₁ hm₂
  have hsm_eq : lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g) ω₁ m₂ =
      (loDeuringFiberMult g : ℝ)⁻¹ *
        loAbelianFrobeniusSmoothedSum (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂ := by
    rw [htrans, inv_mul_cancel_left₀ hm_neR]
  have hfactor : (lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g) ω₁ m₂ : ℂ) -
        ((lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) : ℂ) - (loDeuringFiberMult g : ℂ)⁻¹ *
          loAbelianExceptionalTerm (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂) =
      (loDeuringFiberMult g : ℂ)⁻¹ *
        ((loAbelianFrobeniusSmoothedSum (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂ : ℂ) -
          (1 / (Module.finrank (↥E) L : ℂ) -
            loAbelianExceptionalTerm (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂)) := by
    rw [hsm_eq, hdens]
    push_cast
    ring
  refine ⟨?_, (mul_le_mul_of_nonneg_right hm_inv_le1 hrem_pos.le).trans_eq (one_mul _)⟩
  rw [hfactor, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hab (by positivity)

/-- Uniform smoothed bound without exceptional zero (`\label{thm:lo-cheb-nonabelian-smoothed}`). -/
theorem lagariasOdlyzko_nonabelian_smoothed_no_exceptional (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (hemp : loZetaExceptionalZeros L = ∅) {ω₁ : ℝ}
    (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    (C : ConjClasses (L ≃ₐ[K] L)) :
    ‖(lagariasOdlyzkoClassSmoothedSum K L C ω₁ m₂ : ℂ) -
        (lagariasOdlyzkoClassDensity K L C : ℂ)‖ ≤ loAbelianExplicitRemainder L ω₁ m₂ := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have hexc0 : loAbelianExceptionalTerm (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂ = 0 := by
    refine loAbelian_exceptionalTerm_eq_zero_of_no_zero (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂
      fun β₀ hle ↦ ?_
    by_contra hnz
    have hmem : (β₀ : ℂ) ∈ loZetaExceptionalZeros L :=
      loZeta_mem_exceptionalZeros_iff.mpr ⟨hnz, by simpa using hle, Complex.ofReal_im β₀⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨h1, h2⟩ := lagariasOdlyzko_nonabelian_signed_smoothed_chebotarev K L g hω₁ hm₂
  rw [hexc0, mul_zero, sub_zero] at h1
  exact h1.trans h2

/-- **Non-Abelian Smoothed Chebotarev Dichotomy** (`\label{thm:lo-cheb-nonabelian-smoothed}`). -/
theorem lagariasOdlyzko_nonabelian_smoothed_dichotomy (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {ω₁ : ℝ} (hω₁ : 1116 * loAbelianConductorBound L ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    (loZetaExceptionalZeros L = ∅ ∧ ∀ C : ConjClasses (L ≃ₐ[K] L),
        ‖(lagariasOdlyzkoClassSmoothedSum K L C ω₁ m₂ : ℂ) -
            (lagariasOdlyzkoClassDensity K L C : ℂ)‖ ≤ loAbelianExplicitRemainder L ω₁ m₂) ∨
    (∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ loZetaExceptionalZeros L = {(β₀ : ℂ)} ∧ ∀ g : L ≃ₐ[K] L,
        ∃ χ₀ : (L ≃ₐ[↥(IntermediateField.fixedField (Subgroup.zpowers g))] L) →* ℂˣ,
          χ₀ ^ 2 = 1 ∧
          ((χ₀ g.toFixedFieldAlgEquiv : ℂ) = 1 ∨ (χ₀ g.toFixedFieldAlgEquiv : ℂ) = -1) ∧
          ‖(lagariasOdlyzkoClassSmoothedSum K L (ConjClasses.mk g) ω₁ m₂ : ℂ) -
              (lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) : ℂ) *
                (1 - (((χ₀ g.toFixedFieldAlgEquiv)⁻¹ : ℂˣ) : ℂ) *
                  pairKernel ω₁ 4 4 m₂ (β₀ : ℂ))‖ ≤ loAbelianExplicitRemainder L ω₁ m₂) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (loZeta_exceptionalZeros_card_le_one L) with h0 | h1
  · exact Or.inl ⟨Finset.card_eq_zero.mp h0,
      lagariasOdlyzko_nonabelian_smoothed_no_exceptional K L (Finset.card_eq_zero.mp h0) hω₁ hm₂⟩
  · right
    let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
    obtain ⟨β, hβ_eq⟩ := Finset.card_eq_one.mp h1
    have hβ_mem : β ∈ loZetaExceptionalZeros L := hβ_eq ▸ Finset.mem_singleton_self β
    obtain ⟨him, hpos, hlt1, hmult1⟩ := loZeta_exceptionalZeros_properties L hβ_mem
    obtain ⟨hm_nz, hzf, _⟩ := loZeta_mem_exceptionalZeros_iff.mp hβ_mem
    set β₀ : ℝ := β.re
    have hβ_real : β = (β₀ : ℂ) := Complex.ext rfl him
    rw [hβ_real] at hβ_eq hm_nz hmult1
    have hzf_real :
        1 - β₀ ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0) := hzf
    refine ⟨β₀, hpos, hlt1, hβ_eq, fun g ↦ ?_⟩
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    obtain ⟨χ₀, hχ₀_mult, _⟩ :=
      loAbelian_existsUnique_artinChar_of_simple_real_zero (↥E) L β₀ hmult1
    have hχ₀_nz : heckeZeroMult (primitiveArtinCharacter (↥E) L χ₀) (β₀ : ℂ) ≠ 0 := by omega
    have hquad := loAbelian_quadratic_of_unique_artinChar_real_zero (↥E) L β₀ hmult1 hχ₀_nz
    refine ⟨χ₀, hquad.2.1, hquad.2.2.1 g.toFixedFieldAlgEquiv, ?_⟩
    obtain ⟨hsigned, hrem_le⟩ := lagariasOdlyzko_nonabelian_signed_smoothed_chebotarev K L g hω₁ hm₂
    have hexc := loAbelian_exceptionalTerm_eq_of_zero (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂
      hm_nz hzf_real hχ₀_nz
    have hdens := lagariasOdlyzko_classDensity_eq_inv_fiberMult_mul K L g
    have hrew : (lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) : ℂ) -
          (loDeuringFiberMult g : ℂ)⁻¹ *
            loAbelianExceptionalTerm (↥E) L g.toFixedFieldAlgEquiv ω₁ m₂ =
        (lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) : ℂ) *
          (1 - (((χ₀ g.toFixedFieldAlgEquiv)⁻¹ : ℂˣ) : ℂ) * pairKernel ω₁ 4 4 m₂ (β₀ : ℂ)) := by
      rw [hexc, hdens]
      push_cast
      ring
    rw [← hrew]
    exact hsigned.trans hrem_le

end NonAbelianSmoothedFormula

/-! ### 4. Effective Chebotarev Prime Bounds, Least Frobenius Prime, and `li(x)` Bridge -/

section EffectivePrimeBounds

attribute [local instance] loDeuring_isAbelianGalois_fixedField

private theorem lagariasOdlyzko_two_mul_cube_le_exp_four {B : ℝ} (hB : 2 ≤ B) :
    2 * B ^ 3 ≤ Real.exp (4 * B) := by
  have hB_exp : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have h2_exp : 2 ≤ Real.exp B :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hB2 : B * B ≤ Real.exp (B + B) := by
    rw [Real.exp_add]
    exact mul_le_mul hB_exp hB_exp (by linarith) (Real.exp_pos B).le
  have h2B3 : 2 * (B * (B * B)) ≤ Real.exp (B + (B + (B + B))) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul h2_exp (mul_le_mul hB_exp hB2 (by positivity) (Real.exp_pos B).le)
      (by positivity) (Real.exp_pos B).le
  calc 2 * B ^ 3 = 2 * (B * (B * B)) := by ring
    _ ≤ Real.exp (B + (B + (B + B))) := h2B3
    _ = Real.exp (4 * B) := by rw [show B + (B + (B + B)) = 4 * B by ring]

private theorem lagariasOdlyzko_conductor_sub_bounds (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    (Module.finrank ℚ K : ℝ) ≤ loAbelianConductorBound L ∧
      Real.log ((NumberField.discr L).natAbs : ℝ) ≤ loAbelianConductorBound L ∧
      1 ≤ loAbelianConductorBound L * lagariasOdlyzkoClassDensity K L C := by
  have hmul := Module.finrank_mul_finrank ℚ K L
  have hK1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hKL1 : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hK_le : (Module.finrank ℚ K : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_le.mpr (by nlinarith)
  have hKL_le : (Module.finrank K L : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
    Nat.cast_le.mpr (by nlinarith)
  have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  have hB1 : (Module.finrank ℚ K : ℝ) ≤ loAbelianConductorBound L := by
    rw [loAbelian_conductorBound_def]
    linarith
  have hB2 : Real.log ((NumberField.discr L).natAbs : ℝ) ≤ loAbelianConductorBound L := by
    rw [loAbelian_conductorBound_def]
    linarith
  have hKL_B : (Module.finrank K L : ℝ) ≤ loAbelianConductorBound L := by
    rw [loAbelian_conductorBound_def]
    linarith
  obtain ⟨hδ_pos, hge, _⟩ := lagariasOdlyzko_classDensity_bounds K L C
  have hKL_pos : (0 : ℝ) < (Module.finrank K L : ℝ) := Nat.cast_pos.mpr hKL1
  refine ⟨hB1, hB2, ?_⟩
  calc (1 : ℝ) = (Module.finrank K L : ℝ) * (1 / (Module.finrank K L : ℝ)) :=
        (mul_one_div_cancel hKL_pos.ne').symm
    _ ≤ (Module.finrank K L : ℝ) * lagariasOdlyzkoClassDensity K L C :=
        mul_le_mul_of_nonneg_left hge hKL_pos.le
    _ ≤ loAbelianConductorBound L * lagariasOdlyzkoClassDensity K L C :=
        mul_le_mul_of_nonneg_right hKL_B hδ_pos.le

/-- **Effective Degree-One Chebyshev Lower Bound** (`\label{thm:lo-cheb-effective-lower}`). -/
theorem lagariasOdlyzko_degOne_chebyshev_lower_bound (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ}
    (hx : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound L) ≤ x) :
    (lagariasOdlyzkoClassDensity K L C / 2) * x ^ (3 / 10 : ℝ) ≤
      ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  set B : ℝ := loAbelianConductorBound L
  have hB_ge2 : 2 ≤ B := loAbelian_two_le_conductorBound L
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hab_lb := loAbelian_chebyshev_lower_bound (↥E) L g.toFixedFieldAlgEquiv hx
  rw [loAbelian_frobeniusChebyshevSum_def,
    ← lagariasOdlyzko_fixedField_degOneFinset_eq K L g hx_pos.le] at hab_lb
  have htrans_err := (loDeuring_log_transfer_error_le g x).2
  set θ₁ : ℝ := ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
    Real.log (Ideal.absNorm 𝔭.asIdeal)
  have hm_ge1 : (1 : ℝ) ≤ (loDeuringFiberMult g : ℝ) :=
    Nat.one_le_cast.mpr (loDeuring_fiberMult_pos g)
  have hm_posR : (0 : ℝ) < (loDeuringFiberMult g : ℝ) := by linarith
  have hmul_lb : x ^ (3 / 10 : ℝ) / (Module.finrank (↥E) L : ℝ) -
        (Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) ≤
      θ₁ * (loDeuringFiberMult g : ℝ) := by linarith
  have hdiv_lb : lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) * x ^ (3 / 10 : ℝ) -
        ((Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ)) /
          (loDeuringFiberMult g : ℝ) ≤ θ₁ := by
    have h1 := (div_le_iff₀ hm_posR).mpr hmul_lb
    have hrew : (x ^ (3 / 10 : ℝ) / (Module.finrank (↥E) L : ℝ) -
          (Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ)) /
          (loDeuringFiberMult g : ℝ) =
        lagariasOdlyzkoClassDensity K L (ConjClasses.mk g) * x ^ (3 / 10 : ℝ) -
          ((Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ)) /
            (loDeuringFiberMult g : ℝ) := by
      rw [lagariasOdlyzko_classDensity_eq_inv_fiberMult_mul K L g]
      ring
    rwa [hrew] at h1
  obtain ⟨_, hlogD_le_B, hB_δ⟩ := lagariasOdlyzko_conductor_sub_bounds K L (ConjClasses.mk g)
  have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have hram_div_le := div_le_self
    (mul_nonneg (Nat.cast_nonneg (Module.finrank K ↥E)) hd_nn) hm_ge1
  have hEK_le_B : (Module.finrank K ↥E : ℝ) ≤ B := by
    have h1 := Module.finrank_mul_finrank ℚ K ↥E
    have h2 := Module.finrank_mul_finrank ℚ ↥E L
    have hK1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hEL1 : 1 ≤ Module.finrank ↥E L := Module.finrank_pos
    have hle : (Module.finrank K ↥E : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
      Nat.cast_le.mpr (by nlinarith)
    dsimp only [B]
    rw [loAbelian_conductorBound_def]
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]
  have hram_B2 : (Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) ≤
      B ^ 2 := by
    rw [sq]
    exact mul_le_mul hEK_le_B hlogD_le_B hd_nn (by linarith)
  have hcube : 2 * B ^ 3 ≤ x ^ (3 / 10 : ℝ) := by
    have hlog_ge : 2 * (10 : ℝ) ^ 24 * B ≤ Real.log x := by
      rw [← Real.log_exp (2 * (10 : ℝ) ^ 24 * B)]
      exact Real.log_le_log (Real.exp_pos _) hx
    rw [Real.rpow_def_of_pos hx_pos]
    exact (lagariasOdlyzko_two_mul_cube_le_exp_four hB_ge2).trans
      (Real.exp_le_exp.mpr (by linarith))
  set δ_C : ℝ := lagariasOdlyzkoClassDensity K L (ConjClasses.mk g)
  have hδ_pos := (lagariasOdlyzko_classDensity_bounds K L (ConjClasses.mk g)).1
  have hB2_le_half : B ^ 2 ≤ (δ_C / 2) * x ^ (3 / 10 : ℝ) := by
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * (B * δ_C) := mul_le_mul_of_nonneg_left hB_δ (by positivity)
      _ = (δ_C / 2) * (2 * B ^ 3) := by ring
      _ ≤ (δ_C / 2) * x ^ (3 / 10 : ℝ) := mul_le_mul_of_nonneg_left hcube (by positivity)
  linarith

/-- **Effective Chebyshev Lower Bound (`θ_C`)** (`\label{thm:lo-cheb-effective-lower}`). -/
theorem lagariasOdlyzko_classTheta_lower_bound (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ}
    (hx : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound L) ≤ x) :
    (lagariasOdlyzkoClassDensity K L C / 2) * x ^ (3 / 10 : ℝ) ≤
        lagariasOdlyzkoClassTheta K L C x ∧ 0 < lagariasOdlyzkoClassTheta K L C x := by
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hx_gt1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hdeg1 := lagariasOdlyzko_degOne_chebyshev_lower_bound K L C hx
  have hge := (lagariasOdlyzko_classTheta_sub_degOne_le K L C hx_gt1.le).1
  have hpos_lhs : 0 < (lagariasOdlyzkoClassDensity K L C / 2) * x ^ (3 / 10 : ℝ) :=
    mul_pos (half_pos (lagariasOdlyzko_classDensity_bounds K L C).1)
      (Real.rpow_pos_of_pos (by linarith) _)
  have hle : (lagariasOdlyzkoClassDensity K L C / 2) * x ^ (3 / 10 : ℝ) ≤
      lagariasOdlyzkoClassTheta K L C x := by linarith
  exact ⟨hle, lt_of_lt_of_le hpos_lhs hle⟩

/-- **Effective Prime-Counting Lower Bound (`π_C`)** (`\label{thm:lo-cheb-effective-lower}`). -/
theorem lagariasOdlyzko_classPi_lower_bound (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ}
    (hx : Real.exp (2 * (10 : ℝ) ^ 24 * loAbelianConductorBound L) ≤ x) :
    (lagariasOdlyzkoClassDensity K L C / 2) * (x ^ (3 / 10 : ℝ) / Real.log x) ≤
        ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ∧
      ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ≤ lagariasOdlyzkoClassPi K L C x ∧
      0 < lagariasOdlyzkoClassPi K L C x := by
  have hB_ge2 : 2 ≤ loAbelianConductorBound L := loAbelian_two_le_conductorBound L
  have hx_gt1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hdeg1 := lagariasOdlyzko_degOne_chebyshev_lower_bound K L C hx
  have hsum_le : ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
      ((loDeuringDegOneFrobFinset K L C x).card : ℝ) * Real.log x := by
    calc ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal)
        ≤ ∑ _𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log x :=
          Finset.sum_le_sum fun 𝔭 h𝔭 ↦ Real.log_le_log
            (Nat.cast_pos.mpr (loDeuring_mem_degOneFrobFinset.mp h𝔭).2.1.pos)
            (loDeuring_mem_degOneFrobFinset.mp h𝔭).1
      _ = ((loDeuringDegOneFrobFinset K L C x).card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_lb : (lagariasOdlyzkoClassDensity K L C / 2) * (x ^ (3 / 10 : ℝ) / Real.log x) ≤
      ((loDeuringDegOneFrobFinset K L C x).card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hlog_pos]
    exact hdeg1.trans hsum_le
  have hpi_ge : ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ≤
      lagariasOdlyzkoClassPi K L C x := by
    linarith [(lagariasOdlyzko_classPi_sub_degOne_le K L C x).1]
  have hpos_lhs : 0 < (lagariasOdlyzkoClassDensity K L C / 2) * (x ^ (3 / 10 : ℝ) / Real.log x) :=
    mul_pos (half_pos (lagariasOdlyzko_classDensity_bounds K L C).1)
      (div_pos (Real.rpow_pos_of_pos (by linarith) _) hlog_pos)
  exact ⟨hcard_lb, hpi_ge, lt_of_lt_of_le hpos_lhs (hcard_lb.trans hpi_ge)⟩

/-- **Effective Least Prime Ideal in a Conjugacy Class** (`\label{thm:lo-cheb-least-prime}`). -/
theorem lagariasOdlyzko_exists_least_frobenius_prime (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C ∧
        𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K L ∧ (Ideal.absNorm 𝔭.asIdeal).Prime ∧
        (NumberField.discr L).natAbs < Ideal.absNorm 𝔭.asIdeal ∧
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Real.exp (2 * (10 : ℝ) ^ 24 *
          (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ))) := by
  set B : ℝ := loAbelianConductorBound L
  set x₀ : ℝ := Real.exp (2 * (10 : ℝ) ^ 24 * B)
  set D : ℕ := (NumberField.discr L).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  have hB_ge2 : 2 ≤ B := loAbelian_two_le_conductorBound L
  obtain ⟨hK_le_B, hlogD_le_B, hB_δ⟩ := lagariasOdlyzko_conductor_sub_bounds K L C
  set S_all := loDeuringDegOneFrobFinset K L C x₀
  set S_le := S_all.filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal ≤ D)
  have hmaps : ∀ 𝔭 ∈ S_le, TauCeti.rationalPrimeBelow 𝔭 ∈ Finset.Icc 1 D := fun 𝔭 h𝔭 ↦ by
    have hpN : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
      simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔭) (n := 1)
        (Ideal.inertiaDeg_pos _ _)
    exact Finset.mem_Icc.mpr ⟨(TauCeti.prime_rationalPrimeBelow 𝔭).pos,
      hpN.trans (Finset.mem_filter.mp h𝔭).2⟩
  have hcard_le : S_le.card ≤ D * Module.finrank ℚ K := by
    have hfib : S_le.card ≤ (Finset.Icc 1 D).card * Module.finrank ℚ K := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun m _ ↦ TauCeti.card_filter_rationalPrimeBelow_le_finrank S_le m
    have hIcc : (Finset.Icc 1 D).card = D := by
      rw [Nat.card_Icc]
      omega
    rwa [hIcc] at hfib
  have hD_le_expB : (D : ℝ) ≤ Real.exp B := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hD_pos)]
    exact Real.exp_le_exp.mpr hlogD_le_B
  have hsum_le_small : ∑ 𝔭 ∈ S_le, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ B ^ 2 * Real.exp B := by
    have h1 : ∑ 𝔭 ∈ S_le, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ (S_le.card : ℝ) * B := by
      calc ∑ 𝔭 ∈ S_le, Real.log (Ideal.absNorm 𝔭.asIdeal)
          ≤ ∑ _𝔭 ∈ S_le, B := Finset.sum_le_sum fun 𝔭 h𝔭 ↦ by
              obtain ⟨h_all, hle⟩ := Finset.mem_filter.mp h𝔭
              have hp := (loDeuring_mem_degOneFrobFinset.mp h_all).2.1
              exact (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hle)).trans
                hlogD_le_B
        _ = (S_le.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (S_le.card : ℝ) ≤ Real.exp B * B :=
      (show (S_le.card : ℝ) ≤ (D : ℝ) * (Module.finrank ℚ K : ℝ) by exact_mod_cast hcard_le).trans
        (mul_le_mul hD_le_expB hK_le_B (Nat.cast_nonneg _) (Real.exp_pos _).le)
    calc ∑ 𝔭 ∈ S_le, Real.log (Ideal.absNorm 𝔭.asIdeal)
        ≤ (Real.exp B * B) * B := h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
      _ = B ^ 2 * Real.exp B := by ring
  have hsum_all_ge := lagariasOdlyzko_degOne_chebyshev_lower_bound K L C (le_refl x₀)
  set δ_C : ℝ := lagariasOdlyzkoClassDensity K L C
  have hstrict : B ^ 2 * Real.exp B < (δ_C / 2) * x₀ ^ (3 / 10 : ℝ) := by
    have hx₀_rpow : x₀ ^ (3 / 10 : ℝ) = Real.exp (6 * (10 : ℝ) ^ 23 * B) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      exact congrArg Real.exp (by ring)
    rw [hx₀_rpow]
    have h2B3_exp : 2 * B ^ 3 * Real.exp B ≤ Real.exp (5 * B) := by
      calc 2 * B ^ 3 * Real.exp B ≤ Real.exp (4 * B) * Real.exp B :=
            mul_le_mul_of_nonneg_right (lagariasOdlyzko_two_mul_cube_le_exp_four hB_ge2)
              (Real.exp_pos B).le
        _ = Real.exp (5 * B) := by
            rw [← Real.exp_add]
            exact congrArg Real.exp (by ring)
    have hlt_mul : 2 * B ^ 3 * Real.exp B < B * δ_C * Real.exp (6 * (10 : ℝ) ^ 23 * B) :=
      lt_of_lt_of_le (h2B3_exp.trans_lt (Real.exp_lt_exp.mpr (by linarith)))
        ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hB_δ (Real.exp_pos _).le))
    by_contra hge
    have hle : δ_C / 2 * Real.exp (6 * (10 : ℝ) ^ 23 * B) ≤ B ^ 2 * Real.exp B := not_lt.mp hge
    have hprod_ge : B * δ_C * Real.exp (6 * (10 : ℝ) ^ 23 * B) ≤ 2 * B ^ 3 * Real.exp B := by
      calc B * δ_C * Real.exp (6 * (10 : ℝ) ^ 23 * B)
          = (2 * B) * (δ_C / 2 * Real.exp (6 * (10 : ℝ) ^ 23 * B)) := by ring
        _ ≤ (2 * B) * (B ^ 2 * Real.exp B) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * B ^ 3 * Real.exp B := by ring
    linarith
  have hex_gt : ∃ 𝔭 ∈ S_all, ¬ Ideal.absNorm 𝔭.asIdeal ≤ D := by
    by_contra hall
    push Not at hall
    have heq : S_all = S_le := Finset.ext fun 𝔭 ↦
      ⟨fun h ↦ Finset.mem_filter.mpr ⟨h, hall 𝔭 h⟩, fun h ↦ (Finset.mem_filter.mp h).1⟩
    rw [← heq] at hsum_le_small
    linarith
  obtain ⟨𝔭, h𝔭_all, hnot_le⟩ := hex_gt
  obtain ⟨hle_x₀, hp, hfrob⟩ := loDeuring_mem_degOneFrobFinset.mp h𝔭_all
  dsimp only [x₀, B] at hle_x₀
  rw [loAbelian_conductorBound_def] at hle_x₀
  exact ⟨𝔭, hfrob, NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes C hfrob,
    hp, not_le.mp hnot_le, hle_x₀⟩

/-- Norm-fiber weight on degree-1 Frobenius primes (`\label{def:lo-cheb-degone-weight}`). -/
def lagariasOdlyzkoDegOneClassWeight (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) : ℝ :=
  (((loDeuringDegOneFrobFinset K L C (n : ℝ)).filter
      (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)).card : ℝ)

/-- Nonnegativity, prime support, and `[K : ℚ]` bound (`\label{def:lo-cheb-degone-weight}`). -/
theorem lagariasOdlyzko_degOneClassWeight_nonneg_and_le (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) (n : ℕ) :
    0 ≤ lagariasOdlyzkoDegOneClassWeight K L C n ∧
      (¬ Nat.Prime n → lagariasOdlyzkoDegOneClassWeight K L C n = 0) ∧
      lagariasOdlyzkoDegOneClassWeight K L C n ≤ (Module.finrank ℚ K : ℝ) := by
  rw [lagariasOdlyzkoDegOneClassWeight]
  set F := (loDeuringDegOneFrobFinset K L C (n : ℝ)).filter
    (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n)
  refine ⟨Nat.cast_nonneg _, fun hnp ↦ ?_, ?_⟩
  · have hemp : F = ∅ := Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦
      hnp ((Finset.mem_filter.mp h𝔭).2 ▸
        (loDeuring_mem_degOneFrobFinset.mp (Finset.mem_filter.mp h𝔭).1).2.1)
    simp [hemp]
  · have hsub : F ⊆ (loDeuringDegOneFrobFinset K L C (n : ℝ)).filter
        (fun 𝔭 ↦ TauCeti.rationalPrimeBelow 𝔭 = n) := fun 𝔭 h𝔭 ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h𝔭
      have hp := (loDeuring_mem_degOneFrobFinset.mp h1).2.1
      have hnot_hi : 𝔭 ∉ TauCeti.higherDegreePrimes K :=
        mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp (not_not.mpr hp)
      have hf1 : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
        have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
        rw [TauCeti.mem_higherDegreePrimes] at hnot_hi
        omega
      have hq : TauCeti.rationalPrimeBelow 𝔭 = n := by
        rw [← h2, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hf1, pow_one]
      exact Finset.mem_filter.mpr ⟨h1, hq⟩
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
      (TauCeti.card_filter_rationalPrimeBelow_le_finrank _ n))

private theorem lagariasOdlyzko_fiber_eq_of_mem_Icc (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) {x : ℝ} (hx : 2 ≤ x) {n : ℕ}
    (hn : n ∈ Finset.Icc 2 (Nat.floor x)) :
    (loDeuringDegOneFrobFinset K L C x).filter (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n) =
      (loDeuringDegOneFrobFinset K L C (n : ℝ)).filter
        (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n) := by
  have hn_le_x : (n : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  ext 𝔭
  simp only [Finset.mem_filter, loDeuring_mem_degOneFrobFinset]
  exact ⟨fun ⟨⟨_, hp, hf⟩, heq⟩ ↦ ⟨⟨by rw [heq], hp, hf⟩, heq⟩,
    fun ⟨⟨_, hp, hf⟩, heq⟩ ↦ ⟨⟨heq.symm ▸ hn_le_x, hp, hf⟩, heq⟩⟩

/-- Weighted `loMellinPi` and `loMellinTheta` identities (`\label{def:lo-cheb-degone-weight}`). -/
theorem lagariasOdlyzko_mellinPi_and_theta_degOneClassWeight (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) :
    loMellinPi (lagariasOdlyzkoDegOneClassWeight K L C) x =
        ((loDeuringDegOneFrobFinset K L C x).card : ℝ) ∧
      loMellinTheta (lagariasOdlyzkoDegOneClassWeight K L C) x =
        ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x, Real.log (Ideal.absNorm 𝔭.asIdeal) := by
  by_cases hx : x < 2
  · have hemp : loDeuringDegOneFrobFinset K L C x = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ ?_
      obtain ⟨hle, hp, _⟩ := loDeuring_mem_degOneFrobFinset.mp h𝔭
      have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := Nat.cast_le.mpr hp.two_le
      linarith
    exact ⟨by simp [loMellin_pi_of_lt_two _ hx, hemp],
      by simp [loMellin_theta_of_lt_two _ hx, hemp]⟩
  · push Not at hx
    have hmaps : ∀ 𝔭 ∈ loDeuringDegOneFrobFinset K L C x,
        Ideal.absNorm 𝔭.asIdeal ∈ Finset.Icc 2 (Nat.floor x) := fun 𝔭 h𝔭 ↦
      Finset.mem_Icc.mpr ⟨(loDeuring_mem_degOneFrobFinset.mp h𝔭).2.1.two_le,
        (Nat.le_floor_iff (by linarith)).mpr (loDeuring_mem_degOneFrobFinset.mp h𝔭).1⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, loMellin_pi_def]
      refine (Finset.sum_congr rfl fun n hn ↦ ?_).symm
      rw [lagariasOdlyzkoDegOneClassWeight, lagariasOdlyzko_fiber_eq_of_mem_Icc K L C hx hn]
    · rw [← Finset.sum_fiberwise_of_maps_to hmaps, loMellin_theta_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hc : ∑ 𝔭 ∈ (loDeuringDegOneFrobFinset K L C x).filter
            (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n), Real.log (Ideal.absNorm 𝔭.asIdeal) =
          ∑ _𝔭 ∈ (loDeuringDegOneFrobFinset K L C x).filter
            (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n), Real.log (n : ℝ) :=
        Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by rw [(Finset.mem_filter.mp h𝔭).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, lagariasOdlyzkoDegOneClassWeight,
        lagariasOdlyzko_fiber_eq_of_mem_Icc K L C hx hn]

/-- Smoothed `loMellinPairSum` identity (`\label{def:lo-cheb-degone-weight}`). -/
theorem lagariasOdlyzko_mellinPairSum_degOneClassWeight (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    loMellinPairSum (lagariasOdlyzkoDegOneClassWeight K L C) ω₁ m₂ =
      lagariasOdlyzkoClassSmoothedSum K L C ω₁ m₂ := by
  have hm2_ge1 : (1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
  have he1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexpX_ge2 : 2 ≤ Real.exp (4 * ω₁ + 4 * (m₂ : ℝ)) :=
    he1_gt2.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp2_ge2 : 2 ≤ Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))) :=
    he1_gt2.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hfX_ge2 : 2 ≤ Nat.floor (Real.exp (4 * ω₁ + 4 * (m₂ : ℝ))) :=
    (Nat.le_floor_iff (by positivity)).mpr hexpX_ge2
  rw [loMellin_pairSum_eq_sum_Ioc _ hω₁ hm₂, lagariasOdlyzkoClassSmoothedSum]
  have hmaps : ∀ 𝔭 ∈ loDeuringDegOneFrobFinset K L C (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ)))),
      Ideal.absNorm 𝔭.asIdeal ∈
        Finset.Icc 2 (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))) := fun 𝔭 h𝔭 ↦
    Finset.mem_Icc.mpr ⟨(loDeuring_mem_degOneFrobFinset.mp h𝔭).2.1.two_le,
      (Nat.le_floor_iff (by positivity)).mpr (loDeuring_mem_degOneFrobFinset.mp h𝔭).1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm_eq : ∀ n ∈ Finset.Icc 2 (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))),
      ∑ 𝔭 ∈ (loDeuringDegOneFrobFinset K L C (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))).filter
          (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
        Real.log (Ideal.absNorm 𝔭.asIdeal) *
          pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔭.asIdeal)) =
      lagariasOdlyzkoDegOneClassWeight K L C n * Real.log (n : ℝ) *
        pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ)) := fun n hn ↦ by
    have hc : ∑ 𝔭 ∈ (loDeuringDegOneFrobFinset K L C
          (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))).filter
          (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
        Real.log (Ideal.absNorm 𝔭.asIdeal) *
          pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm 𝔭.asIdeal)) =
      ∑ _𝔭 ∈ (loDeuringDegOneFrobFinset K L C (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))).filter
          (fun 𝔭 ↦ Ideal.absNorm 𝔭.asIdeal = n),
        (Real.log (n : ℝ) * pairWeight ω₁ 4 4 m₂ (Real.log (n : ℝ))) :=
      Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by rw [(Finset.mem_filter.mp h𝔭).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, lagariasOdlyzkoDegOneClassWeight,
      lagariasOdlyzko_fiber_eq_of_mem_Icc K L C hexp2_ge2 hn, mul_assoc]
  rw [Finset.sum_congr rfl hterm_eq]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_Icc.mpr
    ⟨le_trans hfX_ge2 (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2⟩) fun n hn hnot ↦ ?_
  have hn_le : n ≤ Nat.floor (Real.exp (4 * ω₁ + 4 * (m₂ : ℝ))) := by
    have h2 := (Finset.mem_Icc.mp hn).2
    rw [Finset.mem_Ioc] at hnot
    omega
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hn).1)
  have hlog_le : Real.log (n : ℝ) ≤ 4 * ω₁ + 4 * (m₂ : ℝ) := by
    rw [← Real.log_exp (4 * ω₁ + 4 * (m₂ : ℝ))]
    exact Real.log_le_log hn_pos ((Nat.cast_le.mpr hn_le).trans (Nat.floor_le (Real.exp_pos _).le))
  rcases eq_or_lt_of_le hlog_le with heq | hlt
  · rw [heq, loMellin_pairWeight_left_endpoint_zero hω₁ hm₂, mul_zero]
  · have hnot_mem : Real.log (n : ℝ) ∉ Set.Icc (((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4)
        (2 * ((4 : ℕ) : ℝ) * ω₁ + 2 * (m₂ : ℝ) * 4) := fun hm ↦ by
      have hleft := hm.1
      push_cast at hleft
      linarith
    rw [pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot_mem, mul_zero]

private theorem lagariasOdlyzko_abs_classPi_sub_via_mellin (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x M R : ℝ)
    (hmellin : |loMellinPi (lagariasOdlyzkoDegOneClassWeight K L C) x - M| ≤ R) :
    |lagariasOdlyzkoClassPi K L C x - M| ≤ R + (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  obtain ⟨hpi0, hpi_hi⟩ := lagariasOdlyzko_classPi_sub_degOne_le K L C x
  rw [← (lagariasOdlyzko_mellinPi_and_theta_degOneClassWeight K L C x).1] at hpi0 hpi_hi
  have hpi_abs : |lagariasOdlyzkoClassPi K L C x -
      loMellinPi (lagariasOdlyzkoDegOneClassWeight K L C) x| ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt x := by rwa [abs_of_nonneg hpi0]
  have hrew : lagariasOdlyzkoClassPi K L C x - M =
      (loMellinPi (lagariasOdlyzkoDegOneClassWeight K L C) x - M) +
        (lagariasOdlyzkoClassPi K L C x -
          loMellinPi (lagariasOdlyzkoDegOneClassWeight K L C) x) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add hmellin hpi_abs)

/-- Uniform Chebyshev-to-`li(x)` error transfer (`\label{thm:lo-cheb-li-bridge}`). -/
theorem lagariasOdlyzko_abs_classPi_sub_li_div_log_two (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (η β₀ E : ℝ) (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1) {x : ℝ} (hx : 2 ≤ x)
    (hbound : ∀ t ∈ Set.Icc 2 x, |lagariasOdlyzkoClassTheta K L C t -
        (lagariasOdlyzkoClassDensity K L C * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |lagariasOdlyzkoClassPi K L C x -
        (lagariasOdlyzkoClassDensity K L C * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      E / Real.log 2 + (Module.finrank ℚ K : ℝ) * Real.sqrt x * (Real.log x / Real.log 2 + 1) := by
  set c := lagariasOdlyzkoDegOneClassWeight K L C
  set δ := lagariasOdlyzkoClassDensity K L C
  have hdeg1_bd : ∀ t ∈ Set.Icc 2 x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤
        E + (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
    intro t ht
    have ht1 : 1 ≤ t := by linarith [ht.1]
    obtain ⟨h0, hhi⟩ := lagariasOdlyzko_classTheta_sub_degOne_le K L C ht1
    rw [← (lagariasOdlyzko_mellinPi_and_theta_degOneClassWeight K L C t).2] at h0 hhi
    have hhi_x : (Module.finrank ℚ K : ℝ) * Real.sqrt t * Real.log t ≤
        (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (Nat.cast_nonneg _))
        (Real.log_le_log (by linarith [ht.1]) ht.2) (Real.log_nonneg ht1) (by positivity)
    have hth := hbound t ht
    rw [abs_le] at hth ⊢
    exact ⟨by linarith, by linarith⟩
  have hmellin := loMellin_abs_pi_sub_li_exc_le_div_log_two c δ η β₀
    (E + (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x) hβ₀ hβ₁ hx hdeg1_bd
  have hcomb := lagariasOdlyzko_abs_classPi_sub_via_mellin K L C x _ _ hmellin
  linarith [show (E + (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x) / Real.log 2 +
      (Module.finrank ℚ K : ℝ) * Real.sqrt x =
    E / Real.log 2 + (Module.finrank ℚ K : ℝ) * Real.sqrt x * (Real.log x / Real.log 2 + 1) by ring]

/-- Balanced `loMellinOptDelta` `li(x)` error bound (`\label{thm:lo-cheb-li-bridge}`). -/
theorem lagariasOdlyzko_abs_classPi_sub_li_of_optDelta (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (B₀ C₀ : ℝ) {x : ℝ} (hx : Real.exp 4 ≤ x)
    (hB₀ : 0 ≤ B₀) (hC₀ : 0 ≤ C₀)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta (lagariasOdlyzkoDegOneClassWeight K L C) t -
          lagariasOdlyzkoClassDensity K L C * (t - 2)| ≤ B₀ * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta (lagariasOdlyzkoDegOneClassWeight K L C) t -
          lagariasOdlyzkoClassDensity K L C * (t - 2)| ≤
        C₀ * (t * loMellinOptDelta (Module.finrank ℚ L) t)) :
    |lagariasOdlyzkoClassPi K L C x - lagariasOdlyzkoClassDensity K L C * loMellinLi x| ≤
      2 * (C₀ * (x * loMellinOptDelta (Module.finrank ℚ L) x)) / Real.log x +
        4 * B₀ * Real.sqrt x / Real.log x + (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  exact lagariasOdlyzko_abs_classPi_sub_via_mellin K L C x _ _
    (loMellin_abs_pi_sub_li_of_optDelta_bound (lagariasOdlyzkoDegOneClassWeight K L C)
      (lagariasOdlyzkoClassDensity K L C) B₀ C₀ (Module.finrank ℚ L) hx hn hB₀ hC₀ hlow hhigh)

/-- Balanced `loMellinOptDelta` `li(x) - η * li_{β₀}(x)` bound (`\label{thm:lo-cheb-li-bridge}`). -/
theorem lagariasOdlyzko_abs_classPi_sub_li_exc_of_optDelta (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (η β₀ B₀ C₀ : ℝ) (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1)
    {x : ℝ} (hx : Real.exp 4 ≤ x) (hB₀ : 0 ≤ B₀) (hC₀ : 0 ≤ C₀)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta (lagariasOdlyzkoDegOneClassWeight K L C) t -
          (lagariasOdlyzkoClassDensity K L C * (t - 2) -
            η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ B₀ * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta (lagariasOdlyzkoDegOneClassWeight K L C) t -
          (lagariasOdlyzkoClassDensity K L C * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤
        C₀ * (t * loMellinOptDelta (Module.finrank ℚ L) t)) :
    |lagariasOdlyzkoClassPi K L C x -
        (lagariasOdlyzkoClassDensity K L C * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      2 * (C₀ * (x * loMellinOptDelta (Module.finrank ℚ L) x)) / Real.log x +
        4 * B₀ * Real.sqrt x / Real.log x + (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  exact lagariasOdlyzko_abs_classPi_sub_via_mellin K L C x _ _
    (loMellin_abs_pi_sub_li_exc_of_optDelta_bound (lagariasOdlyzkoDegOneClassWeight K L C)
      (lagariasOdlyzkoClassDensity K L C) η β₀ B₀ C₀ (Module.finrank ℚ L) hβ₀ hβ₁ hx hn hB₀ hC₀
      hlow hhigh)

end EffectivePrimeBounds

/-! ### 5. Concrete Arithmetic Witnesses and Sharpness Obstructions -/

section WitnessesAndSharpness

/-- Concrete rational witness (`ℚ / ℚ`, `\label{prop:lo-cheb-witnesses}`). -/
theorem lagariasOdlyzko_rat_witness {ω₁ : ℝ} (hω₁ : 2232 ≤ ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (x : ℝ) :
    let C₁ : ConjClasses (ℚ ≃ₐ[ℚ] ℚ) := ConjClasses.mk (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    lagariasOdlyzkoClassDensity ℚ ℚ C₁ = 1 ∧ 1 ≤ lagariasOdlyzkoClassPi ℚ ℚ C₁ 2 ∧
      Real.log 2 ≤ lagariasOdlyzkoClassTheta ℚ ℚ C₁ 2 ∧
      1 ≤ lagariasOdlyzkoDegOneClassWeight ℚ ℚ C₁ 2 ∧
      lagariasOdlyzkoHigherDegClassFinset ℚ ℚ C₁ x = ∅ ∧
      ‖(lagariasOdlyzkoClassSmoothedSum ℚ ℚ C₁ ω₁ m₂ : ℂ) - 1‖ ≤
        loAbelianExplicitRemainder ℚ ω₁ m₂ := by
  intro C₁
  obtain ⟨v₂, hv₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have hv₂_frob := NumberField.Chebotarev.mem_frobeniusPrimeSet_self v₂ C₁
  have hv₂_cls : v₂ ∈ lagariasOdlyzkoClassFinset ℚ ℚ C₁ 2 := by
    rw [lagariasOdlyzko_mem_classFinset, hv₂]
    exact ⟨by norm_num, hv₂_frob⟩
  have hpi : 1 ≤ lagariasOdlyzkoClassPi ℚ ℚ C₁ 2 :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v₂, hv₂_cls⟩)
  have hth : Real.log 2 ≤ lagariasOdlyzkoClassTheta ℚ ℚ C₁ 2 := by
    rw [lagariasOdlyzkoClassTheta]
    have hsingle := Finset.single_le_sum
      (f := fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Real.log (Ideal.absNorm 𝔭.asIdeal))
      (fun 𝔭 _ ↦ Real.log_nonneg (Nat.one_le_cast.mpr
        (le_trans (by decide : 1 ≤ 2) (lagariasOdlyzko_two_le_absNorm 𝔭)))) hv₂_cls
    rwa [hv₂] at hsingle
  have hc2 : 1 ≤ lagariasOdlyzkoDegOneClassWeight ℚ ℚ C₁ 2 := by
    rw [lagariasOdlyzkoDegOneClassWeight]
    refine Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨v₂, Finset.mem_filter.mpr ⟨?_, hv₂⟩⟩)
    rw [loDeuring_mem_degOneFrobFinset, hv₂]
    exact ⟨by norm_num, Nat.prime_two, hv₂_frob⟩
  have hhi : lagariasOdlyzkoHigherDegClassFinset ℚ ℚ C₁ x = ∅ :=
    Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ by
      have hmem : 𝔭 ∈ loDeuringHigherDegFinset ℚ x := (Finset.mem_filter.mp h𝔭).1
      rw [(loDeuring_rat_trivial_witness x).2.2.1] at hmem
      exact Finset.notMem_empty _ hmem
  have hω₁' : 1116 * loAbelianConductorBound ℚ ≤ ω₁ := by
    rw [loAbelian_conductorBound_rat]
    linarith
  have hsm := lagariasOdlyzko_nonabelian_smoothed_no_exceptional ℚ ℚ loZeta_exceptionalZeros_rat
    hω₁' hm₂ C₁
  rw [lagariasOdlyzko_classDensity_rat, Complex.ofReal_one] at hsm
  exact ⟨lagariasOdlyzko_classDensity_rat C₁, hpi, hth, hc2, hhi, hsm⟩

/-- Non-vacuity witness at `x = e^4` on `ℚ / ℚ` (`\label{prop:lo-cheb-witnesses}`). -/
theorem lagariasOdlyzko_optDelta_rat_witness :
    let C₁ : ConjClasses (ℚ ≃ₐ[ℚ] ℚ) := ConjClasses.mk (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    loMellinOptDelta (Module.finrank ℚ ℚ) (Real.exp 4) = Real.exp (-1) ∧
      ∃ B₀ C₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ C₀ ∧ (∀ t ∈ Set.Icc 2 (Real.sqrt (Real.exp 4)),
          |loMellinTheta (lagariasOdlyzkoDegOneClassWeight ℚ ℚ C₁) t -
              lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)| ≤ B₀ * t) ∧
        (∀ t ∈ Set.Icc (Real.sqrt (Real.exp 4)) (Real.exp 4),
          |loMellinTheta (lagariasOdlyzkoDegOneClassWeight ℚ ℚ C₁) t -
              lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)| ≤
            C₀ * (t * loMellinOptDelta (Module.finrank ℚ ℚ) t)) ∧
        |lagariasOdlyzkoClassPi ℚ ℚ C₁ (Real.exp 4) -
            lagariasOdlyzkoClassDensity ℚ ℚ C₁ * loMellinLi (Real.exp 4)| ≤
          2 * (C₀ * (Real.exp 4 * Real.exp (-1))) / 4 +
            4 * B₀ * Real.sqrt (Real.exp 4) / 4 + Real.sqrt (Real.exp 4) := by
  intro C₁
  have hfin1 : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  have hopt : loMellinOptDelta (Module.finrank ℚ ℚ) (Real.exp 4) = Real.exp (-1) := by
    rw [hfin1, loMellin_optDelta_one_exp_four]
  set c := lagariasOdlyzkoDegOneClassWeight ℚ ℚ C₁
  have hc_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ c n :=
    fun n _ ↦ (lagariasOdlyzko_degOneClassWeight_nonneg_and_le ℚ ℚ C₁ n).1
  set M_th : ℝ := loMellinTheta c (Real.exp 4) + Real.exp 4
  have hM_nn : 0 ≤ M_th := add_nonneg (loMellin_theta_nonneg hc_nn _) (Real.exp_pos 4).le
  have habs_le : ∀ t ∈ Set.Icc (2 : ℝ) (Real.exp 4),
      |loMellinTheta c t - lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)| ≤ M_th := by
    intro t ht
    rw [lagariasOdlyzko_classDensity_rat, one_mul, abs_le]
    have hth_nn : 0 ≤ loMellinTheta c t := loMellin_theta_nonneg hc_nn t
    have hth_le : loMellinTheta c t ≤ loMellinTheta c (Real.exp 4) := loMellin_theta_mono hc_nn ht.2
    exact ⟨by linarith [ht.1, ht.2, show M_th = _ from rfl],
      by linarith [ht.1, ht.2, show M_th = _ from rfl]⟩
  have hsq_ge2 : 2 ≤ Real.sqrt (Real.exp 4) := by
    have he2 : (Real.exp 2) ^ 2 = Real.exp 4 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (h1.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))).trans
      (Real.le_sqrt_of_sq_le he2.le)
  have hsq_le_e4 : Real.sqrt (Real.exp 4) ≤ Real.exp 4 := by
    nlinarith [Real.mul_self_sqrt (Real.exp_pos 4).le]
  set B₀ : ℝ := M_th / 2
  set C₀ : ℝ := M_th / (2 * Real.exp (-1))
  have hB₀_eq : M_th = B₀ * 2 := by
    dsimp only [B₀]
    ring
  have hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt (Real.exp 4)),
      |loMellinTheta c t - lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)| ≤ B₀ * t := fun t ht ↦
    (habs_le t ⟨ht.1, ht.2.trans hsq_le_e4⟩).trans
      (hB₀_eq.trans_le (mul_le_mul_of_nonneg_left ht.1 (by positivity)))
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhigh : ∀ t ∈ Set.Icc (Real.sqrt (Real.exp 4)) (Real.exp 4),
      |loMellinTheta c t - lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)| ≤
        C₀ * (t * loMellinOptDelta (Module.finrank ℚ ℚ) t) := by
    intro t ht
    have ht_ge2 : 2 ≤ t := hsq_ge2.trans ht.1
    have hopt_ge : 2 * Real.exp (-1) ≤ t * loMellinOptDelta (Module.finrank ℚ ℚ) t := by
      rw [hfin1, loMellin_optDelta_def, div_one]
      have hlog_le : Real.log t ≤ 4 := by
        rw [← Real.log_exp 4]
        exact Real.log_le_log (by linarith) ht.2
      have hsq_le : Real.sqrt (Real.log t) ≤ 2 := by
        rw [hsqrt4]
        exact Real.sqrt_le_sqrt hlog_le
      exact mul_le_mul ht_ge2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by linarith)
    calc |loMellinTheta c t - lagariasOdlyzkoClassDensity ℚ ℚ C₁ * (t - 2)|
        ≤ M_th := habs_le t ⟨ht_ge2, ht.2⟩
      _ = C₀ * (2 * Real.exp (-1)) := (div_mul_cancel₀ M_th (by positivity)).symm
      _ ≤ C₀ * (t * loMellinOptDelta (Module.finrank ℚ ℚ) t) :=
          mul_le_mul_of_nonneg_left hopt_ge (by positivity)
  have hbd := lagariasOdlyzko_abs_classPi_sub_li_of_optDelta ℚ ℚ C₁ B₀ C₀ (le_refl (Real.exp 4))
    (by positivity) (by positivity) hlow hhigh
  rw [hopt, Real.log_exp, hfin1, one_mul] at hbd
  exact ⟨hopt, B₀, C₀, by positivity, by positivity, hlow, hhigh, hbd⟩

/-- Gaussian cyclotomic witness (`CyclotomicField 4 ℚ / ℚ`, `\label{prop:lo-cheb-witnesses}`). -/
theorem lagariasOdlyzko_cyclotomicFour_witness :
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 ∧
      (NumberField.discr (CyclotomicField 4 ℚ)).natAbs = 4 ∧
      loAbelianConductorBound (CyclotomicField 4 ℚ) = Real.log 4 + 4 ∧
      (∀ σ : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ,
        lagariasOdlyzkoClassDensity ℚ (CyclotomicField 4 ℚ) (ConjClasses.mk σ) = 1 / 2) ∧
      (lagariasOdlyzkoHigherDegClassFinset (CyclotomicField 4 ℚ) (CyclotomicField 4 ℚ)
        (ConjClasses.mk (AlgEquiv.refl :
          CyclotomicField 4 ℚ ≃ₐ[CyclotomicField 4 ℚ] CyclotomicField 4 ℚ)) 9).Nonempty := by
  obtain ⟨hdeg, hAb, _, _, ⟨𝔓₃, h𝔓₃⟩⟩ := loDeuring_cyclotomic4_witness
  have hdiscr := NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four
  have hcond : loAbelianConductorBound (CyclotomicField 4 ℚ) = Real.log 4 + 4 := by
    rw [loAbelian_conductorBound_def, hdiscr, hdeg]
    push_cast
    ring
  have hdens : ∀ σ : CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ,
      lagariasOdlyzkoClassDensity ℚ (CyclotomicField 4 ℚ) (ConjClasses.mk σ) = 1 / 2 := by
    intro σ
    have _ : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) := hAb
    have _ : IsGalois ℚ (CyclotomicField 4 ℚ) := hAb.toIsGalois
    rw [lagariasOdlyzkoClassDensity, IsGalois.card_aut_eq_finrank ℚ (CyclotomicField 4 ℚ), hdeg]
    have hcar : (ConjClasses.mk σ).carrier = ({σ} : Set _) := Set.ext fun τ ↦ by
      rw [ConjClasses.mem_carrier_iff_mk_eq, loAbelian_conjClasses_mk_eq_iff, Set.mem_singleton_iff]
    rw [hcar, Set.ncard_singleton]
    norm_num
  obtain ⟨hle9, hnot_p⟩ := loDeuring_mem_higherDegFinset.mp h𝔓₃
  exact ⟨hdeg, hdiscr, hcond, hdens, ⟨𝔓₃, lagariasOdlyzko_mem_higherDegClassFinset.mpr
    ⟨hle9, hnot_p, NumberField.Chebotarev.mem_frobeniusPrimeSet_self 𝔓₃ _⟩⟩⟩

/-- Non-abelian `S₃` class densities and Deuring sharpness (`\label{prop:lo-cheb-witnesses}`). -/
theorem lagariasOdlyzko_s3_class_densities_and_deuring_sharpness :
    let d := fun g : Equiv.Perm (Fin 3) ↦
      ((ConjClasses.mk g).carrier.toFinset.card : ℝ) / (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)
    d 1 = 1 / 6 ∧ d loDeuringS3Swap = 1 / 2 ∧ d loDeuringS3Cycle = 1 / 3 ∧
      d 1 + d loDeuringS3Swap + d loDeuringS3Cycle = 1 ∧
      loDeuringFiberMult (1 : Equiv.Perm (Fin 3)) = 6 ∧ ∑ χ : Equiv.Perm (Fin 3) →* ℂˣ,
        (((χ 1)⁻¹ : ℂˣ) : ℂ) * ((χ loDeuringS3Cycle : ℂˣ) : ℂ) ≠ 0 := by
  intro d
  have hd1 : d 1 = 1 / 6 := loDeuring_s3One_invariants.2.2.2.2.2
  have hd2 : d loDeuringS3Swap = 1 / 2 := loDeuring_s3Swap_invariants.2.2.2.2.2
  have hd3 : d loDeuringS3Cycle = 1 / 3 := loDeuring_s3Cycle_invariants.2.2.2.2.2
  refine ⟨hd1, hd2, hd3, ?_, loDeuring_s3One_invariants.2.2.2.1,
    loDeuring_sharpness_s3_char_orthogonality_fails.2⟩
  rw [hd1, hd2, hd3]
  norm_num

/-- Sharpness of subtracting `loMellinLiPow` and `pairKernel` (`\label{thm:lo-cheb-sharpness}`). -/
theorem lagariasOdlyzko_sharpness_liPow_term {x ω₁ : ℝ} (hx : 2 < x) (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    (∃ β₀ : ℝ, 0 < β₀ ∧ β₀ < 1 ∧ (3 / 4 : ℝ) * loMellinLi x < loMellinLiPow β₀ x) ∧
      ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧ 3 / 4 < (pairKernel ω₁ 4 4 m₂ (β₁ : ℂ)).re := by
  refine ⟨?_, loAbelian_exists_pairKernel_re_gt_three_quarters hω₁ m₂⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set β₀ : ℝ := max (1 / 2 : ℝ) (1 - 1 / (5 * Real.log x))
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ₀_lt1 : β₀ < 1 := max_lt (by norm_num) (sub_lt_self 1 (by positivity))
  have hβ₀_ge : 1 - 1 / (5 * Real.log x) ≤ β₀ := le_max_right _ _
  have hx_rpow_ge : (4 / 5 : ℝ) ≤ x ^ (β₀ - 1) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (show -(1 / (5 * Real.log x)) ≤ β₀ - 1 by linarith)
      hlogx_pos.le
    have h3 : Real.log x * -(1 / (5 * Real.log x)) = -(1 / 5 : ℝ) := by
      calc Real.log x * -(1 / (5 * Real.log x))
          = -((1 / 5 : ℝ) * (Real.log x / Real.log x)) := by ring
        _ = -(1 / 5 : ℝ) := by rw [div_self hlogx_pos.ne', mul_one]
    rw [h3] at h2
    exact (by linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))] : (4 / 5 : ℝ) ≤
      Real.exp (-(1 / 5 : ℝ))).trans (Real.exp_le_exp.mpr h2)
  have hli_le : (4 / 5 : ℝ) * loMellinLi x ≤ loMellinLiPow β₀ x := by
    rw [loMellin_li_def, loMellin_liPow_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx.le
      ((loMellin_intervalIntegrable_inv_log_two hx.le).const_mul (4 / 5))
      (loMellin_intervalIntegrable_rpow_div_log β₀ (by norm_num) (by linarith)) fun t ht ↦ ?_
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    calc (4 / 5 : ℝ) * (Real.log t)⁻¹ = (4 / 5 : ℝ) / Real.log t := by ring
      _ ≤ x ^ (β₀ - 1) / Real.log t := div_le_div_of_nonneg_right hx_rpow_ge hlog_pos.le
      _ ≤ t ^ (β₀ - 1) / Real.log t := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)) hlog_pos.le
  exact ⟨β₀, hβ₀_pos, hβ₀_lt1, by linarith [loMellin_li_pos hx]⟩

/-- Second-order sharpness of `loMellinLi x` vs. `x / log x` (`\label{thm:lo-cheb-sharpness}`). -/
theorem lagariasOdlyzko_sharpness_li_vs_div_log {x δ : ℝ} (hx : Real.exp 3 ≤ x) (hδ : 0 < δ) :
    0 < δ * (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ∧
      δ * (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ≤ |δ * loMellinLi x - δ * (x / Real.log x)| := by
  obtain ⟨hpos, hle⟩ := loMellin_li_sub_div_log_ge hx
  rw [show δ * (x - 2 * Real.exp 2) / (Real.log x) ^ 2 =
      δ * ((x - 2 * Real.exp 2) / (Real.log x) ^ 2) by ring,
    show |δ * loMellinLi x - δ * (x / Real.log x)| =
      δ * |loMellinLi x - x / Real.log x| by rw [← mul_sub, abs_mul, abs_of_pos hδ] ]
  exact ⟨mul_pos hδ hpos, mul_le_mul_of_nonneg_left hle hδ.le⟩

/-- Sharpness of vertical smoothing order `m₁ ≥ 2` (`\label{thm:lo-cheb-sharpness}`). -/
theorem lagariasOdlyzko_sharpness_smoothing_order {ω : ℝ} (hω : 0 < ω) (m₁ : ℕ) :
    ¬ Summable (fun n : ℕ ↦ ‖mellinBox ω (((Real.pi * (2 * (n : ℝ) + 1) / ω : ℝ) : ℂ) * I)‖) ∧
      ((Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ m₁) ↔ 2 ≤ m₁) ∧
        (2 ≤ m₁ → ∀ {ω₁ ω₂ : ℝ}, 0 < ω₁ → 0 < ω₂ → ∀ (m₂ : ℕ) (σ : ℝ),
          Integrable (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I)))) :=
  ⟨loZeta_not_summable_mellinBox_order_one hω, loZeta_summable_vertical_iff_two_le m₁⟩

/-- **Stark–Lagarias–Odlyzko Quadratic-Free Galois Exceptional-Zero Vanishing**
(`\label{thm:lo-cheb-stark-odd-galois}`): if a Galois extension `L / ℚ` has no quadratic
intermediate field, then `loZetaExceptionalZeros L = ∅`, `starkExceptionalOptimalZeros L = ∅`,
and `starkExceptionalZeros L = ∅`. -/
theorem lagariasOdlyzko_quadraticFree_galois_exceptionalZeros_empty
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hno : ∀ F : IntermediateField ℚ L, Module.finrank ℚ F ≠ 2) :
    loZetaExceptionalZeros L = ∅ ∧
      starkExceptionalOptimalZeros L = ∅ ∧
      starkExceptionalZeros L = ∅ := by
  obtain ⟨_, hzf_std, hopt_emp, hstd_emp⟩ := starkExceptional_quadraticFree_galois_zero_free L hno
  refine ⟨Finset.eq_empty_of_forall_notMem fun ρ hρ ↦ ?_, hopt_emp, hstd_emp⟩
  obtain ⟨him, hβ0, hβ1, _⟩ := loZeta_exceptionalZeros_properties L hρ
  obtain ⟨hm, hre, _⟩ := loZeta_mem_exceptionalZeros_iff.mp hρ
  set β : ℝ := ρ.re
  have hρ_eq : ρ = (β : ℂ) := Complex.ext rfl him
  rw [hρ_eq] at hm
  have hζ : NumberField.Hecke.dedekindZetaCont L (β : ℂ) = 0 :=
    (starkBrauer_real_zero_iff_heckeZeroMult L hβ0 hβ1).mpr hm
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
  · have hinj : Function.Injective (algebraMap ℚ L) := (algebraMap ℚ L).injective
    have hbij : Function.Bijective (algebraMap ℚ L) := ⟨hinj, by
      change Function.Surjective (Algebra.linearMap ℚ L)
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hinj).trans (by rw [Module.finrank_self, ← h1]))⟩
    let e : ℚ ≃ₐ[ℚ] L := AlgEquiv.ofBijective (Algebra.ofId ℚ L) hbij
    have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
    have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
    have hrat0 : NumberField.Hecke.dedekindZetaCont ℚ (β : ℂ) = 0 := by
      rw [NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hβ_re hβne1]
      exact hζ
    exact NumberField.BrauerSiegel.dedekindZetaCont_rat_ne_zero_of_Ioo hβ0 hβ1 hrat0
  · have hlog1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
      one_lt_log_natAbs_discr_of_one_lt_finrank hgt1
    have hL0_ge := loZeta_logConductorHeight_zero_ge L
    have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    have hgap : 1 - β ≤ 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
      hre.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hmem : β ∈ Set.Ico (starkExceptionalThreshold L) 1 := by
      rw [starkExceptional_threshold_def]
      exact ⟨by linarith, hβ1⟩
    exact hzf_std β hmem hζ

/-- **Odd-Degree Galois Stark–Lagarias–Odlyzko Synthesis**
(`\label{thm:lo-cheb-stark-odd-galois}`): for every odd-degree Galois number field `L / ℚ`,
`loZetaExceptionalZeros L = ∅`, the smoothed degree-1 prime sum satisfies `(3 / 4 : ℝ) ≤
(loZetaDegOneSmoothedSum L ω₁ m₂).re` and yields a split prime in `[exp X, exp(2X)]` already at
linear scale `m₂ ≥ 120000 * H`, `ω₁ ≥ 2232 * H + m₂` (without exponential Siegel penalty), and
whenever `1 < [L : ℚ]`, `exp(-1863) / log |d_L| ≤ dedekindZeta_residue L`. -/
theorem lagariasOdlyzko_odd_galois_stark_synthesis
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hodd : Odd (Module.finrank ℚ L)) (ω₁ : ℝ) (m₂ : ℕ)
    (hm₂ : 120000 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) ≤
      (m₂ : ℝ))
    (hω₁ : 2232 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) +
      (m₂ : ℝ) ≤ ω₁) :
    let H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    loZetaExceptionalZeros L = ∅ ∧
      starkExceptionalOptimalZeros L = ∅ ∧
      ‖loZetaDegOneSmoothedSum L ω₁ m₂ - 1‖ ≤ 15 * Real.exp (-(m₂ : ℝ) / (20000 * H)) ∧
      (3 / 4 : ℝ) ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re ∧
      (∃ 𝔓 : HeightOneSpectrum (𝓞 L),
        (Ideal.absNorm 𝔓.asIdeal).Prime ∧
          Real.exp X ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧
          (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ Real.exp (2 * X)) ∧
      (1 < Module.finrank ℚ L →
        Real.exp (-1863) / Real.log ((NumberField.discr L).natAbs : ℝ) ≤
          dedekindZeta_residue L) := by
  intro H X
  obtain ⟨hemp, hopt_emp, _⟩ := lagariasOdlyzko_quadraticFree_galois_exceptionalZeros_empty L
    (starkQuad_no_quadratic_subfield_of_odd_finrank hodd)
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hd0 : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have hH1 : 1 ≤ H := by linarith
  have hm₂_ge1 : 1 ≤ m₂ := by exact_mod_cast (show (1 : ℝ) ≤ (m₂ : ℝ) by linarith)
  have hω₁_pos : 0 < ω₁ := by linarith [Nat.cast_nonneg (α := ℝ) m₂]
  have herr := loZeta_isolatedExplicitFormula_expDecay L ω₁ m₂ hω₁ hm₂_ge1
  rw [hemp, Finset.sum_empty, sub_zero] at herr
  have herr_q : 15 * Real.exp (-(m₂ : ℝ) / (20000 * H)) ≤ 1 / 4 := by
    have hdiv : (6 : ℝ) ≤ (m₂ : ℝ) / (20000 * H) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h6 : Real.exp (-(m₂ : ℝ) / (20000 * H)) ≤ Real.exp (-6 : ℝ) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (by linarith)
    have hp : (2 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
      rw [Real.exp_neg]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 64) hp]
    linarith
  have hre_ge : (3 / 4 : ℝ) ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re := by
    have hd : |(loZetaDegOneSmoothedSum L ω₁ m₂).re - 1| ≤ 1 / 4 := by
      rw [show (1 : ℝ) = (1 : ℂ).re from rfl, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (herr.trans herr_q)
    linarith [abs_le.mp hd]
  refine ⟨hemp, hopt_emp, herr, hre_ge,
    loZeta_exists_degOne_prime_of_re_pos L hω₁_pos m₂ (by linarith), fun hgt1 ↦ ?_⟩
  have hres := starkExceptional_odd_galois_residue_lower L hgt1 hodd
  exact hres.1.trans hres.2

end WitnessesAndSharpness

end

end

end NumberField.StarkLagarias
