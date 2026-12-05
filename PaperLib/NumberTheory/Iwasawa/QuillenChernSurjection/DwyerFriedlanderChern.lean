module

public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.TameKernelLocalization
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ProjectiveGaloisSymbol
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.RestrictedRamificationKummer
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.SymbolSynthesis
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.FieldTheory.Finite.Basic

/-!
# Tate's Galois Symbol, Dwyer–Friedlander Étale Chern Characters, and Tame Kummer Compatibility

Following J. Tate (*Invent. Math.* **36** (1976), 257–274), C. Soulé (*Invent. Math.* **55**
(1979), 251–295), and W. G. Dwyer and E. M. Friedlander (*Trans. Amer. Math. Soc.* **292** (1985),
247–280), this module establishes on canonical algebraic $K_2$, continuous Galois cohomology,
nonarchimedean local field, and restricted Kummer Selmer carriers under standard Lean axioms alone:

1. **Mod-$m$ Galois Symbol and Dwyer–Friedlander Divided Chern Character on `AlgebraicK2 F`**:
   transporting `ProjectiveGaloisSymbol.galoisSymbol` across Matsumoto's field isomorphism yields
   the unmodded and mod-$m$ Galois symbols `algebraicK2GaloisSymbolUnmod` and
   `algebraicK2ModGaloisSymbol` on `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` and
   `QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))`, compatible across
   multiplicative
   divisibility levels $m \mid \ell$, together with the Dwyer–Friedlander weight-$2$ Chern map
   `dwyerFriedlanderWeightTwoChernMod` (`souleChernMap 2 = -id`), exact kernel/range/bijectivity
   equivalence, and the odd-prime (`p ≠ 2`) vs dyadic (`p = 2`) weight-$3$ invertibility dichotomy.
2. **Prime-Above-$p$ Ramification Locus `primesAbovePrimeSet F p` and Residue Characteristic**:
   for every number field $F$ and prime $p$, a height-one prime $v$ of $\mathcal{O}_F$
   belongs to $S_p = \{v \mid (p : \mathcal{O}_F) \in \mathfrak{p}_v\}$ if and only if
   $\mathrm{ringChar}(\mathcal{O}_F / \mathfrak{p}_v) = p$; $S_p$ is finite; for all $v \notin S_p$
   we have $\mathrm{ringChar}(\mathcal{O}_F / \mathfrak{p}_v) \neq p$, whereas for every $v \in S_p$
   the residue unit order $\#(\mathcal{O}_F / \mathfrak{p}_v)^\times = p^{f_v} - 1$ is coprime to
   $p^m$ for all $m \in \mathbb{N}$.
3. **Local Tame–Galois Symbol Compatibility and Kummer Ramification Bijection Away from $p$**:
   over any nonarchimedean local field $K$ with $\mathrm{ringChar}(\mathcal{K}[K]) \neq p$ and
   `HasEnoughRootsOfUnity K (p ^ m)`, the local tame boundary modulo $p^m$ on
   `QuotSMulTop (p ^ m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K))` intertwines with
   the local
   norm-residue Galois symbol via the canonical Kummer residue isomorphism
   `localTameKummerBoundaryEquiv : Additive (𝓀[K]ˣ ⧸ (𝓀[K]ˣ)^{p^m}) ≃+ Additive (μ_{p^m}(K))` of
   exact cardinality $p^m$.
4. **Global Restricted Kummer Ramification for Odd Primes, Ground Producers, and Wild Sharpness**:
   restricted $S_p$-ramified Kummer short exact sequence and finiteness over number fields,
   annihilation of the order-$2$ Steinberg class $\{-1, -1\}$ in $K_2(F)/p^m$ for odd primes $p$,
   explicit $S_p$-Selmer isomorphism over $\mathbb{Q}$, concrete $3$-adic local producer on
   `ℚ_[3]`, and wild $2$-adic non-tame sharpness on `ℚ_[2]`.

## Main declarations

* `Iwasawa.QuillenChernSurjection.algebraicK2GaloisSymbolUnmod`,
  `Iwasawa.QuillenChernSurjection.algebraicK2ModEquivChromatic`,
  `Iwasawa.QuillenChernSurjection.algebraicK2ModTransition`,
  `Iwasawa.QuillenChernSurjection.algebraicK2ModGaloisSymbol`,
  `Iwasawa.QuillenChernSurjection.cohomTransition_algebraicK2ModGaloisSymbol`,
  `Iwasawa.QuillenChernSurjection.dwyerFriedlanderWeightTwoChernMod`,
  `Iwasawa.QuillenChernSurjection.oddPrime_souleChernFactor_three_isUnit_and_dyadic_zero`.
* `Iwasawa.QuillenChernSurjection.primesAbovePrimeSet`,
  `Iwasawa.QuillenChernSurjection.finite_primesAbovePrimeSet`,
  `Iwasawa.QuillenChernSurjection.ringChar_quotient_eq_prime_iff_mem_primesAbovePrimeSet`,
  `Iwasawa.QuillenChernSurjection.coprime_card_residueUnits_primePow_of_mem_primesAbovePrimeSet`.
* `Iwasawa.QuillenChernSurjection.algebraicK2EquivMilnorK2`,
  `Iwasawa.QuillenChernSurjection.algebraicK2ModEquivMilnorK2Mod`,
  `Iwasawa.QuillenChernSurjection.localAlgebraicK2TameMod`,
  `Iwasawa.QuillenChernSurjection.localAlgebraicK2NormResidueHom`,
  `Iwasawa.QuillenChernSurjection.localTameKummerBoundaryEquiv`,
  `Iwasawa.QuillenChernSurjection.localTameKummerBoundaryEquiv_comp_tameMod`.
* `Iwasawa.QuillenChernSurjection.restrictedKummer_primesAbovePrimeSet_shortExact_and_finite`,
  `Iwasawa.QuillenChernSurjection.oddPrime_neg_one_symbol_mod_eq_zero`,
  `Iwasawa.QuillenChernSurjection.padicThreeLocalK2ModProducer`,
  `Iwasawa.QuillenChernSurjection.padicTwo_not_exists_tame_factorization_algebraicK2`.
-/

public section

open PaperLib.Algebra.KTheory
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open TauCeti.ContCohomology IsLocalRing ValuativeRel
open PaperLib PaperLib.Algebra.KTheory PaperLib.TateGaloisSymbol PaperLib.Iwasawa
open PaperLib.Iwasawa.RestrictedRamificationKummer
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg
namespace PaperLib.NumberTheory.Iwasawa.ChernCokernel.DwyerFriedlander

universe u' v'

/-- The signed Soulé factorial scalar `(-1)^(i - 1) * (i - 1)!` relating Soulé's weight-`i`
integral étale Chern class `c_{i, k}` to the divided Chern character `ch_{i, k}`. -/
@[expose]
def souleChernFactor (i : ℕ) : ℤ := (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ)

/-- Definitional unfolding of `souleChernFactor`. -/
lemma souleChernFactor_def (i : ℕ) :
    souleChernFactor i = (-1 : ℤ) ^ (i - 1) * ((i - 1).factorial : ℤ) := rfl

@[simp] theorem souleChernFactor_one : souleChernFactor 1 = 1 := rfl

@[simp] theorem souleChernFactor_two : souleChernFactor 2 = -1 := rfl

@[simp] theorem souleChernFactor_three : souleChernFactor 3 = 2 := rfl

/-- Weight-`i` Soulé integral Chern homomorphism `souleChernFactor i • ch`. -/
@[expose]
def souleChernMap {K : Type u'} {M : Type v'} [AddCommMonoid K] [AddCommGroup M]
    (i : ℕ) (ch : K →+ M) : K →+ M := souleChernFactor i • ch

/-- Pointwise evaluation of `souleChernMap i ch`. -/
theorem souleChernMap_apply {K : Type u'} {M : Type v'} [AddCommMonoid K] [AddCommGroup M]
    (i : ℕ) (ch : K →+ M) (x : K) :
    souleChernMap i ch x = souleChernFactor i • ch x := rfl

private lemma prime_dvd_factorial_iff {p m : ℕ} (hp : p.Prime) : p ∣ m.factorial ↔ p ≤ m := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.le_zero_eq]
    exact ⟨fun h ↦ absurd (Nat.le_of_dvd Nat.one_pos h) (not_le_of_gt hp.one_lt),
      fun h ↦ absurd h hp.ne_zero⟩
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    refine ⟨?_, fun hle ↦ ?_⟩
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos m) h
      · exact Nat.le_succ_of_le h
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl dvd_rfl
      · exact Or.inr (Nat.le_of_lt_succ hlt)

/-- For every prime `p` and weight `i ≤ p`, `(i - 1)!` is coprime to `p`. -/
theorem coprime_pred_factorial_prime {p i : ℕ} (hp : p.Prime) (hi : i ≤ p) :
    Nat.Coprime (i - 1).factorial p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, prime_dvd_factorial_iff hp]
  have hp_pos : 0 < p := hp.pos
  omega

/-- For every prime `p`, level `n : ℕ`, and weight `i ≤ p`, `(i - 1)!` is coprime to `p ^ n`. -/
theorem coprime_pred_factorial_prime_pow {p n i : ℕ} (hp : p.Prime) (hi : i ≤ p) :
    Nat.Coprime (i - 1).factorial (p ^ n) :=
  (coprime_pred_factorial_prime hp hi).pow_right n

/-- Integer coprimality of `souleChernFactor i` with `p ^ n` whenever `i ≤ p`. -/
theorem isCoprime_souleChernFactor_prime_pow {p n i : ℕ} (hp : p.Prime) (hi : i ≤ p) :
    IsCoprime (souleChernFactor i) ((p ^ n : ℕ) : ℤ) := by
  rw [souleChernFactor_def]
  exact IsCoprime.mul_left isCoprime_one_left.neg_left.pow_left
    (coprime_pred_factorial_prime_pow hp hi).isCoprime

/-- Explicit unit in `(ZMod (p ^ n))ˣ` lifting `(souleChernFactor i : ZMod (p ^ n))` (`i ≤ p`). -/
@[expose]
def souleChernUnitZMod {p : ℕ} (hp : p.Prime) (n : ℕ) {i : ℕ} (hi : i ≤ p) : (ZMod (p ^ n))ˣ :=
  (-1 : (ZMod (p ^ n))ˣ) ^ (i - 1) *
    ZMod.unitOfCoprime (i - 1).factorial (coprime_pred_factorial_prime_pow hp hi)

/-- Coercion of `souleChernUnitZMod` equals `(souleChernFactor i : ZMod (p ^ n))`. -/
theorem val_souleChernUnitZMod {p : ℕ} (hp : p.Prime) (n : ℕ) {i : ℕ} (hi : i ≤ p) :
    ((souleChernUnitZMod hp n hi : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
      (souleChernFactor i : ZMod (p ^ n)) := by
  simp only [souleChernUnitZMod, souleChernFactor_def, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- For prime `p`, level `n`, and `i ≤ p`, `(souleChernFactor i : ZMod (p ^ n))` is a unit. -/
theorem isUnit_souleChernFactor_zmod {p n i : ℕ} (hp : p.Prime) (hi : i ≤ p) :
    IsUnit (souleChernFactor i : ZMod (p ^ n)) := by
  rw [← val_souleChernUnitZMod hp n hi]
  exact Units.isUnit _

/-- For `i ≤ p`, the `p`-adic norm of `(souleChernFactor i : ℤ_[p])` equals `1`. -/
theorem norm_souleChernFactor_padicInt {p i : ℕ} [hp : Fact p.Prime] (hi : i ≤ p) :
    ‖(souleChernFactor i : ℤ_[p])‖ = 1 := by
  rw [PadicInt.norm_intCast_eq_one_iff]
  simpa using isCoprime_souleChernFactor_prime_pow hp.out (n := 1) hi

/-- Explicit `p`-adic integer unit in `ℤ_[p]ˣ` representing `souleChernFactor i` for `i ≤ p`. -/
@[expose]
noncomputable def souleChernUnitPadicInt (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i ≤ p) :
    ℤ_[p]ˣ where
  val := (souleChernFactor i : ℤ_[p])
  inv := (souleChernFactor i : ℤ_[p]).inv
  val_inv := PadicInt.mul_inv (norm_souleChernFactor_padicInt hi)
  inv_val := PadicInt.inv_mul (norm_souleChernFactor_padicInt hi)

/-- For `i ≤ p`, `(souleChernFactor i : ℤ_[p])` is a unit in `ℤ_[p]`. -/
theorem isUnit_souleChernFactor_padicInt {p i : ℕ} [Fact p.Prime] (hi : i ≤ p) :
    IsUnit (souleChernFactor i : ℤ_[p]) := (souleChernUnitPadicInt p hi).isUnit

end PaperLib.NumberTheory.Iwasawa.ChernCokernel.DwyerFriedlander

open PaperLib.NumberTheory.Iwasawa.ChernCokernel
open PaperLib.NumberTheory.Iwasawa.ChernCokernel.DwyerFriedlander
open PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped NumberField Pointwise TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection

universe u v

/-! ### 1. Mod-$m$ Galois Symbol and Dwyer–Friedlander Weight-$2$ Chern Character -/

section GaloisSymbolAndDwyerFriedlander

/-- Scoped locally compact topology instance on `AbsoluteGaloisGroup F`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instLocallyCompactAbsoluteGaloisGroup (F : Type u) [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup F

/-- Scoped additive group instance on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instAddCommGroupKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    AddCommGroup (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.instAddCommGroupKummerTensorSquare F m

/-- Scoped `ZMod m`-module instance on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instModuleZModKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    Module (ZMod m) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.instModuleZModKummerTensorSquare F m

/-- Scoped discrete topology instance on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instTopologicalSpaceKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    TopologicalSpace (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.instTopologicalSpaceKummerTensorSquare F m

/-- Scoped `DiscreteTopology` witness on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instDiscreteTopologyKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    DiscreteTopology (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.discreteTopology_kummerTensorSquare F m

/-- Scoped diagonal Galois action on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instDistribMulActionKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    DistribMulAction (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.instDistribMulActionKummerTensorSquare F m

/-- Scoped scalar-commutativity instance on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instSMulCommClassKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    SMulCommClass (ZMod m) (AbsoluteGaloisGroup F)
      (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.smulCommClass_zmod_galois_kummerTensorSquare F m

/-- Scoped continuous Galois action instance on `ProjectiveGaloisSymbol.KummerTensorSquare F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instContinuousSMulKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  ProjectiveGaloisSymbol.continuousSMul_kummerTensorSquare F m

/-- Scoped `ZMod m`-module instance on `H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instModuleZModH2KummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    Module (ZMod m)
      (H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m)) :=
  ProjectiveGaloisSymbol.instModuleZModCohomKummerTensorSquare F m

/-- Scoped `ZMod m`-module instance on `TateCupSteinberg.MuTensorTwo F m`
(`\label{def:qcs-dfc-galois-symbol}`). -/
scoped instance instModuleZModMuTensorTwo (F : Type u) [Field F] (m : ℕ) :
    Module (ZMod m) (TateCupSteinberg.MuTensorTwo F m) :=
  TateCupSteinberg.instModuleZModMuTensorTwo F m

/-- Unmodded continuous Galois–Tate symbol
$h_{F, m}^{\mathrm{unmod}} : \mathrm{Additive}(K_2(F)) \to H^2_{\mathrm{cont}}(G_F,
\mu_m^{\otimes 2})$ for $(m : F) \in F^\times$ (`\label{def:qcs-dfc-galois-symbol}`). -/
@[expose]
def algebraicK2GaloisSymbolUnmod (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  (ProjectiveGaloisSymbol.galoisSymbolUnmod F m hm).comp
    (algebraicK2FieldAddEquivChromaticMilnor F).toAddMonoidHom

/-- Evaluation of `algebraicK2GaloisSymbolUnmod` on a Steinberg symbol `milnorSym a b`
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2GaloisSymbolUnmod_milnorSym (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    algebraicK2GaloisSymbolUnmod F m hm (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      ProjectiveGaloisSymbol.kummerCupSymbol F m hm a b := by
  change ProjectiveGaloisSymbol.galoisSymbolUnmod F m hm
    (algebraicK2FieldAddEquivChromaticMilnor F
      (Additive.ofMul (Algebra.KTheory.milnorSym a b))) = _
  rw [algebraicK2FieldAddEquivChromaticMilnor_milnorSym,
    ProjectiveGaloisSymbol.galoisSymbolUnmod_symbol₂]

/-- Canonical mod-$m$ quotient equivalence identifying `QuotSMulTop (m : ℤ)` of
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)` with `QuotSMulTop (m : ℤ)
(MilnorKTheory.MilnorKGroup F 2)`
(`\label{def:qcs-dfc-galois-symbol}`). -/
@[expose]
def algebraicK2ModEquivChromatic (F : Type u) [Field F] (m : ℕ) :
    QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) ≃+
      QuotSMulTop (m : ℤ) (MilnorKTheory.MilnorKGroup F 2) :=
  let e : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃ₗ[ℤ] MilnorKTheory.MilnorKGroup F 2 :=
    { algebraicK2FieldAddEquivChromaticMilnor F with
      map_smul' := fun n x ↦ map_zsmul (algebraicK2FieldAddEquivChromaticMilnor F) n x }
  (Submodule.Quotient.equiv
    ((m : ℤ) • (⊤ : Submodule ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))))
    ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKTheory.MilnorKGroup F 2)))
    e
    (by
      ext y
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨x, ⟨a, _, rfl⟩, rfl⟩
        exact ⟨e a, Submodule.mem_top, (map_zsmul e (m : ℤ) a).symm⟩
      · rintro ⟨b, _, rfl⟩
        exact ⟨(m : ℤ) • e.symm b, ⟨e.symm b, Submodule.mem_top, rfl⟩,
          (map_zsmul e (m : ℤ) (e.symm b)).trans
            (congrArg ((m : ℤ) • ·) (e.apply_symm_apply b))⟩)).toAddEquiv

/-- Evaluation of `algebraicK2ModEquivChromatic F m` on a quotient class
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2ModEquivChromatic_mk (F : Type u) [Field F] (m : ℕ)
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2ModEquivChromatic F m (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (algebraicK2FieldAddEquivChromaticMilnor F z) :=
  rfl

/-- Inverse evaluation of `algebraicK2ModEquivChromatic F m` on a quotient class
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2ModEquivChromatic_symm_mk (F : Type u) [Field F] (m : ℕ)
    (w : MilnorKTheory.MilnorKGroup F 2) :
    (algebraicK2ModEquivChromatic F m).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ((algebraicK2FieldAddEquivChromaticMilnor F).symm w) :=
  rfl

/-- Level-reduction homomorphism $K_2(F) / \ell \to K_2(F) / m$ for $m \mid \ell$
(`\label{def:qcs-dfc-galois-symbol}`). -/
@[expose]
def algebraicK2ModTransition (F : Type u) [Field F] {m ℓ : ℕ} (hd : m ∣ ℓ) :
    QuotSMulTop (ℓ : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) →+
      QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
  (Submodule.mapQ
    ((ℓ : ℤ) • (⊤ : Submodule ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))))
    ((m : ℤ) • (⊤ : Submodule ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))))
    LinearMap.id
    (by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨k, rfl⟩ := hd
      refine ⟨(k : ℤ) • x, trivial, ?_⟩
      simp only [DistribSMul.toLinearMap_apply, LinearMap.id_apply, Nat.cast_mul]
      rw [← mul_smul, mul_comm])).toAddMonoidHom

/-- Evaluation of `algebraicK2ModTransition F hd` on a quotient representative
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2ModTransition_mk (F : Type u) [Field F] {m ℓ : ℕ} (hd : m ∣ ℓ)
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2ModTransition F hd (Submodule.Quotient.mk z) = Submodule.Quotient.mk z :=
  rfl

/-- **Mod-$m$ Tate Galois Symbol on `PaperLib.Algebra.KTheory.AlgebraicK2 F`**:
$h_{F, m} : K_2(F)/m \to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ for $(m : F) \in F^\times$
(`\label{def:qcs-dfc-galois-symbol}`). -/
@[expose]
def algebraicK2ModGaloisSymbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) →+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  (ProjectiveGaloisSymbol.galoisSymbol F m hm).comp
    (algebraicK2ModEquivChromatic F m).toAddMonoidHom

/-- Evaluation of `algebraicK2ModGaloisSymbol` on `Submodule.Quotient.mk z`
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2ModGaloisSymbol_mk (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :
    algebraicK2ModGaloisSymbol F m hm (Submodule.Quotient.mk z) =
      algebraicK2GaloisSymbolUnmod F m hm z := by
  change ProjectiveGaloisSymbol.galoisSymbol F m hm
    (algebraicK2ModEquivChromatic F m (Submodule.Quotient.mk z)) =
    algebraicK2GaloisSymbolUnmod F m hm z
  rw [algebraicK2ModEquivChromatic_mk, ProjectiveGaloisSymbol.galoisSymbol_mk]
  rfl

/-- Evaluation of `algebraicK2ModGaloisSymbol` on a Steinberg symbol class
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
@[scoped simp]
theorem algebraicK2ModGaloisSymbol_mk_milnorSym (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (a b : Fˣ) :
    algebraicK2ModGaloisSymbol F m hm
        (Submodule.Quotient.mk (Additive.ofMul (Algebra.KTheory.milnorSym a b))) =
      ProjectiveGaloisSymbol.kummerCupSymbol F m hm a b := by
  rw [algebraicK2ModGaloisSymbol_mk, algebraicK2GaloisSymbolUnmod_milnorSym]

/-- **Multiplicative Tower Compatibility of `algebraicK2ModGaloisSymbol`**: for $m \mid \ell$ and
$(\ell : F) \in F^\times$, `cohomTransition` intertwines the mod-$\ell$ and mod-$m$ Galois symbols
(`\label{thm:qcs-dfc-galois-symbol-props}`). -/
theorem cohomTransition_algebraicK2ModGaloisSymbol (F : Type u) [Field F] {m ℓ : ℕ}
    (hd : m ∣ ℓ) (hℓ : IsUnit (ℓ : F))
    (q : QuotSMulTop (ℓ : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))) :
    ProjectiveGaloisSymbol.cohomTransition F hd (algebraicK2ModGaloisSymbol F ℓ hℓ q) =
      algebraicK2ModGaloisSymbol F m (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hℓ)
        (algebraicK2ModTransition F hd q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [algebraicK2ModTransition_mk, algebraicK2ModGaloisSymbol_mk, algebraicK2ModGaloisSymbol_mk]
  exact ProjectiveGaloisSymbol.cohomTransition_galoisSymbolUnmod F hd hℓ
    (algebraicK2FieldAddEquivChromaticMilnor F z)

/-- **Dwyer–Friedlander Weight-$2$ Étale Chern Homomorphism** on $K_2(F)/m$, obtained by scaling
`algebraicK2ModGaloisSymbol` by Soulé's weight-$2$ factor `souleChernFactor 2 = -1`
(`\label{def:qcs-dfc-dwyer-friedlander}`). -/
@[expose]
def dwyerFriedlanderWeightTwoChernMod (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F)) :
    QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) →+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  DwyerFriedlander.souleChernMap 2 (algebraicK2ModGaloisSymbol F m hm)

/-- Pointwise identity `dwyerFriedlanderWeightTwoChernMod = - algebraicK2ModGaloisSymbol`
(`\label{thm:qcs-dfc-dwyer-friedlander}`). -/
@[scoped simp]
theorem dwyerFriedlanderWeightTwoChernMod_apply (F : Type u) [Field F] (m : ℕ)
    (hm : IsUnit (m : F)) (q : QuotSMulTop (m : ℤ) (Additive (AlgebraicK2 F))) :
    dwyerFriedlanderWeightTwoChernMod F m hm q = -algebraicK2ModGaloisSymbol F m hm q := by
  change DwyerFriedlander.souleChernMap 2 (algebraicK2ModGaloisSymbol F m hm) q = _
  rw [DwyerFriedlander.souleChernMap_apply, DwyerFriedlander.souleChernFactor_two,
    neg_one_smul]

/-- `dwyerFriedlanderWeightTwoChernMod` and `algebraicK2ModGaloisSymbol` have identical kernels,
identical ranges, equivalent surjectivity, and equivalent bijectivity
(`\label{thm:qcs-dfc-dwyer-friedlander}`). -/
theorem ker_range_bijective_dwyerFriedlanderWeightTwoChernMod (F : Type u) [Field F]
    (m : ℕ) (hm : IsUnit (m : F)) :
    (dwyerFriedlanderWeightTwoChernMod F m hm).ker = (algebraicK2ModGaloisSymbol F m hm).ker ∧
      (dwyerFriedlanderWeightTwoChernMod F m hm).range =
        (algebraicK2ModGaloisSymbol F m hm).range ∧
      (Function.Surjective (dwyerFriedlanderWeightTwoChernMod F m hm) ↔
        Function.Surjective (algebraicK2ModGaloisSymbol F m hm)) ∧
      (Function.Bijective (dwyerFriedlanderWeightTwoChernMod F m hm) ↔
        Function.Bijective (algebraicK2ModGaloisSymbol F m hm)) := by
  have hker : (dwyerFriedlanderWeightTwoChernMod F m hm).ker =
      (algebraicK2ModGaloisSymbol F m hm).ker := by
    ext q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, dwyerFriedlanderWeightTwoChernMod_apply,
      neg_eq_zero]
  have hrange : (dwyerFriedlanderWeightTwoChernMod F m hm).range =
      (algebraicK2ModGaloisSymbol F m hm).range := by
    ext c
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨-q, by rw [dwyerFriedlanderWeightTwoChernMod_apply, map_neg]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨-q, by rw [dwyerFriedlanderWeightTwoChernMod_apply, map_neg, neg_neg]⟩
  have hsurj : Function.Surjective (dwyerFriedlanderWeightTwoChernMod F m hm) ↔
      Function.Surjective (algebraicK2ModGaloisSymbol F m hm) := by
    rw [← AddMonoidHom.range_eq_top, ← AddMonoidHom.range_eq_top, hrange]
  have hinj : Function.Injective (dwyerFriedlanderWeightTwoChernMod F m hm) ↔
      Function.Injective (algebraicK2ModGaloisSymbol F m hm) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, ← AddMonoidHom.ker_eq_bot_iff, hker]
  exact ⟨hker, hrange, hsurj, and_congr hinj hsurj⟩

/-- **Odd-Prime vs Dyadic Dwyer–Friedlander Factorial Dichotomy**: at weight $i = 3$, Soulé's
factor `souleChernFactor 3 = 2` is a unit in `ZMod (p ^ m)` and `ℤ_[p]` for every odd prime
$p \neq 2$, whereas `(souleChernFactor 3 : ZMod 2) = 0` is non-invertible at $p = 2$
(`\label{thm:qcs-dfc-dwyer-friedlander}`). -/
theorem oddPrime_souleChernFactor_three_isUnit_and_dyadic_zero {p : ℕ} [hp : Fact p.Prime]
    (hodd : p ≠ 2) (m : ℕ) :
    IsUnit (DwyerFriedlander.souleChernFactor 3 : ZMod (p ^ m)) ∧
      IsUnit (DwyerFriedlander.souleChernFactor 3 : ℤ_[p]) ∧
      (DwyerFriedlander.souleChernFactor 3 : ZMod 2) = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp3 : 3 ≤ p := by omega
  refine ⟨DwyerFriedlander.isUnit_souleChernFactor_zmod hp.out hp3,
    DwyerFriedlander.isUnit_souleChernFactor_padicInt hp3, ?_⟩
  rw [DwyerFriedlander.souleChernFactor_three]
  exact ZMod.natCast_self 2

end GaloisSymbolAndDwyerFriedlander

/-! ### 2. Prime-Above-$p$ Locus and Residue-Field Characteristic Dichotomy -/

section PrimesAbovePrimeLocus

/-- The set $S_p = \{v \in \mathrm{Spec}^{(1)}(\mathcal{O}_F) \mid (p : \mathcal{O}_F) \in
\mathfrak{p}_v\}$ of height-one primes of a number field $F$ lying above $p$
(`\label{def:qcs-dfc-primes-above}`). -/
@[expose]
def primesAbovePrimeSet (F : Type u) [Field F] (p : ℕ) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}

/-- Membership criterion for `primesAbovePrimeSet F p` (`\label{thm:qcs-dfc-primes-above}`). -/
@[scoped simp]
theorem mem_primesAbovePrimeSet_iff {F : Type u} [Field F] {p : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primesAbovePrimeSet F p ↔ (p : 𝓞 F) ∈ v.asIdeal :=
  Iff.rfl

/-- For every nonzero `p : ℕ` (in particular every prime `p`), `primesAbovePrimeSet F p` is finite
(`\label{thm:qcs-dfc-primes-above}`). -/
theorem finite_primesAbovePrimeSet (F : Type u) [Field F] [NumberField F] {p : ℕ} (hp : p ≠ 0) :
    (primesAbovePrimeSet F p).Finite := by
  have hp_ring : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hI : Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) ≠ 0 := by
    rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

/-- **Residue Characteristic Characterization of `primesAbovePrimeSet F p`**: for every number
field $F$, prime $p$, and height-one prime $v$ of $\mathcal{O}_F$,
$\mathrm{ringChar}(\mathcal{O}_F / \mathfrak{p}_v) = p \iff v \in S_p$
(`\label{thm:qcs-dfc-primes-above}`). -/
theorem ringChar_quotient_eq_prime_iff_mem_primesAbovePrimeSet (F : Type u) [Field F]
    [NumberField F] {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 F)) :
    ringChar (𝓞 F ⧸ v.asIdeal) = p ↔ v ∈ primesAbovePrimeSet F p := by
  have hp_id : v.asIdeal.IsPrime := v.isPrime
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  have hchar_prime : (ringChar (𝓞 F ⧸ v.asIdeal)).Prime := by
    rcases CharP.char_is_prime_or_zero (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) with
      hpr | hzero
    · exact hpr
    · exfalso
      have hc0 : CharP (𝓞 F ⧸ v.asIdeal) 0 := hzero ▸ ringChar.charP (𝓞 F ⧸ v.asIdeal)
      have hcz : CharZero (𝓞 F ⧸ v.asIdeal) := CharP.charP_to_charZero (𝓞 F ⧸ v.asIdeal)
      exact @not_finite (𝓞 F ⧸ v.asIdeal) (@CharZero.infinite (𝓞 F ⧸ v.asIdeal) _ hcz) hfin
  have hdvd_iff : ringChar (𝓞 F ⧸ v.asIdeal) ∣ p ↔ (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← ringChar.spec (𝓞 F ⧸ v.asIdeal) p]
  rw [mem_primesAbovePrimeSet_iff, ← hdvd_iff]
  exact (Nat.prime_dvd_prime_iff_eq hchar_prime hp).symm

/-- Away from `primesAbovePrimeSet F p`, the residue characteristic is distinct from `p`
(`\label{thm:qcs-dfc-primes-above}`). -/
theorem ringChar_quotient_ne_prime_of_notMem_primesAbovePrimeSet (F : Type u) [Field F]
    [NumberField F] {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ primesAbovePrimeSet F p) :
    ringChar (𝓞 F ⧸ v.asIdeal) ≠ p :=
  mt (ringChar_quotient_eq_prime_iff_mem_primesAbovePrimeSet F hp v).mp hv

/-- **Prime-to-$p$ Residue Unit Order at Primes Above $p$**: for every number field $F$, prime $p$,
exponent $m \in \mathbb{N}$, and prime $v \in \mathrm{primesAbovePrimeSet}\,F\,p$, the order of
`Additive (𝓞 F ⧸ v.asIdeal)ˣ` is coprime to $p^m$ (`\label{thm:qcs-dfc-primes-above}`). -/
theorem coprime_card_residueUnits_primePow_of_mem_primesAbovePrimeSet (F : Type u) [Field F]
    [NumberField F] {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ primesAbovePrimeSet F p) (m : ℕ) :
    Nat.Coprime (Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ)) (p ^ m) := by
  classical
  have hmax : v.asIdeal.IsMaximal := v.isMaximal
  let fInst : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  let ftInst : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hchar_eq : ringChar (𝓞 F ⧸ v.asIdeal) = p :=
    (ringChar_quotient_eq_prime_iff_mem_primesAbovePrimeSet F hp v).mpr hv
  have hcharP : CharP (𝓞 F ⧸ v.asIdeal) p := hchar_eq ▸ ringChar.charP (𝓞 F ⧸ v.asIdeal)
  obtain ⟨k, hk⟩ := @FiniteField.card (𝓞 F ⧸ v.asIdeal) fInst ftInst p hcharP
  have hcardQ : Nat.card (𝓞 F ⧸ v.asIdeal) = p ^ (k : ℕ) :=
    (@Nat.card_eq_fintype_card (𝓞 F ⧸ v.asIdeal) ftInst).trans hk.2
  have hcardU : Nat.card (Additive (𝓞 F ⧸ v.asIdeal)ˣ) = p ^ (k : ℕ) - 1 := by
    rw [Nat.card_congr (quotientUnitsEquivDvrResidueUnits (𝓞 F) v).toEquiv,
      MinkowskiReduction.card_additive_units_residueField F v, hcardQ]
  rw [hcardU]
  refine Nat.Coprime.pow_right m ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hpos : 1 ≤ p ^ (k : ℕ) := Nat.one_le_pow (k : ℕ) p hp.pos
  have hdvd_pow : p ∣ p ^ (k : ℕ) := dvd_pow_self p k.ne_zero
  have hdvd_one : p ∣ 1 := by
    have hsub : p ^ (k : ℕ) - (p ^ (k : ℕ) - 1) = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdvd_pow hdvd
  exact hp.not_dvd_one hdvd_one

end PrimesAbovePrimeLocus

/-! ### 3. Local Tame–Galois Symbol Compatibility and Kummer Ramification Bijection -/

section LocalTameCompatibility

/-- `MilnorK2.symbol` viewed multiplicatively satisfies `Algebra.KTheory.IsSteinbergSymbol`
(`\label{thm:qcs-dfc-local-tame}`). -/
theorem isK2SteinbergSymbol_milnorK2Symbol (F : Type u) [Field F] :
    Algebra.KTheory.IsSteinbergSymbol
      (fun a b : Fˣ ↦ Multiplicative.ofAdd (MilnorK2.symbol a b)) where
  map_mul_left u₁ u₂ b := by rw [MilnorK2.symbol_mul_left, ofAdd_add]
  map_mul_right a v₁ v₂ := by rw [MilnorK2.symbol_mul_right, ofAdd_add]
  steinberg a ha := by rw [MilnorK2.symbol_one_sub a ha, ofAdd_zero]

/-- Canonical Bruhat–Matsumoto homomorphism from `Additive (PaperLib.Algebra.KTheory.AlgebraicK2
F)` to `MilnorK2 F`
(`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def algebraicK2ToMilnorK2Hom (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ MilnorK2 F where
  toFun z := Multiplicative.toAdd
    (Algebra.KTheory.k2SymbolLift (isK2SteinbergSymbol_milnorK2Symbol F) (Additive.toMul z))
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' x y := by rw [toMul_add, map_mul, toAdd_mul]

/-- Canonical Matsumoto additive isomorphism between `Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 F)` and
`MilnorK2 F` over any field `F` (`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def algebraicK2EquivMilnorK2 (F : Type u) [Field F] :
    Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) ≃+ MilnorK2 F :=
  let hs2 : MilnorK2.IsSteinbergMap
      (fun a b : Fˣ ↦ Additive.ofMul (Algebra.KTheory.milnorSym a b)) :=
    ⟨fun a₁ a₂ b ↦ by
       dsimp only
       rw [Algebra.KTheory.milnorSym_mul_left, ofMul_mul],
     fun a b₁ b₂ ↦ by
       dsimp only
       rw [Algebra.KTheory.milnorSym_mul_right, ofMul_mul],
     fun a b hab ↦ by
       dsimp only
       have hb_eq : (b : F) = 1 - (a : F) := eq_sub_of_add_eq' hab
       have hne : 1 - (a : F) ≠ 0 := hb_eq ▸ b.ne_zero
       have hb_u : b = Units.mk0 (1 - (a : F)) hne := Units.ext hb_eq
       rw [hb_u, Algebra.KTheory.isSteinbergSymbol_milnorSym.steinberg a hne, ofMul_one]⟩
  let bwd : MilnorK2 F →+ Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
    MilnorK2.lift (fun a b ↦ Additive.ofMul (Algebra.KTheory.milnorSym a b)) hs2
  AddMonoidHom.toAddEquiv (algebraicK2ToMilnorK2Hom F) bwd
    (additiveAlgebraicK2_hom_ext fun a b ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hfwd : algebraicK2ToMilnorK2Hom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
          MilnorK2.symbol a b := by
        dsimp only [algebraicK2ToMilnorK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]
      rw [hfwd]
      exact MilnorK2.lift_symbol _ hs2 a b)
    (AddMonoidHom.ext fun z ↦ by
      refine MilnorK2.induction_on z (fun a b ↦ ?_) (fun u w hu hw ↦ ?_)
      · rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        have hbwd : bwd (MilnorK2.symbol a b) =
            Additive.ofMul (Algebra.KTheory.milnorSym a b) := MilnorK2.lift_symbol _ hs2 a b
        rw [hbwd]
        dsimp only [algebraicK2ToMilnorK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]
      · rw [map_add, map_add, hu, hw])

/-- Forward evaluation of `algebraicK2EquivMilnorK2 F` on `milnorSym a b`
(`\label{thm:qcs-dfc-local-tame}`). -/
@[scoped simp]
theorem algebraicK2EquivMilnorK2_milnorSym (F : Type u) [Field F] (a b : Fˣ) :
    algebraicK2EquivMilnorK2 F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
      MilnorK2.symbol a b := by
  change algebraicK2ToMilnorK2Hom F (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
    MilnorK2.symbol a b
  dsimp only [algebraicK2ToMilnorK2Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [toMul_ofMul, Algebra.KTheory.k2SymbolLift_milnorSym, toAdd_ofAdd]

/-- Canonical mod-$m$ Matsumoto additive isomorphism between
`QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))` and `MilnorK2Mod F m`
(`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def algebraicK2ModEquivMilnorK2Mod (F : Type u) [Field F] (m : ℕ) :
    QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) ≃+ MilnorK2Mod F m :=
  let fwdHom : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+ MilnorK2Mod F m :=
    (MilnorK2Mod.mk F m).comp (algebraicK2EquivMilnorK2 F).toAddMonoidHom
  let hfwd_ker : (m : ℤ) • (⊤ : Submodule ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))) ≤
      LinearMap.ker fwdHom.toIntLinearMap := by
    rintro _ ⟨z, -, rfl⟩
    rw [DistribSMul.toLinearMap_apply, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
      map_zsmul, natCast_zsmul]
    exact MilnorK2Mod.nsmul_eq_zero (fwdHom z)
  let fwdMod : QuotSMulTop (m : ℤ) (Additive (AlgebraicK2 F)) →+ MilnorK2Mod F m :=
    (Submodule.liftQ ((m : ℤ) • (⊤ : Submodule ℤ (Additive (AlgebraicK2 F))))
      fwdHom.toIntLinearMap hfwd_ker).toAddMonoidHom
  let bwdRaw : MilnorK2 F →+ QuotSMulTop (m : ℤ) (Additive (AlgebraicK2 F)) :=
    ((m : ℤ) • (⊤ : Submodule ℤ (Additive (AlgebraicK2 F)))).mkQ.toAddMonoidHom.comp
      (algebraicK2EquivMilnorK2 F).symm.toAddMonoidHom
  let hbwd_ker : AddSubgroup.closure (Set.range fun x : MilnorK2 F ↦ m • x) ≤ bwdRaw.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    change Submodule.Quotient.mk ((algebraicK2EquivMilnorK2 F).symm (m • x)) =
      (0 : QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)))
    rw [map_nsmul, Submodule.Quotient.mk_eq_zero]
    exact ⟨(algebraicK2EquivMilnorK2 F).symm x, Submodule.mem_top,
      natCast_zsmul ((algebraicK2EquivMilnorK2 F).symm x) m⟩
  let bwdMod : MilnorK2Mod F m →+ QuotSMulTop (m : ℤ) (Additive (AlgebraicK2 F)) :=
    QuotientAddGroup.lift _ bwdRaw hbwd_ker
  AddMonoidHom.toAddEquiv fwdMod bwdMod
    (AddMonoidHom.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      change Submodule.Quotient.mk
        ((algebraicK2EquivMilnorK2 F).symm (algebraicK2EquivMilnorK2 F z)) =
        Submodule.Quotient.mk z
      rw [AddEquiv.symm_apply_apply])
    (AddMonoidHom.ext fun q ↦ by
      obtain ⟨x, rfl⟩ := MilnorK2Mod.mk_surjective F m q
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      change MilnorK2Mod.mk F m
        (algebraicK2EquivMilnorK2 F ((algebraicK2EquivMilnorK2 F).symm x)) = MilnorK2Mod.mk F m x
      rw [AddEquiv.apply_symm_apply])

/-- Evaluation of `algebraicK2ModEquivMilnorK2Mod` on a Steinberg symbol class
(`\label{thm:qcs-dfc-local-tame}`). -/
@[scoped simp]
theorem algebraicK2ModEquivMilnorK2Mod_mk_milnorSym (F : Type u) [Field F] (m : ℕ) (a b : Fˣ) :
    algebraicK2ModEquivMilnorK2Mod F m
        (Submodule.Quotient.mk (Additive.ofMul (Algebra.KTheory.milnorSym a b))) =
      MilnorK2Mod.symbol m a b := by
  change MilnorK2Mod.mk F m
    (algebraicK2EquivMilnorK2 F (Additive.ofMul (Algebra.KTheory.milnorSym a b))) =
    MilnorK2Mod.symbol m a b
  rw [algebraicK2EquivMilnorK2_milnorSym, MilnorK2Mod.mk_symbol]

/-- Mod-$m$ local tame boundary on `QuotSMulTop (m : ℤ) (Additive
(PaperLib.Algebra.KTheory.AlgebraicK2 K))` over a
nonarchimedean local field `K` (`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def localAlgebraicK2TameMod (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) :
    QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)) →+
      Additive (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ m) :=
  (TateGaloisSymbol.localMilnorTameMod K m).comp
    (algebraicK2ModEquivMilnorK2Mod K m).toAddMonoidHom

/-- Local norm-residue Galois symbol on
`QuotSMulTop (p ^ m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K))` away from `ringChar
𝓀[K]`
(`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def localAlgebraicK2NormResidueHom (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p m : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ m)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    QuotSMulTop ((p ^ m : ℕ) : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)) →+
      Additive (rootsOfUnity (p ^ m) K) :=
  (TateGaloisSymbol.localNormResidueMilnorHom K p m hchar).comp
    (algebraicK2ModEquivMilnorK2Mod K (p ^ m)).toAddMonoidHom

/-- **Local Kummer Tame-Ramification Isomorphism**: away from `ringChar 𝓀[K]`, the residue-unit
mod-$p^m$ quotient `Additive (𝓀[K]ˣ ⧸ powerSubgroup 𝓀[K]ˣ (p ^ m))` is canonically isomorphic to
`Additive (rootsOfUnity (p ^ m) K)` (`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def localTameKummerBoundaryEquiv (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p m : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K (p ^ m)]
    (hchar : ringChar 𝓀[K] ≠ p) :
    Additive (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ m)) ≃+
      Additive (rootsOfUnity (p ^ m) K) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective
    (TateGaloisSymbol.localMilnorTameMod K (p ^ m))
    (TateGaloisSymbol.localMilnorTameMod_surjective K (p ^ m))).symm.trans
    (TateGaloisSymbol.localNormResidueQuotientEquiv K p m hchar)

/-- **Tate's Local Tame–Galois Symbol Compatibility Square** (Tate 1976, §3; Serre *Local Fields*
XIV, §3): for every nonarchimedean local field $K$ with $\mathrm{ringChar}(\mathcal{K}[K]) \neq p$
and `HasEnoughRootsOfUnity K (p ^ m)`, `localTameKummerBoundaryEquiv` intertwines
`localAlgebraicK2TameMod` with `localAlgebraicK2NormResidueHom` on all of $K_2(K)/p^m$, both maps
are surjective with identical kernels, and `#(𝓀[K]ˣ / (𝓀[K]ˣ)^{p^m}) = p^m`
(`\label{thm:qcs-dfc-local-tame}`). -/
theorem localTameKummerBoundaryEquiv_comp_tameMod (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p m : ℕ) [hp : Fact p.Prime]
    [HasEnoughRootsOfUnity K (p ^ m)] (hchar : ringChar 𝓀[K] ≠ p) :
    (∀ q : QuotSMulTop ((p ^ m : ℕ) : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 K)),
        localTameKummerBoundaryEquiv K p m hchar (localAlgebraicK2TameMod K (p ^ m) q) =
          localAlgebraicK2NormResidueHom K p m hchar q) ∧
      (localAlgebraicK2NormResidueHom K p m hchar).ker =
        (localAlgebraicK2TameMod K (p ^ m)).ker ∧
      Function.Surjective (localAlgebraicK2TameMod K (p ^ m)) ∧
      Function.Surjective (localAlgebraicK2NormResidueHom K p m hchar) ∧
      Nat.card (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ m)) = p ^ m := by
  have hcomm : ∀ q : QuotSMulTop ((p ^ m : ℕ) : ℤ) (Additive (AlgebraicK2 K)),
      localTameKummerBoundaryEquiv K p m hchar (localAlgebraicK2TameMod K (p ^ m) q) =
        localAlgebraicK2NormResidueHom K p m hchar q := by
    intro q
    let z : MilnorK2Mod K (p ^ m) := algebraicK2ModEquivMilnorK2Mod K (p ^ m) q
    let eKer := QuotientAddGroup.quotientKerEquivOfSurjective
      (TateGaloisSymbol.localMilnorTameMod K (p ^ m))
      (TateGaloisSymbol.localMilnorTameMod_surjective K (p ^ m))
    have heKer : eKer.symm (TateGaloisSymbol.localMilnorTameMod K (p ^ m) z) =
        QuotientAddGroup.mk z :=
      eKer.injective (eKer.apply_symm_apply _)
    change TateGaloisSymbol.localNormResidueQuotientEquiv K p m hchar
      (eKer.symm (TateGaloisSymbol.localMilnorTameMod K (p ^ m) z)) =
      TateGaloisSymbol.localNormResidueMilnorHom K p m hchar z
    rw [heKer, TateGaloisSymbol.localNormResidueQuotientEquiv_mk]
  have hker : (localAlgebraicK2NormResidueHom K p m hchar).ker =
      (localAlgebraicK2TameMod K (p ^ m)).ker := by
    ext q
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← hcomm q]
    exact map_eq_zero_iff _ (localTameKummerBoundaryEquiv K p m hchar).injective
  have hsurjT : Function.Surjective (localAlgebraicK2TameMod K (p ^ m)) :=
    (TateGaloisSymbol.localMilnorTameMod_surjective K (p ^ m)).comp
      (algebraicK2ModEquivMilnorK2Mod K (p ^ m)).surjective
  have hsurjN : Function.Surjective (localAlgebraicK2NormResidueHom K p m hchar) :=
    (TateGaloisSymbol.localNormResidueMilnorHom_surjective K p m hchar).comp
      (algebraicK2ModEquivMilnorK2Mod K (p ^ m)).surjective
  have hcard : Nat.card (𝓀[K]ˣ ⧸ TauCeti.powerSubgroup 𝓀[K]ˣ (p ^ m)) = p ^ m := by
    have hpm_ne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p ^ m)
    rw [Nat.card_congr Additive.ofMul,
      Nat.card_congr (localTameKummerBoundaryEquiv K p m hchar).toEquiv,
      Nat.card_congr Additive.toMul, hζ.card_rootsOfUnity]
  exact ⟨hcomm, hker, hsurjT, hsurjN, hcard⟩

end LocalTameCompatibility

/-! ### 4. Global Restricted Kummer Sequence, Odd-Prime Producers, and Wild $p = 2$ Sharpness -/

section GlobalKummerAndSharpness

/-- **Global Restricted Kummer Ramification Sequence at `primesAbovePrimeSet F p`**: for every
number field $F$, prime $p$, and level $m \in \mathbb{N}$, the $S_p$-ramified Kummer sequence
$0 \to \mathrm{Additive}(U_{S_p}(F) / U_{S_p}(F)^{p^m}) \to H^1_{\mathrm{ur}, S_p}(G_F, \mu_{p^m})
\to \mathrm{Additive}(\mathrm{Cl}_{S_p}(\mathcal{O}_F)[p^m]) \to 0$ is short exact with finite
middle group (`\label{thm:qcs-dfc-global-kummer}`). -/
theorem restrictedKummer_primesAbovePrimeSet_shortExact_and_finite (F : Type u) [Field F]
    [NumberField F] (p m : ℕ) [hp : Fact p.Prime] :
    have hpm_cast : ((p ^ m : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)
    (Function.Injective
        (KummerRamification.sUnitToUnramifiedKummerH1LinearMap (𝓞 F) F
          (primesAbovePrimeSet F p) (p ^ m) hpm_cast) ∧
      Function.Exact
        (KummerRamification.sUnitToUnramifiedKummerH1LinearMap (𝓞 F) F
          (primesAbovePrimeSet F p) (p ^ m) hpm_cast)
        (KummerRamification.unramifiedKummerH1ToSClassTorsionLinearMap (𝓞 F) F
          (primesAbovePrimeSet F p) (p ^ m) hpm_cast) ∧
      Function.Surjective
        (KummerRamification.unramifiedKummerH1ToSClassTorsionLinearMap (𝓞 F) F
          (primesAbovePrimeSet F p) (p ^ m) hpm_cast)) ∧
    Finite (KummerRamification.unramifiedKummerH1Subgroup (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m) hpm_cast) := by
  have hpm_ne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hpm_cast : ((p ^ m : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)
  have hSfin : (primesAbovePrimeSet F p).Finite := finite_primesAbovePrimeSet F hp.out.ne_zero
  have hfinSel : Finite (KummerRamification.SelmerGroup (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m)) :=
    IsDedekindDomain.finite_selmerGroup_of_numberField F (primesAbovePrimeSet F p) (p ^ m) hSfin
  have hfinAdd : Finite (Additive (KummerRamification.SelmerGroup (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m))) :=
    @Finite.of_equiv _ _ hfinSel Additive.ofMul
  have hfinH1 : Finite (KummerRamification.unramifiedKummerH1Subgroup (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m) hpm_cast) :=
    (KummerRamification.selmerAddEquivUnramifiedKummerH1 (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m) hpm_cast).toEquiv.finite_iff.mp hfinAdd
  exact ⟨KummerRamification.cohomologicalRestrictedKummer_shortExact (𝓞 F) F
      (primesAbovePrimeSet F p) (p ^ m) hpm_cast, hfinH1⟩

/-- **Odd-Prime Annihilation of Real-Hilbert $2$-Torsion**: for every odd prime $p \neq 2$, exponent
$m \in \mathbb{N}$, and field $F$, the Steinberg class $\overline{\{-1, -1\}}$ vanishes in
`QuotSMulTop (p ^ m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))`, and if $(p^m : F)
\in F^\times$ both
`algebraicK2ModGaloisSymbol` and `dwyerFriedlanderWeightTwoChernMod` vanish on it
(`\label{thm:qcs-dfc-odd-vs-dyadic}`). -/
theorem oddPrime_neg_one_symbol_mod_eq_zero (F : Type u) [Field F] {p : ℕ} (hp : p.Prime)
    (hodd : p ≠ 2) (m : ℕ) :
    (Submodule.Quotient.mk (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : Fˣ) (-1 : Fˣ))) :
        QuotSMulTop ((p ^ m : ℕ) : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))) = 0 := by
  let sym : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
    Additive.ofMul (Algebra.KTheory.milnorSym (-1 : Fˣ) (-1 : Fˣ))
  have h2 : ((2 : ℕ) : ℤ) • sym = 0 := by
    rw [natCast_zsmul, ← ofMul_pow, ← Algebra.KTheory.milnorSym_pow_left, neg_one_sq,
      Algebra.KTheory.milnorSym_one_left, ofMul_one]
  have hcop_nat : Nat.Coprime 2 (p ^ m) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
      hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd).symm).pow_right m
  obtain ⟨u, w, huw⟩ := hcop_nat.isCoprime
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨w • sym, Submodule.mem_top, ?_⟩
  have hcomm : ((p ^ m : ℕ) : ℤ) * w = w * ((p ^ m : ℕ) : ℤ) := mul_comm _ _
  have hu2 : (u * ((2 : ℕ) : ℤ)) • sym = 0 := by
    rw [mul_smul, h2, smul_zero]
  calc
    ((p ^ m : ℕ) : ℤ) • (w • sym)
        = (w * ((p ^ m : ℕ) : ℤ)) • sym := by rw [← mul_smul, hcomm]
    _ = 0 + (w * ((p ^ m : ℕ) : ℤ)) • sym := (zero_add _).symm
    _ = (u * ((2 : ℕ) : ℤ) + w * ((p ^ m : ℕ) : ℤ)) • sym := by rw [← hu2, ← add_smul]
    _ = (1 : ℤ) • sym := by rw [huw]
    _ = sym := one_smul ℤ sym

/-- Explicit nontrivial mod-$2$ Steinberg producer $\{2, 3\} \in K_2(\mathbb{Q}_3) / 2^1$
(`\label{def:qcs-dfc-producers}`). -/
@[expose]
def padicThreeLocalK2ModProducer :
    QuotSMulTop ((2 ^ 1 : ℕ) : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ_[3])) :=
  Submodule.Quotient.mk
    (Additive.ofMul
      (Algebra.KTheory.milnorSym
        TateGaloisSymbol.padicThreeUnitTwo
        TateGaloisSymbol.padicThreeUniformizerThree))

/-- Explicit wild-ramification mod-$2$ Steinberg producer $\{-1, -1\} \in K_2(\mathbb{Q}_2) / 2$
(`\label{def:qcs-dfc-producers}`). -/
@[expose]
def padicTwoWildK2ModProducer :
    QuotSMulTop (2 : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ_[2])) :=
  Submodule.Quotient.mk
    (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)))

/-- At the tame prime $3 \neq 2$, `padicThreeLocalK2ModProducer` has nonzero mod-$2$ tame residue
and nonzero local norm-residue Galois symbol on `ℚ_[3]` (`\label{thm:qcs-dfc-odd-vs-dyadic}`). -/
theorem padicThreeLocalK2ModProducer_tame_and_normResidue_ne_zero :
    let hchar : ringChar 𝓀[ℚ_[3]] ≠ 2 := TateTameCompat.padicThree_ringChar_ne_two.2
    let hroots : HasEnoughRootsOfUnity ℚ_[3] (2 ^ 1) :=
      TateTameCompat.hasEnoughRootsOfUnityTwo ℚ_[3]
    localAlgebraicK2TameMod ℚ_[3] (2 ^ 1) padicThreeLocalK2ModProducer ≠ 0 ∧
      @localAlgebraicK2NormResidueHom ℚ_[3] _ _ _ _ 2 1 ⟨Nat.prime_two⟩ hroots hchar
        padicThreeLocalK2ModProducer ≠ 0 := by
  let hchar : ringChar 𝓀[ℚ_[3]] ≠ 2 := TateTameCompat.padicThree_ringChar_ne_two.2
  let hroots : HasEnoughRootsOfUnity ℚ_[3] (2 ^ 1) :=
    TateTameCompat.hasEnoughRootsOfUnityTwo ℚ_[3]
  have hw := TateGaloisSymbol.padicThree_milnor_tame_nontrivial
  have heval : algebraicK2ModEquivMilnorK2Mod ℚ_[3] (2 ^ 1) padicThreeLocalK2ModProducer =
      MilnorK2Mod.symbol (2 ^ 1) TateGaloisSymbol.padicThreeUnitTwo
        TateGaloisSymbol.padicThreeUniformizerThree :=
    algebraicK2ModEquivMilnorK2Mod_mk_milnorSym ℚ_[3] (2 ^ 1) _ _
  have hnrs : @localAlgebraicK2NormResidueHom ℚ_[3] _ _ _ _ 2 1 ⟨Nat.prime_two⟩ hroots hchar
      padicThreeLocalK2ModProducer ≠ 0 := by
    change @TateGaloisSymbol.localNormResidueMilnorHom ℚ_[3] _ _ _ _ 2 1 ⟨Nat.prime_two⟩ hroots
      hchar (algebraicK2ModEquivMilnorK2Mod ℚ_[3] (2 ^ 1) padicThreeLocalK2ModProducer) ≠ 0
    rw [heval]
    exact hw.2.2.1
  have htame : localAlgebraicK2TameMod ℚ_[3] (2 ^ 1) padicThreeLocalK2ModProducer ≠ 0 := by
    intro h0
    have hcomm := (@localTameKummerBoundaryEquiv_comp_tameMod ℚ_[3] _ _ _ _ 2 1 ⟨Nat.prime_two⟩
      hroots hchar).1 padicThreeLocalK2ModProducer
    exact hnrs ((hcomm.symm.trans (congrArg _ h0)).trans (map_zero _))
  exact ⟨htame, hnrs⟩

/-- Canonical $G_F$-equivariant additive isomorphism identifying `TateCupSteinberg.MuTensorTwo F m`
with `ProjectiveGaloisSymbol.KummerTensorSquare F m` (`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def muTensorTwoEquivKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    TateCupSteinberg.MuTensorTwo F m ≃+ ProjectiveGaloisSymbol.KummerTensorSquare F m :=
  let fwd : TateCupSteinberg.MuTensorTwo F m →+
      ProjectiveGaloisSymbol.KummerTensorSquare F m :=
    TateCupSteinberg.muTensorTwoLift (ProjectiveGaloisSymbol.kummerTensorPairing F m)
  let pairZMod : KummerCoeff F m →ₗ[ZMod m] KummerCoeff F m →ₗ[ZMod m]
      TateCupSteinberg.MuTensorTwo F m :=
    LinearMap.mk₂ (ZMod m)
      (fun x y ↦ TateCupSteinberg.muTensorTwoPairing F m x y)
      (fun x₁ x₂ y ↦ by
        change (TateCupSteinberg.muTensorTwoPairing F m).flip y (x₁ + x₂) = _
        exact map_add ((TateCupSteinberg.muTensorTwoPairing F m).flip y) x₁ x₂)
      (fun c x y ↦ by
        let f := (TateCupSteinberg.muTensorTwoPairing F m).flip y
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
        have hcx : (n : ZMod m) • x = n • x := Int.cast_smul_eq_zsmul (ZMod m) n x
        have hfx : (n : ZMod m) • f x = n • f x := Int.cast_smul_eq_zsmul (ZMod m) n (f x)
        change f ((n : ZMod m) • x) = (n : ZMod m) • f x
        rw [hcx, hfx, map_zsmul])
      (fun x y₁ y₂ ↦ map_add (TateCupSteinberg.muTensorTwoPairing F m x) y₁ y₂)
      (fun c x y ↦ by
        let g := TateCupSteinberg.muTensorTwoPairing F m x
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
        have hcy : (n : ZMod m) • y = n • y := Int.cast_smul_eq_zsmul (ZMod m) n y
        have hgy : (n : ZMod m) • g y = n • g y := Int.cast_smul_eq_zsmul (ZMod m) n (g y)
        change g ((n : ZMod m) • y) = (n : ZMod m) • g y
        rw [hcy, hgy, map_zsmul])
  let bwdLin : TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m) →ₗ[ZMod m]
      TateCupSteinberg.MuTensorTwo F m :=
    TensorProduct.lift pairZMod
  let bwd : ProjectiveGaloisSymbol.KummerTensorSquare F m →+
      TateCupSteinberg.MuTensorTwo F m :=
    bwdLin.toAddMonoidHom.comp (ProjectiveGaloisSymbol.equivTensorProduct F m).toAddMonoidHom
  AddMonoidHom.toAddEquiv fwd bwd
    (TateCupSteinberg.muTensorTwoLift_unique fun x y ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hf : fwd (TateCupSteinberg.muTensorTwoPairing F m x y) =
          ProjectiveGaloisSymbol.tmul F m x y :=
        TateCupSteinberg.muTensorTwoLift_pairing _ x y
      rw [hf]
      change bwdLin (ProjectiveGaloisSymbol.equivTensorProduct F m
        (ProjectiveGaloisSymbol.tmul F m x y)) = _
      rw [ProjectiveGaloisSymbol.equivTensorProduct_tmul, TensorProduct.lift.tmul]
      rfl)
    (ProjectiveGaloisSymbol.addMonoidHom_ext F m fun x y ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hb : bwd (ProjectiveGaloisSymbol.tmul F m x y) =
          TateCupSteinberg.muTensorTwoPairing F m x y := by
        change bwdLin (ProjectiveGaloisSymbol.equivTensorProduct F m
          (ProjectiveGaloisSymbol.tmul F m x y)) = _
        rw [ProjectiveGaloisSymbol.equivTensorProduct_tmul, TensorProduct.lift.tmul]
        rfl
      rw [hb]
      exact TateCupSteinberg.muTensorTwoLift_pairing _ x y)

/-- Forward degree-$2$ cohomology homomorphism from `MuTensorTwo F m` to `KummerTensorSquare F m`
(`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def muTensorTwoH2ToKummerHom (F : Type u) [Field F] (m : ℕ) :
    H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) →+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  explicitCoeff2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m)
    (TateCupSteinberg.muTensorTwoLiftEquivariant
      (ProjectiveGaloisSymbol.kummerTensorPairing F m)
      (ProjectiveGaloisSymbol.kummerTensorPairing_smul F m))
    continuous_of_discreteTopology

/-- Induced isomorphism on degree-$2$ continuous Galois cohomology between `MuTensorTwo F m` and
`KummerTensorSquare F m`, intertwining `TateGaloisSymbol.galoisSymbol` with
`algebraicK2ModGaloisSymbol` (`\label{def:qcs-dfc-local-tame}`). -/
@[expose]
def muTensorTwoH2EquivKummerTensorSquare (F : Type u) [Field F] (m : ℕ) :
    H2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) ≃+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
  let e := muTensorTwoEquivKummerTensorSquare F m
  let fwdEqv : TateCupSteinberg.MuTensorTwo F m →+[AbsoluteGaloisGroup F]
      ProjectiveGaloisSymbol.KummerTensorSquare F m :=
    TateCupSteinberg.muTensorTwoLiftEquivariant
      (ProjectiveGaloisSymbol.kummerTensorPairing F m)
      (ProjectiveGaloisSymbol.kummerTensorPairing_smul F m)
  let hb_smul : ∀ (g : AbsoluteGaloisGroup F)
      (w : ProjectiveGaloisSymbol.KummerTensorSquare F m),
      e.symm (g • w) = g • e.symm w := fun g w ↦ by
    apply e.injective
    have hf_eq : ∀ z, fwdEqv z = e z := fun _ ↦ rfl
    rw [AddEquiv.apply_symm_apply, ← hf_eq, map_smul, hf_eq, AddEquiv.apply_symm_apply]
  let bwdEqv : ProjectiveGaloisSymbol.KummerTensorSquare F m →+[AbsoluteGaloisGroup F]
      TateCupSteinberg.MuTensorTwo F m :=
    { e.symm.toAddMonoidHom with map_smul' := hb_smul }
  let bwdH2 := explicitCoeff2 (AbsoluteGaloisGroup F)
    (ProjectiveGaloisSymbol.KummerTensorSquare F m) bwdEqv continuous_of_discreteTopology
  AddMonoidHom.toAddEquiv (muTensorTwoH2ToKummerHom F m) bwdH2
    (by
      have hcomp : bwdEqv.comp fwdEqv = DistribMulActionHom.id _ :=
        DistribMulActionHom.ext fun z ↦ e.symm_apply_apply z
      have hcongr : ∀ (f₁ f₂ : TateCupSteinberg.MuTensorTwo F m →+[AbsoluteGaloisGroup F]
          TateCupSteinberg.MuTensorTwo F m) (h : f₁ = f₂)
          (hf₁ : Continuous f₁) (hf₂ : Continuous f₂),
          explicitCoeff2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) f₁ hf₁ =
            explicitCoeff2 (AbsoluteGaloisGroup F) (TateCupSteinberg.MuTensorTwo F m) f₂ hf₂ := by
        intro f₁ f₂ h _ _
        subst h
        rfl
      dsimp only [muTensorTwoH2ToKummerHom, bwdH2]
      rw [← explicitCoeff2_comp]
      exact (hcongr _ _ hcomp _ continuous_id).trans (explicitCoeff2_id _ _))
    (by
      have hcomp : fwdEqv.comp bwdEqv = DistribMulActionHom.id _ :=
        DistribMulActionHom.ext fun z ↦ e.apply_symm_apply z
      have hcongr : ∀ (f₁ f₂ : ProjectiveGaloisSymbol.KummerTensorSquare F m →+[
          AbsoluteGaloisGroup F] ProjectiveGaloisSymbol.KummerTensorSquare F m) (h : f₁ = f₂)
          (hf₁ : Continuous f₁) (hf₂ : Continuous f₂),
          explicitCoeff2 (AbsoluteGaloisGroup F)
              (ProjectiveGaloisSymbol.KummerTensorSquare F m) f₁ hf₁ =
            explicitCoeff2 (AbsoluteGaloisGroup F)
              (ProjectiveGaloisSymbol.KummerTensorSquare F m) f₂ hf₂ := by
        intro f₁ f₂ h _ _
        subst h
        rfl
      dsimp only [muTensorTwoH2ToKummerHom, bwdH2]
      rw [← explicitCoeff2_comp]
      exact (hcongr _ _ hcomp _ continuous_id).trans (explicitCoeff2_id _ _))

/-- Compatibility of `muTensorTwoH2EquivKummerTensorSquare` with `TateGaloisSymbol.galoisSymbol`
and `algebraicK2ModGaloisSymbol` (`\label{thm:qcs-dfc-local-tame}`). -/
theorem muTensorTwoH2Equiv_galoisSymbol (F : Type u) [Field F] (m : ℕ) (hm : IsUnit (m : F))
    (q : QuotSMulTop (m : ℤ) (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))) :
    muTensorTwoH2EquivKummerTensorSquare F m
        (TateGaloisSymbol.galoisSymbol F m hm (algebraicK2ModEquivMilnorK2Mod F m q)) =
      algebraicK2ModGaloisSymbol F m hm q := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let lhs : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F) →+
      H2 (AbsoluteGaloisGroup F) (ProjectiveGaloisSymbol.KummerTensorSquare F m) :=
    (muTensorTwoH2ToKummerHom F m).comp
      ((TateGaloisSymbol.galoisSymbol F m hm).comp
        ((algebraicK2ModEquivMilnorK2Mod F m).toAddMonoidHom.comp
          ((m : ℤ) • (⊤ : Submodule ℤ (Additive (AlgebraicK2 F)))).mkQ.toAddMonoidHom))
  have heq : lhs = algebraicK2GaloisSymbolUnmod F m hm :=
    additiveAlgebraicK2_hom_ext fun a b ↦ by
      change muTensorTwoH2ToKummerHom F m
        (TateGaloisSymbol.galoisSymbol F m hm
          (algebraicK2ModEquivMilnorK2Mod F m
            (Submodule.Quotient.mk (Additive.ofMul (Algebra.KTheory.milnorSym a b))))) =
        algebraicK2GaloisSymbolUnmod F m hm (Additive.ofMul (Algebra.KTheory.milnorSym a b))
      dsimp only [muTensorTwoH2ToKummerHom]
      rw [algebraicK2ModEquivMilnorK2Mod_mk_milnorSym, TateGaloisSymbol.galoisSymbol_symbol,
        algebraicK2GaloisSymbolUnmod_milnorSym, TateCupSteinberg.kummerCup_def,
        TateCupSteinberg.explicitCoeff2_muTensorTwoLiftEquivariant_cupClasses,
        ProjectiveGaloisSymbol.kummerCupSymbol_def]
  change lhs z = algebraicK2GaloisSymbolUnmod F m hm z
  exact DFunLike.congr_fun heq z

/-- **Wild-Ramification Sharpness on `ℚ_[2]` at $p = 2$**: `padicTwoWildK2ModProducer` is nonzero
under `dwyerFriedlanderWeightTwoChernMod ℚ_[2] 2`, and no map out of `𝓀[ℚ_[2]]ˣ` can factor
`dwyerFriedlanderWeightTwoChernMod` through the local tame symbol on
`Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ_[2])`, proving the necessity of $v \nmid p$
(`\label{thm:qcs-dfc-odd-vs-dyadic}`). -/
theorem padicTwo_not_exists_tame_factorization_algebraicK2 :
    have hm2 : IsUnit ((2 : ℕ) : ℚ_[2]) := isUnit_iff_ne_zero.mpr (by norm_num)
    dwyerFriedlanderWeightTwoChernMod ℚ_[2] 2 hm2 padicTwoWildK2ModProducer ≠ 0 ∧
    ¬ ∃ f : 𝓀[ℚ_[2]]ˣ →
        H2 (AbsoluteGaloisGroup ℚ_[2]) (ProjectiveGaloisSymbol.KummerTensorSquare ℚ_[2] 2),
      ∀ z : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 ℚ_[2]),
        dwyerFriedlanderWeightTwoChernMod ℚ_[2] 2 hm2 (Submodule.Quotient.mk z) =
          f (TateGaloisSymbol.localMilnorTameSymbol ℚ_[2]
            (Multiplicative.ofAdd (algebraicK2EquivMilnorK2 ℚ_[2] z))) := by
  have hm2 : IsUnit ((2 : ℕ) : ℚ_[2]) := isUnit_iff_ne_zero.mpr (by norm_num)
  have htate_ne : TateGaloisSymbol.galoisSymbol ℚ_[2] 2 hm2
      (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) ≠ 0 := by
    intro h0
    have hEq : TateGaloisSymbol.galoisSymbol ℚ_[2] 2 hm2
        (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) =
        TateGaloisSymbol.tateSymbol ℚ_[2] 2 1 Nat.prime_two
          (TateGaloisSymbol.ringChar_padic_ne_two 2)
          (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)) := rfl
    rw [hEq, TateGaloisSymbol.tateSymbol_two_one_symbol_eq_zero_iff_hilbertSymbol_eq_one,
      TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo] at h0
    exact absurd h0 (by decide)
  have hgal_ne : algebraicK2ModGaloisSymbol ℚ_[2] 2 hm2 padicTwoWildK2ModProducer ≠ 0 := by
    intro h0
    let eH2 := muTensorTwoH2EquivKummerTensorSquare ℚ_[2] 2
    let c := TateGaloisSymbol.galoisSymbol ℚ_[2] 2 hm2
      (MilnorK2Mod.symbol 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ))
    have heq : eH2 c = algebraicK2ModGaloisSymbol ℚ_[2] 2 hm2 padicTwoWildK2ModProducer := by
      have h1 := muTensorTwoH2Equiv_galoisSymbol ℚ_[2] 2 hm2 padicTwoWildK2ModProducer
      dsimp only [padicTwoWildK2ModProducer] at h1
      rw [algebraicK2ModEquivMilnorK2Mod_mk_milnorSym] at h1
      exact h1
    have hc0 : c = 0 :=
      (eH2.symm_apply_apply c).symm.trans
        ((congrArg eH2.symm (heq.trans h0)).trans eH2.symm.toAddMonoidHom.map_zero')
    exact htate_ne hc0
  have hdf_ne : dwyerFriedlanderWeightTwoChernMod ℚ_[2] 2 hm2 padicTwoWildK2ModProducer ≠ 0 := by
    rw [dwyerFriedlanderWeightTwoChernMod_apply, neg_ne_zero]
    exact hgal_ne
  refine ⟨hdf_ne, ?_⟩
  rintro ⟨f, hf⟩
  have h0 := hf 0
  rw [Submodule.Quotient.mk_zero, map_zero, map_zero, ofAdd_zero, map_one] at h0
  have h1 := hf (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ)))
  rw [TateGaloisSymbol.padicTwo_localMilnorTameSymbol_eq_one, ← h0] at h1
  exact hdf_ne h1

end GlobalKummerAndSharpness

end PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
